import PaperTopG
import PaperStartProof
import PaperAvProof

/-!
# The observables: `ObsLaw` of the module `PaperTopG` (the last assembly, T16)

The lemmas, in the order of the proof (all in `PaperLean.ObP`):
* `bl_cast`, `up_cast` : the block of the image of an integer point `a` in the torus is the image of `a / 5` (floor), the unit cube over it is the image of
  `a / 5 ^ i`; for all integers, no condition on the size of the torus.
* `cub`, `box` : the image in the unit lattice of a product of three integer intervals, and all fine sites over these cubes. `box_image` : the cubes under
  `box` are exactly `cub`. `cub_conn` : `cub` is connected in steps of 1. `cub_card`, `cub_far` : the number of cubes; the distance of two boxes.
* `crn_cast`, `crn_box` : the corners of the image of a plaquette of integer points; when they lie in `box`.
* `fin_read` : a curvature observable at times `≥ 0` depends on finitely many curvature values, at times `≥ 0`.
* `pos`, `pull_eq`, `pos_shift`, `pos_refl` : the plaquette that the pull back reads, and its sign.
* `Xf`, `Xs`, `bxs` : the functions of the curvature on the torus and the two boxes. `mean_eq`, `tm_eq` : the expectations as quotients of `int0`.
The constants: `cX` = a bound of `F`; if all coordinates of the plaquettes that `F` reads are in `[-D, D]`: `v = (2 D + 3)^2 (D + 2)`, `s = 0`, `M₁ = 2 t + 2 D + 2`.
-/

set_option autoImplicit false

open Finset MeasureTheory
open scoped BigOperators Classical

namespace PaperLean

namespace ObP

/-! ## blocks and cubes of integer points -/

theorem bl_cast (n : ℕ) [NeZero n] (a : Fin 3 → ℤ) : bl (HiggsIF.castSite (5 * n) a) = HiggsIF.castSite n (fun j => a j / 5) := by
  funext j
  show ((((a j : ℤ) : ZMod (5 * n)).val / 5 : ℕ) : ZMod n) = ((a j / 5 : ℤ) : ZMod n)
  have h : ((((a j : ℤ) : ZMod (5 * n)).val : ℕ) : ℤ) = a j % ((5 * n : ℕ) : ℤ) := ZMod.val_intCast _
  have h2 : (((((a j : ℤ) : ZMod (5 * n)).val / 5 : ℕ) : ℤ) : ZMod n) = ((a j / 5 : ℤ) : ZMod n) := by
    rw [ZMod.intCast_eq_intCast_iff, Int.natCast_div, h]
    have h3 : a j = a j % ((5 * n : ℕ) : ℤ) + (5 : ℤ) * ((n : ℤ) * (a j / ((5 * n : ℕ) : ℤ))) := by
      have := Int.emod_add_mul_ediv (a j) ((5 * n : ℕ) : ℤ)
      push_cast at this ⊢
      linarith
    have h4 : a j / 5 = a j % ((5 * n : ℕ) : ℤ) / 5 + (n : ℤ) * (a j / ((5 * n : ℕ) : ℤ)) := by
      conv_lhs => rw [h3]
      rw [Int.add_mul_ediv_left _ _ (by norm_num)]
    rw [h4]
    exact (Int.modEq_iff_dvd.mpr ⟨a j / ((5 * n : ℕ) : ℤ), by push_cast; ring⟩)
  rw [← h2, Int.cast_natCast]

instance side_ne (M : ℕ) [h : NeZero M] (i : ℕ) : NeZero (side M i) := ⟨by
  induction i with
  | zero => exact h.1
  | succ i ih => exact Nat.mul_ne_zero (by norm_num) ih⟩

theorem up_cast (M : ℕ) [NeZero M] (i : ℕ) (a : Fin 3 → ℤ) : up M i (HiggsIF.castSite (side M i) a) = HiggsIF.castSite M (fun j => a j / 5 ^ i) := by
  induction i generalizing a with
  | zero =>
    show HiggsIF.castSite M a = _
    simp
  | succ i ih =>
    show up M i (bl (HiggsIF.castSite (5 * side M i) a)) = _
    rw [bl_cast, ih]
    congr 1
    funext j
    rw [pow_succ', Int.ediv_ediv_of_nonneg (by norm_num)]

/-! ## boxes -/

/-- the integer points of a product of three intervals. -/
def Bz (lo hi : Fin 3 → ℤ) : Finset (Fin 3 → ℤ) := Fintype.piFinset fun j => Finset.Icc (lo j) (hi j)

/-- their image in the unit lattice. -/
noncomputable def cub (M : ℕ) (lo hi : Fin 3 → ℤ) : Finset (Si M) := (Bz lo hi).image (HiggsIF.castSite M)

/-- all fine sites over these cubes. -/
noncomputable def box (M : ℕ) [NeZero M] (N : ℕ) (lo hi : Fin 3 → ℤ) : Finset (Si (side M N)) := univ.filter fun x => up M N x ∈ cub M lo hi

theorem mem_Bz {lo hi a : Fin 3 → ℤ} : a ∈ Bz lo hi ↔ ∀ j, lo j ≤ a j ∧ a j ≤ hi j := by
  simp [Bz, Fintype.mem_piFinset]

theorem mem_cub {M : ℕ} {lo hi : Fin 3 → ℤ} {z : Si M} : z ∈ cub M lo hi ↔ ∃ a, (∀ j, lo j ≤ a j ∧ a j ≤ hi j) ∧ HiggsIF.castSite M a = z := by
  simp only [cub, Finset.mem_image, mem_Bz]

theorem mem_box {M : ℕ} [NeZero M] {N : ℕ} {lo hi : Fin 3 → ℤ} {x : Si (side M N)} : x ∈ box M N lo hi ↔ up M N x ∈ cub M lo hi := by
  simp [box]

theorem box_image (M : ℕ) [NeZero M] (N : ℕ) (lo hi : Fin 3 → ℤ) (D : DecidableEq (Si M)) :
    @Finset.image _ _ D (up M N) (box M N lo hi) = cub M lo hi := by
  ext z
  constructor
  · intro h
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h
    exact mem_box.mp hx
  · intro h
    obtain ⟨a, ha, rfl⟩ := mem_cub.mp h
    have h1 : up M N (HiggsIF.castSite (side M N) (fun j => a j * 5 ^ N)) = HiggsIF.castSite M a := by
      rw [up_cast]
      congr 1
      funext j
      exact Int.mul_ediv_cancel _ (by positivity)
    refine Finset.mem_image.mpr ⟨HiggsIF.castSite (side M N) (fun j => a j * 5 ^ N), ?_, h1⟩
    rw [mem_box, h1]
    exact h

theorem cub_ne (M : ℕ) {lo hi : Fin 3 → ℤ} (h : ∀ j, lo j ≤ hi j) : (cub M lo hi).Nonempty :=
  ⟨HiggsIF.castSite M lo, mem_cub.mpr ⟨lo, fun j => ⟨le_rfl, h j⟩, rfl⟩⟩

theorem box_ne (M : ℕ) [NeZero M] (N : ℕ) {lo hi : Fin 3 → ℤ} (h : ∀ j, lo j ≤ hi j) : (box M N lo hi).Nonempty := by
  have h1 : (Finset.image (up M N) (box M N lo hi)).Nonempty := by
    rw [box_image]
    exact cub_ne M h
  obtain ⟨z, hz⟩ := h1
  obtain ⟨x, hx, -⟩ := Finset.mem_image.mp hz
  exact ⟨x, hx⟩

theorem cub_card (M : ℕ) (lo hi : Fin 3 → ℤ) : (cub M lo hi).card ≤ ∏ j, (hi j + 1 - lo j).toNat := by
  refine Finset.card_image_le.trans ?_
  simp [Bz, Fintype.card_piFinset]

/-! ## connectedness -/

/-- the relation of ConnS. -/
def stp (M : ℕ) (S : Finset (Si M)) (u v : Si M) : Prop := u ∈ S ∧ v ∈ S ∧ NewLeanP5.dT u v ≤ 1

/-- one coordinate walks upwards. -/
theorem walk_up (M : ℕ) [NeZero M] {lo hi : Fin 3 → ℤ} (i : Fin 3) (k : ℕ) : ∀ a : Fin 3 → ℤ, (∀ j, lo j ≤ a j ∧ a j ≤ hi j) → a i + k ≤ hi i →
    Relation.ReflTransGen (stp M (cub M lo hi)) (HiggsIF.castSite M a) (HiggsIF.castSite M (Function.update a i (a i + k))) ∧
    Relation.ReflTransGen (stp M (cub M lo hi)) (HiggsIF.castSite M (Function.update a i (a i + k))) (HiggsIF.castSite M a) := by
  induction k with
  | zero => intro a _ _; simp only [Nat.cast_zero, add_zero, Function.update_eq_self]; exact ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
  | succ k ih =>
    intro a ha hk
    have hk' : a i + (k : ℤ) + 1 ≤ hi i := by push_cast at hk; linarith
    obtain ⟨h1, h2⟩ := ih a ha (by linarith)
    have m1 : HiggsIF.castSite M (Function.update a i (a i + k)) ∈ cub M lo hi := by
      refine mem_cub.mpr ⟨_, fun j => ?_, rfl⟩
      by_cases hj : j = i
      · subst hj
        rw [Function.update_self]
        have := (ha j).1
        have : (0 : ℤ) ≤ k := Int.natCast_nonneg k
        constructor <;> linarith
      · rw [Function.update_of_ne hj]; exact ha j
    have m2 : HiggsIF.castSite M (Function.update a i (a i + (k + 1 : ℕ))) ∈ cub M lo hi := by
      refine mem_cub.mpr ⟨_, fun j => ?_, rfl⟩
      by_cases hj : j = i
      · subst hj
        rw [Function.update_self]
        have := (ha j).1
        have : (0 : ℤ) ≤ k := Int.natCast_nonneg k
        push_cast
        constructor <;> linarith
      · rw [Function.update_of_ne hj]; exact ha j
    have d : ∀ j, HiggsIF.castSite M (Function.update a i (a i + k)) j = HiggsIF.castSite M (Function.update a i (a i + (k + 1 : ℕ))) j ∨
        HiggsIF.castSite M (Function.update a i (a i + (k + 1 : ℕ))) j = HiggsIF.castSite M (Function.update a i (a i + k)) j + 1 := by
      intro j
      by_cases hj : j = i
      · subst hj
        right
        simp only [HiggsIF.castSite, Function.update_self]
        push_cast
        ring
      · left
        simp only [HiggsIF.castSite, Function.update_of_ne hj]
    refine ⟨h1.tail ⟨m1, m2, dT_le_one _ _ fun j => (d j).imp id Or.inl⟩, Relation.ReflTransGen.head ⟨m2, m1, dT_le_one _ _ fun j => ?_⟩ h2⟩
    rcases d j with h | h
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr h)

/-- one coordinate walks to any value of its interval. -/
theorem walk (M : ℕ) [NeZero M] {lo hi : Fin 3 → ℤ} (i : Fin 3) (a : Fin 3 → ℤ) (ha : ∀ j, lo j ≤ a j ∧ a j ≤ hi j) (c : ℤ) (hc : lo i ≤ c ∧ c ≤ hi i) :
    Relation.ReflTransGen (stp M (cub M lo hi)) (HiggsIF.castSite M a) (HiggsIF.castSite M (Function.update a i c)) := by
  rcases le_total (a i) c with h | h
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr h)
    have e : c = a i + (k : ℤ) := by linarith
    rw [e]
    exact (walk_up M i k a ha (by linarith [hc.2])).1
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr h)
    have e : a i = c + (k : ℤ) := by linarith
    have h1 := (walk_up M (lo := lo) (hi := hi) i k (Function.update a i c) (fun j => by
      by_cases hj : j = i
      · subst hj; rw [Function.update_self]; exact hc
      · rw [Function.update_of_ne hj]; exact ha j) (by rw [Function.update_self]; linarith [(ha i).2])).2
    rw [Function.update_self, Function.update_idem, ← e, Function.update_eq_self] at h1
    exact h1

theorem cub_conn (M : ℕ) [NeZero M] {lo hi : Fin 3 → ℤ} (h : ∀ j, lo j ≤ hi j) : ConnS 1 (cub M lo hi) := by
  refine ⟨cub_ne M h, fun z hz y hy => ?_⟩
  obtain ⟨a, ha, rfl⟩ := mem_cub.mp hz
  obtain ⟨b, hb, rfl⟩ := mem_cub.mp hy
  show Relation.ReflTransGen (stp M (cub M lo hi)) _ _
  have h0 := walk M 0 a ha (b 0) (hb 0)
  have ha0 : ∀ j, lo j ≤ Function.update a 0 (b 0) j ∧ Function.update a 0 (b 0) j ≤ hi j := fun j => by
    by_cases hj : j = 0
    · subst hj; rw [Function.update_self]; exact hb 0
    · rw [Function.update_of_ne hj]; exact ha j
  have h1 := walk M 1 _ ha0 (b 1) (hb 1)
  have ha1 : ∀ j, lo j ≤ Function.update (Function.update a 0 (b 0)) 1 (b 1) j ∧ Function.update (Function.update a 0 (b 0)) 1 (b 1) j ≤ hi j := fun j => by
    by_cases hj : j = 1
    · subst hj; rw [Function.update_self]; exact hb 1
    · rw [Function.update_of_ne hj]; exact ha0 j
  have h2 := walk M 2 _ ha1 (b 2) (hb 2)
  have e : Function.update (Function.update (Function.update a 0 (b 0)) 1 (b 1)) 2 (b 2) = b := by
    funext j
    fin_cases j <;> simp [Function.update]
  rw [e] at h2
  exact (h0.trans h1).trans h2

/-! ## the distance of two boxes -/

theorem cd_cast (M : ℕ) [NeZero M] (a b : ℤ) (t : ℕ) (h1 : a + t ≤ b) (h2 : b + t ≤ a + M) (ht : 1 ≤ t) : t ≤ NewLeanP5.cd (a : ZMod M) (b : ZMod M) := by
  have hM : (0 : ℤ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  have ht' : (1 : ℤ) ≤ t := by exact_mod_cast ht
  have e1 : (((b : ZMod M) - (a : ZMod M)).val : ℤ) = b - a := by
    rw [← Int.cast_sub, ZMod.val_intCast]
    exact Int.emod_eq_of_lt (by linarith) (by linarith)
  have e2 : (((a : ZMod M) - (b : ZMod M)).val : ℤ) = a - b + M := by
    rw [← Int.cast_sub, ZMod.val_intCast, ← Int.add_emod_right]
    exact Int.emod_eq_of_lt (by linarith) (by linarith)
  refine le_min ?_ ?_
  · exact_mod_cast (show (t : ℤ) ≤ (((a : ZMod M) - (b : ZMod M)).val : ℤ) by rw [e2]; linarith)
  · exact_mod_cast (show (t : ℤ) ≤ (((b : ZMod M) - (a : ZMod M)).val : ℤ) by rw [e1]; linarith)

theorem cub_far (M : ℕ) [NeZero M] (lo hi lo' hi' : Fin 3 → ℤ) (t : ℕ) (ht : 1 ≤ t) (h1 : hi 2 + t ≤ lo' 2) (h2 : hi' 2 + t ≤ lo 2 + M) :
    ∀ z ∈ cub M lo hi, ∀ y ∈ cub M lo' hi', t ≤ NewLeanP5.dT z y ∧ z ≠ y := by
  intro z hz y hy
  obtain ⟨a, ha, rfl⟩ := mem_cub.mp hz
  obtain ⟨b, hb, rfl⟩ := mem_cub.mp hy
  have h3 : t ≤ NewLeanP5.cd (HiggsIF.castSite M a 2) (HiggsIF.castSite M b 2) :=
    cd_cast M (a 2) (b 2) t (by linarith [(ha 2).2, (hb 2).1]) (by linarith [(ha 2).1, (hb 2).2]) ht
  have h4 : t ≤ NewLeanP5.dT (HiggsIF.castSite M a) (HiggsIF.castSite M b) :=
    h3.trans (Finset.le_sup (f := fun i => NewLeanP5.cd (HiggsIF.castSite M a i) (HiggsIF.castSite M b i)) (Finset.mem_univ 2))
  refine ⟨h4, fun e => ?_⟩
  rw [e, cd_self'] at h3
  omega

/-! ## corners of plaquettes of integer points -/

theorem crn_cast (m : ℕ) [NeZero m] (x : Fin 3 → ℤ) (d : HiggsIF.Dir2) (z : Si m) (hz : z ∈ crn (Sum.inr (Sum.inr (HiggsIF.castSite m x, d)) : EC m)) :
    ∃ y : Fin 3 → ℤ, HiggsIF.castSite m y = z ∧ ∀ j, x j ≤ y j ∧ y j ≤ x j + (if j = d.1.1 ∨ j = d.1.2 then 1 else 0) := by
  have hd : d.1.1 ≠ d.1.2 := ne_of_lt d.2
  have hz' : z = HiggsIF.castSite m x ∨ z = HiggsIF.castSite m x + ev m d.1.1 ∨ z = HiggsIF.castSite m x + ev m d.1.2 ∨
      z = HiggsIF.castSite m x + ev m d.1.1 + ev m d.1.2 := by
    simpa [crn] using hz
  rcases hz' with h | h | h | h
  · exact ⟨x, h.symm, fun j => ⟨le_rfl, by split_ifs <;> linarith⟩⟩
  · refine ⟨fun j => x j + if j = d.1.1 then 1 else 0, ?_, fun j => ?_⟩
    · rw [h]; funext j; simp only [HiggsIF.castSite, Pi.add_apply, ev_apply]; push_cast; rfl
    · by_cases h1 : j = d.1.1 <;> by_cases h2 : j = d.1.2 <;> simp only [h1, h2, if_true, if_false, or_true, true_or, or_false, hd, Ne.symm hd] <;> constructor <;> linarith
  · refine ⟨fun j => x j + if j = d.1.2 then 1 else 0, ?_, fun j => ?_⟩
    · rw [h]; funext j; simp only [HiggsIF.castSite, Pi.add_apply, ev_apply]; push_cast; rfl
    · by_cases h1 : j = d.1.1 <;> by_cases h2 : j = d.1.2 <;> simp only [h1, h2, if_true, if_false, or_true, true_or, or_false, hd, Ne.symm hd] <;> constructor <;> linarith
  · refine ⟨fun j => x j + (if j = d.1.1 then 1 else 0) + if j = d.1.2 then 1 else 0, ?_, fun j => ?_⟩
    · rw [h]; funext j; simp only [HiggsIF.castSite, Pi.add_apply, ev_apply]; push_cast; rfl
    · by_cases h1 : j = d.1.1
      · have h2 : j ≠ d.1.2 := fun h2 => hd (h1.symm.trans h2)
        simp [h1, hd]
      · by_cases h2 : j = d.1.2 <;> simp [h1, h2, Ne.symm hd]

/-- a plaquette whose corners lie, divided by the side of a cube, in the intervals has its corners in the box. -/
theorem crn_box (M : ℕ) [NeZero M] (n : ℕ) (lo hi : Fin 3 → ℤ) (x : Fin 3 → ℤ) (d : HiggsIF.Dir2)
    (h : ∀ j, lo j * 5 ^ (n + 1) ≤ x j ∧ x j + (if j = d.1.1 ∨ j = d.1.2 then 1 else 0) < (hi j + 1) * 5 ^ (n + 1)) :
    ∀ z ∈ crn (Sum.inr (Sum.inr (HiggsIF.castSite (5 * side M n) x, d)) : EC (5 * side M n)), z ∈ box M (n + 1) lo hi := by
  intro z hz
  obtain ⟨y, rfl, hy⟩ := crn_cast (5 * side M n) x d z hz
  refine mem_box.mpr ?_
  have h1 : up M (n + 1) (HiggsIF.castSite (5 * side M n) y) = HiggsIF.castSite M (fun j => y j / 5 ^ (n + 1)) := up_cast M (n + 1) y
  refine mem_cub.mpr ⟨fun j => y j / 5 ^ (n + 1), fun j => ⟨?_, ?_⟩, h1.symm⟩
  · exact (Int.le_ediv_iff_mul_le (by positivity)).mpr ((h j).1.trans (hy j).1)
  · exact Int.lt_add_one_iff.mp ((Int.ediv_lt_iff_lt_mul (by positivity)).mpr ((hy j).2.trans_lt (h j).2))

/-! ## the observable reads finitely many plaquettes -/

theorem comb_curv {F : HiggsIF.Cfg ℤ → ℂ} (h : PR31CC.CurvComb F) (ω ω' : HiggsIF.Cfg ℤ) (e : ω.1 = ω'.1) : F ω = F ω' := by
  obtain ⟨k, z, P, c, rfl⟩ := h
  simp only [PR31CC.curvChar, e]

theorem fin_read {F : HiggsIF.Cfg ℤ → ℂ} (h : PR31CC.CurvComb F) (h' : NewLeanP5.IsPosTime F) :
    ∃ P : Finset (HiggsIF.Plaq ℤ), (∀ p ∈ P, 0 ≤ p.1 2) ∧ ∀ ω ω' : HiggsIF.Cfg ℤ, (∀ p ∈ P, ω.1 p = ω'.1 p) → F ω = F ω' := by
  obtain ⟨P, X, hP, -, hF⟩ := h'
  refine ⟨P, hP, fun ω ω' e => ?_⟩
  rw [comb_curv h ω' (ω'.1, ω.2) rfl]
  exact hF _ _ e fun _ _ => rfl

theorem bd_ex (P : Finset (HiggsIF.Plaq ℤ)) : ∃ D : ℕ, ∀ p ∈ P, ∀ j, -(D : ℤ) ≤ p.1 j ∧ p.1 j ≤ D := by
  refine ⟨P.sup fun p => univ.sup fun j => (p.1 j).natAbs, fun p hp j => ?_⟩
  have h1 : (p.1 j).natAbs ≤ P.sup fun p => univ.sup fun j => (p.1 j).natAbs :=
    (Finset.le_sup (f := fun j => (p.1 j).natAbs) (Finset.mem_univ j)).trans (Finset.le_sup (f := fun p : HiggsIF.Plaq ℤ => univ.sup fun j => (p.1 j).natAbs) hp)
  omega

/-! ## the pull back under a symmetry without a permutation -/

/-- the base point of the image of a plaquette. -/
def pos (g : HiggsIF.LatSym ℤ) (p : HiggsIF.Plaq ℤ) : Fin 3 → ℤ := g.act p.1 + g.corner p.2.1.1 + g.corner p.2.1.2

theorem pull_eq (g : HiggsIF.LatSym ℤ) (hg : g.perm = 1) (ω : HiggsIF.Cfg ℤ) (p : HiggsIF.Plaq ℤ) :
    (HiggsIF.pull g ω).1 p = ((g.sgn p.2.1.1 * g.sgn p.2.1.2 : ℤˣ) : ℤ) * ω.1 (pos g p, p.2) := by
  have h : p.2.1.1 < p.2.1.2 := p.2.2
  simp only [HiggsIF.pull, HiggsIF.evalAnti, hg, Equiv.Perm.one_apply, h, dif_pos]
  rfl

theorem pos_shift (s : ℤ) (p : HiggsIF.Plaq ℤ) (j : Fin 3) : pos (NewLeanGen.shiftT s) p j = p.1 j + if j = 2 then s else 0 := by
  simp [pos, NewLeanGen.shiftT, HiggsIF.LatSym.act, HiggsIF.LatSym.corner, Pi.single_apply, Equiv.Perm.one_def]

theorem pos_refl (p : HiggsIF.Plaq ℤ) (j : Fin 3) : pos NewLeanGen.R0 p j = if j = 2 then -p.1 2 - (if p.2.1.2 = 2 then 1 else 0) else p.1 j := by
  obtain ⟨x, ⟨⟨a, b⟩, hab⟩⟩ := p
  simp only at hab
  fin_cases a <;> fin_cases b <;> first | (exact absurd hab (by decide)) | (fin_cases j <;>
    simp [pos, NewLeanGen.R0, HiggsIF.LatSym.act, HiggsIF.LatSym.corner, HiggsIF.unitVec, Pi.single_apply, Equiv.Perm.one_def, sub_eq_add_neg])

/-! ## the function on the torus -/

/-- the function of the curvature on the torus. -/
noncomputable def Xf (F : HiggsIF.Cfg ℤ → ℂ) (g : HiggsIF.LatSym ℤ) (m : ℕ) (G : Pl m → ℝ) : ℂ := F (HiggsIF.pull g (HiggsIF.per m (G, 0)))

theorem Xf_eq {F : HiggsIF.Cfg ℤ → ℂ} (h : PR31CC.CurvComb F) (g : HiggsIF.LatSym ℤ) (m : ℕ) (ω : HiggsIF.Cfg (ZMod m)) :
    F (HiggsIF.pull g (HiggsIF.per m ω)) = Xf F g m ω.1 := comb_curv h _ _ rfl

theorem Xf_meas {F : HiggsIF.Cfg ℤ → ℂ} (h : Measurable F) (g : HiggsIF.LatSym ℤ) (hg : g.perm = 1) (m : ℕ) : Measurable (Xf F g m) := by
  refine h.comp (Measurable.prodMk (measurable_pi_iff.mpr fun p => ?_) (measurable_pi_iff.mpr fun x => ?_))
  · have e : (fun G : Pl m → ℝ => (HiggsIF.pull g (HiggsIF.per m (G, 0))).1 p) =
        fun G : Pl m → ℝ => (((g.sgn p.2.1.1 * g.sgn p.2.1.2 : ℤˣ) : ℤ) : ℝ) * G (HiggsIF.castSite m (pos g p), p.2) := by
      funext G
      exact pull_eq g hg _ p
    exact e ▸ (measurable_pi_apply _).const_mul _
  · exact measurable_const

theorem Xf_read {F : HiggsIF.Cfg ℤ → ℂ} {P : Finset (HiggsIF.Plaq ℤ)} (h : ∀ ω ω' : HiggsIF.Cfg ℤ, (∀ p ∈ P, ω.1 p = ω'.1 p) → F ω = F ω')
    (g : HiggsIF.LatSym ℤ) (hg : g.perm = 1) (m : ℕ) (G G' : Pl m → ℝ) (hG : ∀ p ∈ P, G (HiggsIF.castSite m (pos g p), p.2) = G' (HiggsIF.castSite m (pos g p), p.2)) :
    Xf F g m G = Xf F g m G' := by
  refine h _ _ fun p hp => ?_
  rw [pull_eq g hg, pull_eq g hg]
  exact congrArg _ (hG p hp)

/-! ## the expectations -/

theorem mean_eq (m m' : ℕ) (e : m = m') [NeZero m] [NeZero m'] (c : HiggsIF.Coeffs) (hc : c.κ = 1) (A : HiggsIF.Cfg ℤ → ℂ) (H : (Pl m' → ℝ) → ℂ)
    (hH : Measurable H) (hb : ∃ C : ℝ, ∀ G, ‖H G‖ ≤ C) (hA : ∀ ω : HiggsIF.Cfg (ZMod m'), A (HiggsIF.per m' ω) = H ω.1) :
    HiggsIF.torusExp (ZMod m) c (fun ω => A (HiggsIF.per m ω)) = int0 (n := m') c.γ c.lam c.ρ0 c.δm H / int0 (n := m') c.γ c.lam c.ρ0 c.δm (fun _ => 1) := by
  subst e
  rw [← (start m c H hc hH hb).1]
  congr 1
  funext ω
  exact hA ω

theorem tm_eq [LamR] (δ₀ l dm : ℝ) (hδ : 0 < δ₀) (n M : ℕ) [NeZero M] (A : HiggsIF.Cfg ℤ → ℂ) (H : (Pl (5 * side M n) → ℝ) → ℂ)
    (hH : Measurable H) (hb : ∃ C : ℝ, ∀ G, ‖H G‖ ≤ C) (hA : ∀ ω : HiggsIF.Cfg (ZMod (5 * side M n)), A (HiggsIF.per (5 * side M n) ω) = H ω.1) :
    ShipMain.torusMean δ₀ hδ l (n + 1) M dm A = int0 (n := 5 * side M n) (NewLeanP5.cf δ₀ l hδ (n + 1) dm).γ (NewLeanP5.cf δ₀ l hδ (n + 1) dm).lam (NewLeanP5.cf δ₀ l hδ (n + 1) dm).ρ0 dm H /
      int0 (n := 5 * side M n) (NewLeanP5.cf δ₀ l hδ (n + 1) dm).γ (NewLeanP5.cf δ₀ l hδ (n + 1) dm).lam (NewLeanP5.cf δ₀ l hδ (n + 1) dm).ρ0 dm (fun _ => 1) :=
  mean_eq (M * 5 ^ (n + 1)) (5 * side M n) (sideEq M (n + 1)).symm (NewLeanP5.cf δ₀ l hδ (n + 1) dm) rfl A H hH hb hA

/-! ## the two boxes -/

def lo0 (D : ℕ) : Fin 3 → ℤ := fun _ => -(D : ℤ) - 1
def hi0 (D : ℕ) : Fin 3 → ℤ := fun j => if j = 2 then 0 else (D : ℤ) + 1
def lo1 (D t : ℕ) : Fin 3 → ℤ := fun j => if j = 2 then (t : ℤ) else -(D : ℤ) - 1
def hi1 (D t : ℕ) : Fin 3 → ℤ := fun j => if j = 2 then (t : ℤ) + D + 1 else (D : ℤ) + 1

theorem lohi0 (D : ℕ) : ∀ j, lo0 D j ≤ hi0 D j := fun j => by simp only [lo0, hi0]; split_ifs <;> omega
theorem lohi1 (D t : ℕ) : ∀ j, lo1 D t j ≤ hi1 D t j := fun j => by simp only [lo1, hi1]; split_ifs <;> omega

theorem card0 (M D : ℕ) : (cub M (lo0 D) (hi0 D)).card ≤ (2 * D + 3) * (2 * D + 3) * (D + 2) := by
  refine (cub_card M _ _).trans (le_of_eq ?_)
  rw [Fin.prod_univ_three]
  have h0 : (hi0 D 0 + 1 - lo0 D 0).toNat = 2 * D + 3 := by simp only [lo0, hi0]; norm_num; omega
  have h1 : (hi0 D 1 + 1 - lo0 D 1).toNat = 2 * D + 3 := by simp only [lo0, hi0]; norm_num; omega
  have h2 : (hi0 D 2 + 1 - lo0 D 2).toNat = D + 2 := by simp only [lo0, hi0]; norm_num; omega
  rw [h0, h1, h2]

theorem card1 (M D t : ℕ) : (cub M (lo1 D t) (hi1 D t)).card ≤ (2 * D + 3) * (2 * D + 3) * (D + 2) := by
  refine (cub_card M _ _).trans (le_of_eq ?_)
  rw [Fin.prod_univ_three]
  have h0 : (hi1 D t 0 + 1 - lo1 D t 0).toNat = 2 * D + 3 := by simp only [lo1, hi1]; norm_num; omega
  have h1 : (hi1 D t 1 + 1 - lo1 D t 1).toNat = 2 * D + 3 := by simp only [lo1, hi1]; norm_num; omega
  have h2 : (hi1 D t 2 + 1 - lo1 D t 2).toNat = D + 2 := by simp only [lo1, hi1]; norm_num; omega
  rw [h0, h1, h2]

theorem fits0 (D n : ℕ) (p : HiggsIF.Plaq ℤ) (hp : ∀ j, -(D : ℤ) ≤ p.1 j ∧ p.1 j ≤ D) (h0 : 0 ≤ p.1 2) (j : Fin 3) :
    lo0 D j * 5 ^ (n + 1) ≤ pos NewLeanGen.R0 p j ∧ pos NewLeanGen.R0 p j + (if j = p.2.1.1 ∨ j = p.2.1.2 then 1 else 0) < (hi0 D j + 1) * 5 ^ (n + 1) := by
  have hL : (1 : ℤ) ≤ 5 ^ (n + 1) := one_le_pow₀ (by norm_num)
  have hD : (0 : ℤ) ≤ D := Int.natCast_nonneg D
  have hlt : p.2.1.1 ≠ 2 := fun h => absurd p.2.2 (by rw [h]; exact not_lt.mpr (Fin.le_last _))
  have hj := hp j
  have hj2 := hp 2
  rw [pos_refl]
  simp only [lo0, hi0]
  by_cases h2 : j = 2
  · subst h2
    simp only [if_true]
    by_cases h3 : p.2.1.2 = 2
    · simp only [h3, if_true, or_true]
      constructor <;> nlinarith
    · have h4 : ¬ ((2 : Fin 3) = p.2.1.1 ∨ (2 : Fin 3) = p.2.1.2) := fun h => h.elim (fun h => hlt h.symm) fun h => h3 h.symm
      simp only [h3, h4, if_false]
      constructor <;> nlinarith
  · simp only [h2, if_false]
    constructor
    · nlinarith
    · split_ifs <;> nlinarith

theorem fits1 (D n t : ℕ) (p : HiggsIF.Plaq ℤ) (hp : ∀ j, -(D : ℤ) ≤ p.1 j ∧ p.1 j ≤ D) (h0 : 0 ≤ p.1 2) (j : Fin 3) :
    lo1 D t j * 5 ^ (n + 1) ≤ pos (NewLeanGen.shiftT ((t * 5 ^ (n + 1) : ℕ) : ℤ)) p j ∧
      pos (NewLeanGen.shiftT ((t * 5 ^ (n + 1) : ℕ) : ℤ)) p j + (if j = p.2.1.1 ∨ j = p.2.1.2 then 1 else 0) < (hi1 D t j + 1) * 5 ^ (n + 1) := by
  have hL : (1 : ℤ) ≤ 5 ^ (n + 1) := one_le_pow₀ (by norm_num)
  have hD : (0 : ℤ) ≤ D := Int.natCast_nonneg D
  have hj := hp j
  have hs : ((t * 5 ^ (n + 1) : ℕ) : ℤ) = (t : ℤ) * 5 ^ (n + 1) := by push_cast; rfl
  have hi : (0 : ℤ) ≤ (if j = p.2.1.1 ∨ j = p.2.1.2 then 1 else 0) ∧ (if j = p.2.1.1 ∨ j = p.2.1.2 then (1 : ℤ) else 0) ≤ 1 := by split_ifs <;> norm_num
  rw [pos_shift, hs]
  simp only [lo1, hi1]
  by_cases h2 : j = 2
  · subst h2
    simp only [if_true]
    constructor <;> nlinarith
  · simp only [h2, if_false]
    constructor <;> nlinarith

/-- the two boxes. -/
noncomputable def bxs (M : ℕ) [NeZero M] (n D t : ℕ) : Fin 2 → Finset (Si (side M (n + 1)))
  | 0 => box M (n + 1) (lo0 D) (hi0 D)
  | 1 => box M (n + 1) (lo1 D t) (hi1 D t)

/-- the two functions. -/
noncomputable def Xs (F : HiggsIF.Cfg ℤ → ℂ) (n t m : ℕ) : Fin 2 → (Pl m → ℝ) → ℂ
  | 0 => fun G => star (Xf F NewLeanGen.R0 m G)
  | 1 => Xf F (NewLeanGen.shiftT ((t * 5 ^ (n + 1) : ℕ) : ℤ)) m

theorem Xs_meas {F : HiggsIF.Cfg ℤ → ℂ} (h : Measurable F) (n t m : ℕ) : ∀ i, Measurable (Xs F n t m i) :=
  Fin.forall_fin_two.mpr ⟨continuous_star.measurable.comp (Xf_meas h NewLeanGen.R0 rfl m), Xf_meas h _ rfl m⟩

theorem Xs_bd {F : HiggsIF.Cfg ℤ → ℂ} {C : ℝ} (h : ∀ ω, ‖F ω‖ ≤ C) (n t m : ℕ) : ∀ i G, ‖Xs F n t m i G‖ ≤ C :=
  Fin.forall_fin_two.mpr ⟨fun G => (norm_star _).le.trans (h _), fun G => h _⟩

theorem Xs_read {F : HiggsIF.Cfg ℤ → ℂ} {P : Finset (HiggsIF.Plaq ℤ)} (hP : ∀ p ∈ P, 0 ≤ p.1 2)
    (h : ∀ ω ω' : HiggsIF.Cfg ℤ, (∀ p ∈ P, ω.1 p = ω'.1 p) → F ω = F ω') {D : ℕ} (hD : ∀ p ∈ P, ∀ j, -(D : ℤ) ≤ p.1 j ∧ p.1 j ≤ D) (n t M : ℕ) [NeZero M] :
    ∀ i (G G' : Pl (5 * side M n) → ℝ), (∀ q : Pl (5 * side M n), (∀ z ∈ crn (Sum.inr (Sum.inr q) : EC (5 * side M n)), z ∈ bxs M n D t i) → G q = G' q) →
      Xs F n t (5 * side M n) i G = Xs F n t (5 * side M n) i G' :=
  Fin.forall_fin_two.mpr ⟨fun G G' hG => congrArg star (Xf_read h NewLeanGen.R0 rfl _ G G' fun p hp =>
      hG _ (crn_box M n (lo0 D) (hi0 D) (pos NewLeanGen.R0 p) p.2 (fits0 D n p (hD p hp) (hP p hp)))),
    fun G G' hG => Xf_read h _ rfl _ G G' fun p hp =>
      hG _ (crn_box M n (lo1 D t) (hi1 D t) _ p.2 (fits1 D n t p (hD p hp) (hP p hp)))⟩

theorem bxs_prop (M : ℕ) [NeZero M] (n D t : ℕ) (I : DecidableEq (Si M)) : ∀ i, (bxs M n D t i).Nonempty ∧ ConnS 1 (@Finset.image _ _ I (up M (n + 1)) (bxs M n D t i)) ∧
    (@Finset.image _ _ I (up M (n + 1)) (bxs M n D t i)).card ≤ (2 * D + 3) * (2 * D + 3) * (D + 2) := by
  refine Fin.forall_fin_two.mpr ⟨⟨box_ne M (n + 1) (lohi0 D), ?_⟩, ⟨box_ne M (n + 1) (lohi1 D t), ?_⟩⟩
  · show ConnS 1 (@Finset.image _ _ I (up M (n + 1)) (box M (n + 1) (lo0 D) (hi0 D))) ∧ (@Finset.image _ _ I (up M (n + 1)) (box M (n + 1) (lo0 D) (hi0 D))).card ≤ _
    rw [box_image]
    exact ⟨cub_conn M (lohi0 D), card0 M D⟩
  · show ConnS 1 (@Finset.image _ _ I (up M (n + 1)) (box M (n + 1) (lo1 D t) (hi1 D t))) ∧ (@Finset.image _ _ I (up M (n + 1)) (box M (n + 1) (lo1 D t) (hi1 D t))).card ≤ _
    rw [box_image]
    exact ⟨cub_conn M (lohi1 D t), card1 M D t⟩

theorem bxs_far (M : ℕ) [NeZero M] (n D t : ℕ) (ht : 1 ≤ t) (hM : 2 * t + 2 * D + 2 ≤ M) (I : DecidableEq (Si M)) :
    ∀ z ∈ @Finset.image _ _ I (up M (n + 1)) (bxs M n D t 0), ∀ y ∈ @Finset.image _ _ I (up M (n + 1)) (bxs M n D t 1), t ≤ NewLeanP5.dT z y + 0 ∧ z ≠ y := by
  show ∀ z ∈ @Finset.image _ _ I (up M (n + 1)) (box M (n + 1) (lo0 D) (hi0 D)), ∀ y ∈ @Finset.image _ _ I (up M (n + 1)) (box M (n + 1) (lo1 D t) (hi1 D t)), _
  rw [box_image, box_image]
  have hM' : (2 * t + 2 * D + 2 : ℤ) ≤ M := by exact_mod_cast hM
  refine cub_far M _ _ _ _ t ht ?_ ?_
  · simp [hi0, lo1]
  · simp only [hi1, lo0, if_true]
    linarith

end ObP

open ObP in
/-- **The observables** (statement of the module `PaperTopG`). -/
theorem obsLaw [LamR] : ObsLaw := by
  intro F hF hC hT n
  obtain ⟨P, hP, hR⟩ := fin_read hC hT
  obtain ⟨D, hD⟩ := bd_ex P
  obtain ⟨C, hB⟩ := hF.bounded
  have hB' : ∀ ω, ‖F ω‖ ≤ max C 0 := fun ω => (hB ω).trans (le_max_left _ _)
  refine ⟨max C 0, (2 * D + 3) * (2 * D + 3) * (D + 2), 0, le_max_right _ _, Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega), fun t ht => ⟨2 * t + 2 * D + 2, ?_⟩⟩
  intro M _ hM
  refine ⟨Xs F n t (5 * side M n), bxs M n D t, Xs_meas hF.measurable n t _, Xs_bd hB' n t _, Xs_read hP hR hD n t M, bxs_prop M n D t _, bxs_far M n D t ht hM _, ?_⟩
  intro δ₀ l dm hδ
  have m0 := Xs_meas hF.measurable n t (5 * side M n) 0
  have m1 := Xs_meas hF.measurable n t (5 * side M n) 1
  have b0 := Xs_bd hB' n t (5 * side M n) 0
  have b1 := Xs_bd hB' n t (5 * side M n) 1
  refine ⟨tm_eq δ₀ l dm hδ n M _ _ m0 ⟨_, b0⟩ fun ω => ?_, tm_eq δ₀ l dm hδ n M _ _ m1 ⟨_, b1⟩ fun ω => ?_, tm_eq δ₀ l dm hδ n M _ _ (m0.mul m1) ⟨max C 0 * max C 0, fun G => ?_⟩ fun ω => ?_⟩
  · exact congrArg star (Xf_eq hC NewLeanGen.R0 _ ω)
  · exact Xf_eq hC _ _ ω
  · exact (norm_mul_le _ _).trans (mul_le_mul (b0 G) (b1 G) (norm_nonneg _) (le_max_right _ _))
  · exact congrArg₂ (· * ·) (congrArg star (Xf_eq hC NewLeanGen.R0 _ ω)) (Xf_eq hC _ _ ω)

end PaperLean

#print axioms PaperLean.obsLaw
