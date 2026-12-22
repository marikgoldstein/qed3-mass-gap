import PaperS63

set_option autoImplicit false

open Finset Matrix
open scoped BigOperators

/-!
# Lemma 8.3 of the paper (determinants that see several regions): the proof

Part A: distances, lengths of paths, the sum over all words and paths (steps 3 to 6 of the proof).
Part B: derivatives of `log det` and of the trace of a word in one coordinate (step 1).
Part C: the mixed difference is a sum of traces at one point of the cube (step 2).
Part D: the lemma.
-/

namespace PaperLean

noncomputable section

variable {V I : Type} [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I]

/-! ## Part A. Distances and the sums over paths -/

omit [Fintype V] [DecidableEq V] in
theorem LabelDist.nonneg (D : LabelDist V) (x y : V) : 0 ≤ D.d x y := by
  have h := D.tri x y x
  rw [D.self, D.symm y x] at h
  linarith

omit [Fintype V] [DecidableEq V] in
theorem LabelDist.toSet_exists (D : LabelDist V) (x : V) {c : Finset V} (hc : c.Nonempty) :
    ∃ p ∈ c, D.toSet x c = D.d x p := by
  have : Nonempty c := hc.to_subtype
  obtain ⟨p, hp⟩ := exists_eq_ciInf_of_finite (f := fun p : c => D.d x p)
  exact ⟨p, p.2, hp.symm⟩

omit [Fintype V] [DecidableEq V] in
theorem LabelDist.toSet_nonneg (D : LabelDist V) (x : V) {c : Finset V} (hc : c.Nonempty) : 0 ≤ D.toSet x c := by
  obtain ⟨p, _, hp⟩ := D.toSet_exists x hc
  rw [hp]
  exact D.nonneg x p

/-- the length of the step `x → u → v` through the region `i`. -/
def stepLen (D : LabelDist V) (Rg : I → Finset V) (i : I) (x u v : V) : ℝ :=
  D.d x u + (D.d u v + D.toSet u (Rg i) + D.toSet v (Rg i))

/-- the sum over the paths from `x` through the regions of the word to `z`, with decay `s`. -/
def pathSum (D : LabelDist V) (Rg : I → Finset V) (s : ℝ) : List I → V → V → ℝ
  | [], x, z => if x = z then 1 else 0
  | i :: w, x, z => ∑ u, ∑ v, Real.exp (-s * stepLen D Rg i x u v) * pathSum D Rg s w v z

/-- every path from `x` through the regions of the word to `z` has length at least `t`. -/
def PathGe (D : LabelDist V) (Rg : I → Finset V) : List I → V → V → ℝ → Prop
  | [], x, z, t => x = z → t ≤ 0
  | i :: w, x, z, t => ∀ u v, PathGe D Rg w v z (t - stepLen D Rg i x u v)

omit [Fintype I] [DecidableEq I] in
theorem pathSum_nonneg (D : LabelDist V) (Rg : I → Finset V) (s : ℝ) (w : List I) :
    ∀ x z, 0 ≤ pathSum D Rg s w x z := by
  induction w with
  | nil => intro x z; simp only [pathSum]; split_ifs <;> norm_num
  | cons i w ih =>
    intro x z
    simp only [pathSum]
    exact Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => mul_nonneg (Real.exp_nonneg _) (ih v z)

omit [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I] in
theorem PathGe.mono {D : LabelDist V} {Rg : I → Finset V} (w : List I) :
    ∀ {x z : V} {t t' : ℝ}, t' ≤ t → PathGe D Rg w x z t → PathGe D Rg w x z t' := by
  induction w with
  | nil => intro x z t t' h H hx; exact h.trans (H hx)
  | cons i w ih => intro x z t t' h H u v; exact ih (by linarith) (H u v)

omit [Fintype I] [DecidableEq I] in
/-- a lower bound of the lengths is taken out of the sum, at the price of a part `θ` of the decay. -/
theorem pathSum_le_of_pathGe (D : LabelDist V) (Rg : I → Finset V) {s θ : ℝ} (hθ : 0 ≤ θ) (w : List I) :
    ∀ (x z : V) (t : ℝ), PathGe D Rg w x z t →
      pathSum D Rg (s + θ) w x z ≤ Real.exp (-θ * t) * pathSum D Rg s w x z := by
  induction w with
  | nil =>
    intro x z t H
    simp only [pathSum]
    split_ifs with h
    · have := H h
      rw [mul_one]
      exact Real.one_le_exp (by nlinarith)
    · simp
  | cons i w ih =>
    intro x z t H
    simp only [pathSum]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    refine (mul_le_mul_of_nonneg_left (ih v z _ (H u v)) (Real.exp_nonneg _)).trans (le_of_eq ?_)
    rw [← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
    congr 2
    ring

/-- the length of the open path `x → l → z`. -/
def openLen (D : LabelDist V) : V → List V → V → ℝ
  | x, [], z => D.d x z
  | x, y :: l, z => D.d x y + openLen D y l z

omit [Fintype V] [DecidableEq V] in
theorem closedLen_cons (D : LabelDist V) (x : V) (l : List V) : D.closedLen (x :: l) = openLen D x l x := by
  have key : ∀ (l : List V) (x z : V), ((x :: l).zipWith D.d (l ++ [z])).sum = openLen D x l z := by
    intro l
    induction l with
    | nil => intro x z; simp [openLen]
    | cons y l ih =>
      intro x z
      have := ih y z
      simp only [List.cons_append, List.zipWith_cons_cons, List.sum_cons, openLen] at this ⊢
      rw [this]
  exact key l x x

omit [Fintype V] [DecidableEq V] in
theorem openLen_nonneg (D : LabelDist V) (l : List V) : ∀ x z, 0 ≤ openLen D x l z := by
  induction l with
  | nil => intro x z; exact D.nonneg x z
  | cons y l ih => intro x z; exact add_nonneg (D.nonneg x y) (ih y z)

omit [Fintype V] [DecidableEq V] in
theorem openLen_le (D : LabelDist V) (l : List V) (x y z : V) : openLen D x l z ≤ D.d x y + openLen D y l z := by
  cases l with
  | nil => exact D.tri x y z
  | cons p l => simp only [openLen]; have := D.tri x y p; linarith

omit [Fintype V] [DecidableEq V] in
theorem closedLen_nonneg (D : LabelDist V) (l : List V) : 0 ≤ D.closedLen l := by
  cases l with
  | nil => exact le_refl _
  | cons x l => rw [closedLen_cons]; exact openLen_nonneg D l x x

omit [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I] in
theorem tour_le (D : LabelDist V) (Rg : I → Finset V) (J : Finset I) (l : List V)
    (h : ∀ i ∈ J, ∃ x ∈ l, x ∈ Rg i) : D.tour Rg J ≤ D.closedLen l :=
  csInf_le ⟨0, by rintro t ⟨l, _, rfl⟩; exact closedLen_nonneg D l⟩ ⟨l, h, rfl⟩

omit [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I] in
/-- there is a label `p` of the region on the way from `u` to `v`, at a cost of at most the two distances. -/
theorem exists_through (D : LabelDist V) (Rg : I → Finset V) (hne : ∀ i, (Rg i).Nonempty) (i : I) (u v : V) :
    ∃ p ∈ Rg i, D.d u p + D.d p v ≤ D.d u v + D.toSet u (Rg i) + D.toSet v (Rg i) := by
  obtain ⟨p, hp, hpu⟩ := D.toSet_exists u (hne i)
  obtain ⟨q, hq, hqv⟩ := D.toSet_exists v (hne i)
  rcases le_total (D.d u p) (D.d v q) with h | h
  · refine ⟨p, hp, ?_⟩
    have h1 := D.tri p u v
    rw [D.symm p u] at h1
    linarith
  · refine ⟨q, hq, ?_⟩
    have h1 := D.tri u v q
    rw [D.symm q v]
    linarith

omit [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I] in
theorem pathGe_of_open (D : LabelDist V) (Rg : I → Finset V) (hne : ∀ i, (Rg i).Nonempty) (w : List I) :
    ∀ (x z : V) (t : ℝ), (∀ l : List V, (∀ i ∈ w, ∃ p ∈ l, p ∈ Rg i) → t ≤ openLen D x l z) → PathGe D Rg w x z t := by
  induction w with
  | nil =>
    intro x z t H hx
    have := H [] (by simp)
    subst hx
    simpa [openLen, D.self] using this
  | cons i w ih =>
    intro x z t H u v
    obtain ⟨p, hp, hpl⟩ := exists_through D Rg hne i u v
    refine ih v z _ fun l hl => ?_
    have h1 := H (p :: l) (by
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact ⟨p, by simp, hp⟩
      · obtain ⟨q, hq, hq'⟩ := hl j hj
        exact ⟨q, by simp [hq], hq'⟩)
    simp only [openLen] at h1
    have h2 := openLen_le D l p v z
    have h3 := D.tri x u p
    simp only [stepLen]
    linarith

omit [Fintype V] [Fintype I] [DecidableEq V] in
/-- the closed paths through the regions of a word are at least as long as the shortest tour. -/
theorem pathGe_tour (D : LabelDist V) (Rg : I → Finset V) (hne : ∀ i, (Rg i).Nonempty) (w : List I) (x : V) :
    PathGe D Rg w x x (D.tour Rg w.toFinset) := by
  refine pathGe_of_open D Rg hne w x x _ fun l hl => ?_
  rw [← closedLen_cons]
  refine tour_le D Rg _ _ fun i hi => ?_
  obtain ⟨p, hp, hp'⟩ := hl i (List.mem_toFinset.mp hi)
  exact ⟨p, by simp [hp], hp'⟩

omit [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I] in
theorem sep_step (D : LabelDist V) (Rg : I → Finset V) (hne : ∀ i, (Rg i).Nonempty) {d₀ : ℝ}
    (hsep : ∀ i j, i ≠ j → ∀ x ∈ Rg i, ∀ y ∈ Rg j, d₀ ≤ D.d x y) {i j : I} (hij : j ≠ i) (v u : V) :
    d₀ ≤ D.toSet v (Rg j) + D.d v u + D.toSet u (Rg i) := by
  obtain ⟨p, hp, hpv⟩ := D.toSet_exists v (hne j)
  obtain ⟨q, hq, hqu⟩ := D.toSet_exists u (hne i)
  have h := hsep j i hij p hp q hq
  have h1 := D.tri p v q
  have h2 := D.tri v u q
  rw [D.symm p v] at h1
  linarith

omit [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I] in
theorem pathGe_sep_aux (D : LabelDist V) (Rg : I → Finset V) (hne : ∀ i, (Rg i).Nonempty) {d₀ : ℝ}
    (hsep : ∀ i j, i ≠ j → ∀ x ∈ Rg i, ∀ y ∈ Rg j, d₀ ≤ D.d x y) (w : List I) :
    ∀ (j : I) (v z : V), (j :: w).Nodup → PathGe D Rg w v z (w.length * d₀ - D.toSet v (Rg j)) := by
  induction w with
  | nil =>
    intro j v z _ _
    have := D.toSet_nonneg v (hne j)
    simp only [List.length_nil, Nat.cast_zero, zero_mul]
    linarith
  | cons i w ih =>
    intro j v z hn u v'
    have hij : j ≠ i := by
      intro h; subst h; simp at hn
    refine PathGe.mono w ?_ (ih i v' z (List.nodup_cons.mp hn).2)
    have h1 := sep_step D Rg hne hsep hij v u
    have h2 := D.nonneg u v'
    simp only [stepLen, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

omit [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I] in
/-- a path through the regions of a word without repetition has the length `d₀` for each step to another region. -/
theorem pathGe_sep (D : LabelDist V) (Rg : I → Finset V) (hne : ∀ i, (Rg i).Nonempty) {d₀ : ℝ}
    (hsep : ∀ i j, i ≠ j → ∀ x ∈ Rg i, ∀ y ∈ Rg j, d₀ ≤ D.d x y) (i : I) (w : List I) (hn : (i :: w).Nodup) (x z : V) :
    PathGe D Rg (i :: w) x z (w.length * d₀) := by
  intro u v
  refine PathGe.mono w ?_ (pathGe_sep_aux D Rg hne hsep w i v z hn)
  have h1 := D.nonneg x u
  have h2 := D.nonneg u v
  have h3 := D.toSet_nonneg u (hne i)
  simp only [stepLen]
  linarith

omit [Fintype I] in
/-- steps 4 and 5 of the proof together. -/
theorem pathSum_gain (D : LabelDist V) (Rg : I → Finset V) (hne : ∀ i, (Rg i).Nonempty) {κ d₀ : ℝ} (hκ : 0 < κ)
    (hsep : ∀ i j, i ≠ j → ∀ x ∈ Rg i, ∀ y ∈ Rg j, d₀ ≤ D.d x y) (i : I) (w : List I) (hn : (i :: w).Nodup) (x : V) :
    Real.exp (κ / 2 * D.tour Rg (i :: w).toFinset) * pathSum D Rg κ (i :: w) x x ≤
      Real.exp (-(κ / 4) * (w.length * d₀)) * pathSum D Rg (κ / 4) (i :: w) x x := by
  have h1 := pathSum_le_of_pathGe D Rg (s := κ / 2) (θ := κ / 2) (by linarith) (i :: w) x x _
    (pathGe_tour D Rg hne (i :: w) x)
  have h2 := pathSum_le_of_pathGe D Rg (s := κ / 4) (θ := κ / 4) (by linarith) (i :: w) x x _
    (pathGe_sep D Rg hne hsep i w hn x x)
  rw [show κ / 2 + κ / 2 = κ by ring] at h1
  rw [show κ / 4 + κ / 4 = κ / 2 by ring] at h2
  refine (mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 (Real.exp_nonneg _)))
    (Real.exp_nonneg _)).trans (le_of_eq ?_)
  rw [← mul_assoc, ← Real.exp_add, show κ / 2 * D.tour Rg (i :: w).toFinset + -(κ / 2) * D.tour Rg (i :: w).toFinset = 0 by ring,
    Real.exp_zero, one_mul]
/-! ## The sum over all words of a given length -/

/-- all words of length `n`. -/
def wordsOf (I : Type) [Fintype I] [DecidableEq I] : ℕ → Finset (List I)
  | 0 => {[]}
  | n + 1 => (Finset.univ ×ˢ wordsOf I n).image fun p => p.1 :: p.2

theorem mem_wordsOf (n : ℕ) : ∀ w : List I, w ∈ wordsOf I n ↔ w.length = n := by
  induction n with
  | zero => intro w; simp [wordsOf]
  | succ n ih =>
    intro w
    cases w with
    | nil => simp [wordsOf]
    | cons i w => simp [wordsOf, ih]

theorem sum_wordsOf_succ (n : ℕ) (f : List I → ℝ) :
    ∑ w ∈ wordsOf I (n + 1), f w = ∑ i, ∑ w ∈ wordsOf I n, f (i :: w) := by
  rw [wordsOf, Finset.sum_image, Finset.sum_product]
  rintro ⟨a, b⟩ _ ⟨a', b'⟩ _ h
  simpa using h

omit [Fintype I] [DecidableEq V] [DecidableEq I] in
theorem sum_exp_toSet_le (D : LabelDist V) (Rg : I → Finset V) (hne : ∀ i, (Rg i).Nonempty) {s S : ℝ}
    (hS : ∀ x, ∑ y, Real.exp (-s * D.d x y) ≤ S) (i : I) :
    ∑ u, Real.exp (-s * D.toSet u (Rg i)) ≤ (Rg i).card * S := by
  calc ∑ u, Real.exp (-s * D.toSet u (Rg i)) ≤ ∑ u, ∑ p ∈ Rg i, Real.exp (-s * D.d p u) := by
        refine Finset.sum_le_sum fun u _ => ?_
        obtain ⟨p, hp, hpu⟩ := D.toSet_exists u (hne i)
        rw [hpu, D.symm u p]
        exact Finset.single_le_sum (f := fun p => Real.exp (-s * D.d p u)) (fun q _ => (Real.exp_nonneg _)) hp
    _ = ∑ p ∈ Rg i, ∑ u, Real.exp (-s * D.d p u) := Finset.sum_comm
    _ ≤ ∑ _p ∈ Rg i, S := Finset.sum_le_sum fun p _ => hS p
    _ = (Rg i).card * S := by rw [Finset.sum_const, nsmul_eq_mul]

omit [DecidableEq I] in
theorem sum_regions_le (D : LabelDist V) (Rg : I → Finset V) (hne : ∀ i, (Rg i).Nonempty)
    (hdisj : ∀ i j, i ≠ j → Disjoint (Rg i) (Rg j)) {s S : ℝ}
    (hS : ∀ x, ∑ y, Real.exp (-s * D.d x y) ≤ S) (u : V) :
    ∑ i, Real.exp (-s * D.toSet u (Rg i)) ≤ S := by
  calc ∑ i, Real.exp (-s * D.toSet u (Rg i)) ≤ ∑ i, ∑ p ∈ Rg i, Real.exp (-s * D.d u p) := by
        refine Finset.sum_le_sum fun i _ => ?_
        obtain ⟨p, hp, hpu⟩ := D.toSet_exists u (hne i)
        rw [hpu]
        exact Finset.single_le_sum (f := fun p => Real.exp (-s * D.d u p)) (fun q _ => (Real.exp_nonneg _)) hp
    _ = ∑ p ∈ Finset.univ.biUnion Rg, Real.exp (-s * D.d u p) := by
        rw [Finset.sum_biUnion]
        intro i _ j _ hij
        exact hdisj i j hij
    _ ≤ ∑ p, Real.exp (-s * D.d u p) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => Real.exp_nonneg _
    _ ≤ S := hS u

omit [Fintype V] [Fintype I] [DecidableEq V] [DecidableEq I] in
theorem exp_stepLen_le (D : LabelDist V) (Rg : I → Finset V) (hne : ∀ i, (Rg i).Nonempty) {s : ℝ} (hs : 0 ≤ s)
    (i : I) (x u v : V) : Real.exp (-s * stepLen D Rg i x u v) ≤
      Real.exp (-s * D.d x u) * (Real.exp (-s * D.toSet u (Rg i)) * Real.exp (-s * D.d u v)) := by
  rw [← Real.exp_add, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have := mul_nonneg hs (D.toSet_nonneg v (hne i))
  simp only [stepLen]
  nlinarith

/-- step 6, open paths: the sum over the words of length `n` and over all paths from `x`. -/
theorem sum_words_open (D : LabelDist V) (Rg : I → Finset V) (hne : ∀ i, (Rg i).Nonempty)
    (hdisj : ∀ i j, i ≠ j → Disjoint (Rg i) (Rg j)) {s S : ℝ} (hs : 0 ≤ s) (hS0 : 0 ≤ S)
    (hS : ∀ x, ∑ y, Real.exp (-s * D.d x y) ≤ S) (n : ℕ) :
    ∀ x, ∑ w ∈ wordsOf I n, ∑ z, pathSum D Rg s w x z ≤ (S ^ 3) ^ n := by
  induction n with
  | zero => intro x; simp [wordsOf, pathSum]
  | succ n ih =>
    intro x
    rw [sum_wordsOf_succ]
    have hq : 0 ≤ (S ^ 3) ^ n := by positivity
    calc ∑ i, ∑ w ∈ wordsOf I n, ∑ z, pathSum D Rg s (i :: w) x z
        = ∑ i, ∑ u, ∑ v, Real.exp (-s * stepLen D Rg i x u v) * ∑ w ∈ wordsOf I n, ∑ z, pathSum D Rg s w v z := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [pathSum, Finset.mul_sum]
          rw [Finset.sum_congr rfl fun w _ => Finset.sum_comm, Finset.sum_comm]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.sum_congr rfl fun w _ => Finset.sum_comm, Finset.sum_comm]
      _ ≤ ∑ i, ∑ u, ∑ v, Real.exp (-s * D.d x u) * (Real.exp (-s * D.toSet u (Rg i)) * Real.exp (-s * D.d u v)) * (S ^ 3) ^ n := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
          exact mul_le_mul (exp_stepLen_le D Rg hne hs i x u v) (ih v)
            (Finset.sum_nonneg fun w _ => Finset.sum_nonneg fun z _ => pathSum_nonneg D Rg s w v z) (by positivity)
      _ = (∑ u, Real.exp (-s * D.d x u) * ((∑ i, Real.exp (-s * D.toSet u (Rg i))) * ∑ v, Real.exp (-s * D.d u v))) * (S ^ 3) ^ n := by
          rw [Finset.sum_comm, Finset.sum_mul]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.sum_mul_sum, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
      _ ≤ (∑ u, Real.exp (-s * D.d x u) * (S * S)) * (S ^ 3) ^ n := by
          refine mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)) hq
          exact mul_le_mul (sum_regions_le D Rg hne hdisj hS u) (hS u) (Finset.sum_nonneg fun _ _ => Real.exp_nonneg _) hS0
      _ ≤ (S * (S * S)) * (S ^ 3) ^ n := by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hS x) (by positivity)) hq
      _ = (S ^ 3) ^ (n + 1) := by ring

/-- step 6, closed paths with the first region fixed. -/
theorem sum_words_closed (D : LabelDist V) (Rg : I → Finset V) (hne : ∀ i, (Rg i).Nonempty)
    (hdisj : ∀ i j, i ≠ j → Disjoint (Rg i) (Rg j)) {s S : ℝ} (hs : 0 ≤ s) (hS0 : 0 ≤ S)
    (hS : ∀ x, ∑ y, Real.exp (-s * D.d x y) ≤ S) (n : ℕ) (i : I) :
    ∑ w ∈ wordsOf I n, ∑ x, pathSum D Rg s (i :: w) x x ≤ (Rg i).card * S * (S * (S ^ 3) ^ n) := by
  have hq : 0 ≤ (S ^ 3) ^ n := by positivity
  calc ∑ w ∈ wordsOf I n, ∑ x, pathSum D Rg s (i :: w) x x
      ≤ ∑ w ∈ wordsOf I n, ∑ x, ∑ u, ∑ v, Real.exp (-s * D.toSet u (Rg i)) * Real.exp (-s * D.d u v) * pathSum D Rg s w v x := by
        refine Finset.sum_le_sum fun w _ => Finset.sum_le_sum fun x _ => ?_
        simp only [pathSum]
        refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
        refine mul_le_mul_of_nonneg_right ?_ (pathSum_nonneg D Rg s w v x)
        refine (exp_stepLen_le D Rg hne hs i x u v).trans ?_
        refine mul_le_of_le_one_left (by positivity) ?_
        apply Real.exp_le_one_iff.mpr
        have := mul_nonneg hs (D.nonneg x u)
        linarith
    _ = ∑ u, ∑ v, Real.exp (-s * D.toSet u (Rg i)) * Real.exp (-s * D.d u v) * ∑ w ∈ wordsOf I n, ∑ x, pathSum D Rg s w v x := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_congr rfl fun w _ => Finset.sum_comm, Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_congr rfl fun w _ => Finset.sum_comm, Finset.sum_comm]
    _ ≤ ∑ u, ∑ v, Real.exp (-s * D.toSet u (Rg i)) * Real.exp (-s * D.d u v) * (S ^ 3) ^ n :=
        Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ =>
          mul_le_mul_of_nonneg_left (sum_words_open D Rg hne hdisj hs hS0 hS n v) (by positivity)
    _ = ∑ u, Real.exp (-s * D.toSet u (Rg i)) * ((∑ v, Real.exp (-s * D.d u v)) * (S ^ 3) ^ n) := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun v _ => by ring
    _ ≤ ∑ u, Real.exp (-s * D.toSet u (Rg i)) * (S * (S ^ 3) ^ n) :=
        Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hS u) hq) (Real.exp_nonneg _)
    _ ≤ (Rg i).card * S * (S * (S ^ 3) ^ n) := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (sum_exp_toSet_le D Rg hne hS i) (by positivity)

/-! ## Part B. Derivatives in one coordinate -/

/-- the derivative of a matrix function, entry by entry. -/
def EntryDeriv (A : ℝ → Matrix V V ℝ) (A' : Matrix V V ℝ) (t : ℝ) : Prop :=
  ∀ x y, HasDerivAt (fun s => A s x y) (A' x y) t

omit [Fintype V] [DecidableEq V] in
theorem EntryDeriv.const (A : Matrix V V ℝ) (t : ℝ) : EntryDeriv (fun _ => A) 0 t :=
  fun x y => hasDerivAt_const t (A x y)

omit [DecidableEq V] in
theorem EntryDeriv.mul {A B : ℝ → Matrix V V ℝ} {A' B' : Matrix V V ℝ} {t : ℝ} (hA : EntryDeriv A A' t)
    (hB : EntryDeriv B B' t) : EntryDeriv (fun s => A s * B s) (A' * B t + A t * B') t := by
  intro x y
  simp only [Matrix.mul_apply, Matrix.add_apply]
  rw [← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun j _ => (hA x j).mul (hB j y)

omit [DecidableEq V] in
theorem EntryDeriv.trace {A : ℝ → Matrix V V ℝ} {A' : Matrix V V ℝ} {t : ℝ} (hA : EntryDeriv A A' t) :
    HasDerivAt (fun s => (A s).trace) A'.trace t := by
  simp only [Matrix.trace, Matrix.diag]
  exact HasDerivAt.fun_sum fun j _ => hA j j

theorem entryDeriv_inv (N F : Matrix V V ℝ) (t : ℝ) (hdet : (N + t • F).det ≠ 0) :
    EntryDeriv (fun s => (N + s • F)⁻¹) (-((N + t • F)⁻¹ * F * (N + t • F)⁻¹)) t := by
  have hc : Continuous fun s : ℝ => N + s • F := by fun_prop
  have hinv : ContinuousAt (fun s : ℝ => (N + s • F)⁻¹) t := by
    have h := continuousAt_matrix_inv (N + t • F) (by
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ hdet)
    exact ContinuousAt.comp (f := fun s : ℝ => N + s • F) h hc.continuousAt
  have hev : ∀ᶠ s in nhds t, (N + s • F).det ≠ 0 := hc.matrix_det.continuousAt.eventually_ne hdet
  intro x y
  rw [hasDerivAt_iff_tendsto_slope]
  have hlim : Filter.Tendsto (fun s : ℝ => (-((N + s • F)⁻¹ * F * (N + t • F)⁻¹)) x y) (nhdsWithin t {t}ᶜ)
      (nhds ((-((N + t • F)⁻¹ * F * (N + t • F)⁻¹)) x y)) := by
    have h1 : ContinuousAt (fun s : ℝ => -((N + s • F)⁻¹ * F * (N + t • F)⁻¹)) t := by
      have h2 : Continuous fun B : Matrix V V ℝ => -(B * F * (N + t • F)⁻¹) := by fun_prop
      exact ContinuousAt.comp (f := fun s : ℝ => (N + s • F)⁻¹) h2.continuousAt hinv
    have h3 : ContinuousAt (fun s : ℝ => (-((N + s • F)⁻¹ * F * (N + t • F)⁻¹)) x y) t :=
      ContinuousAt.comp (f := fun s : ℝ => -((N + s • F)⁻¹ * F * (N + t • F)⁻¹)) (g := fun B : Matrix V V ℝ => B x y)
        ((continuous_apply y).comp (continuous_apply x)).continuousAt h1
    exact h3.tendsto.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with s hs hst
  have hst' : s - t ≠ 0 := sub_ne_zero.mpr hst
  have hs1 : (N + s • F)⁻¹ * (N + s • F) = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hs)
  have ht1 : (N + t • F) * (N + t • F)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet)
  have key : (N + s • F)⁻¹ - (N + t • F)⁻¹ = (s - t) • -((N + s • F)⁻¹ * F * (N + t • F)⁻¹) := by
    have h4 : (N + s • F)⁻¹ * ((N + t • F) - (N + s • F)) * (N + t • F)⁻¹ = (N + s • F)⁻¹ - (N + t • F)⁻¹ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, ht1, hs1, Matrix.mul_one, Matrix.one_mul]
    rw [← h4, show (N + t • F) - (N + s • F) = (t - s) • F by rw [sub_smul]; abel, Matrix.mul_smul, Matrix.smul_mul,
      smul_neg, ← neg_smul, neg_sub]
  have key' := congrFun (congrFun key x) y
  rw [slope_def_field, eq_div_iff hst']
  rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at key'
  rw [key', mul_comm]

theorem hasDerivAt_log_det (N F : Matrix V V ℝ) (t : ℝ) (hdet : (N + t • F).det ≠ 0) :
    HasDerivAt (fun s => Real.log (N + s • F).det) ((N + t • F)⁻¹ * F).trace t := by
  have ht1 : (N + t • F) * (N + t • F)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet)
  set A := N + t • F with hA
  have h1 : ∀ s : ℝ, (N + s • F).det = A.det * (1 + (s - t) • (A⁻¹ * F)).det := by
    intro s
    rw [← Matrix.det_mul]
    congr 1
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, ← Matrix.mul_assoc, ht1, Matrix.one_mul, hA, sub_smul]
    abel
  obtain ⟨p, hp⟩ : ∃ p : Polynomial ℝ, ∀ r : ℝ, (1 + r • (A⁻¹ * F)).det = 1 + (A⁻¹ * F).trace * r + p.eval r * r ^ 2 :=
    ⟨_, fun r => Matrix.det_one_add_smul r (A⁻¹ * F)⟩
  have h2 : HasDerivAt (fun s : ℝ => (N + s • F).det) (A.det * (A⁻¹ * F).trace) t := by
    have h3 : (fun s : ℝ => (N + s • F).det) =
        fun s => A.det * (1 + (A⁻¹ * F).trace * (s - t) + p.eval (s - t) * (s - t) ^ 2) := by
      funext s
      rw [h1, hp]
    rw [h3]
    have hid : HasDerivAt (fun s : ℝ => s - t) 1 t := (hasDerivAt_id t).sub_const t
    have hpd : HasDerivAt (fun s : ℝ => p.eval (s - t)) ((Polynomial.derivative p).eval (t - t) * 1) t :=
      HasDerivAt.comp (h₂ := fun r => p.eval r) t (p.hasDerivAt (t - t)) hid
    have h4 := (((hid.const_mul (A⁻¹ * F).trace).const_add 1).add (hpd.mul (hid.pow 2))).const_mul A.det
    refine h4.congr_deriv ?_
    simp
  have h5 := h2.log (by rwa [← hA])
  refine h5.congr_deriv ?_
  rw [← hA]
  field_simp

/-- `C E_(i1) C E_(i2) ... C E_(im)`. -/
def wordProd (C : Matrix V V ℝ) (E : I → Matrix V V ℝ) : List I → Matrix V V ℝ
  | [] => 1
  | i :: w => C * E i * wordProd C E w

omit [Fintype I] [DecidableEq I] in
theorem entryDeriv_wordProd (N : Matrix V V ℝ) (E : I → Matrix V V ℝ) (j : I) (t : ℝ) (hdet : (N + t • E j).det ≠ 0)
    (w : List I) : EntryDeriv (fun s => wordProd (N + s • E j)⁻¹ E w)
      (wordProd (N + t • E j)⁻¹ E w * ((N + t • E j)⁻¹ * E j) -
        ((List.permutations'Aux j w).map (wordProd (N + t • E j)⁻¹ E)).sum) t := by
  induction w with
  | nil =>
    have h := EntryDeriv.const (1 : Matrix V V ℝ) t
    simpa [wordProd] using h
  | cons i w ih =>
    have h := ((entryDeriv_inv N (E j) t hdet).mul (EntryDeriv.const (E i) t)).mul ih
    simp only [wordProd]
    convert h using 1
    simp only [List.permutations'Aux, List.map_cons, List.map_map, List.sum_cons, wordProd, Function.comp_def,
      Matrix.mul_zero, add_zero, List.sum_map_mul_left, Matrix.mul_sub, Matrix.neg_mul, Matrix.mul_assoc]
    abel

/-- the trace of a word. -/
def wordTr (M0 : Matrix V V ℝ) (E : I → Matrix V V ℝ) (w : List I) (z : I → ℝ) : ℝ :=
  (wordProd (matZ M0 E z)⁻¹ E w).trace

omit [Fintype V] [DecidableEq V] in
theorem matZ_update (M0 : Matrix V V ℝ) (E : I → Matrix V V ℝ) (z : I → ℝ) (j : I) (s : ℝ) :
    matZ M0 E (Function.update z j s) = matZ M0 E (Function.update z j 0) + s • E j := by
  have h : ∀ r : ℝ, ∑ i, Function.update z j r i • E i = r • E j + ∑ i ∈ Finset.univ.erase j, z i • E i := by
    intro r
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), Function.update_self]
    congr 1
    exact Finset.sum_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  simp only [matZ]
  rw [h s, h 0, zero_smul, zero_add, add_comm (s • E j), add_assoc]

theorem hasDerivAt_wordTr (M0 : Matrix V V ℝ) (E : I → Matrix V V ℝ) (i j : I) (w : List I) (z : I → ℝ) (t : ℝ)
    (hdet : (matZ M0 E (Function.update z j t)).det ≠ 0) :
    HasDerivAt (fun s => wordTr M0 E (i :: w) (Function.update z j s))
      (-((List.permutations'Aux j w).map fun u => wordTr M0 E (i :: u) (Function.update z j t)).sum) t := by
  rw [matZ_update] at hdet
  have h := (entryDeriv_wordProd (matZ M0 E (Function.update z j 0)) E j t hdet (i :: w)).trace
  simp only [wordTr]
  rw [show (fun s => (wordProd (matZ M0 E (Function.update z j s))⁻¹ E (i :: w)).trace) =
    fun s => (wordProd (matZ M0 E (Function.update z j 0) + s • E j)⁻¹ E (i :: w)).trace from
    funext fun s => by rw [matZ_update M0 E z j s]]
  refine h.congr_deriv ?_
  rw [matZ_update M0 E z j t]
  simp only [List.permutations'Aux, List.map_cons, List.map_map, List.sum_cons, Matrix.trace_sub, Matrix.trace_add]
  rw [show wordProd (matZ M0 E (Function.update z j 0) + t • E j)⁻¹ E (j :: i :: w) =
    ((matZ M0 E (Function.update z j 0) + t • E j)⁻¹ * E j) * wordProd (matZ M0 E (Function.update z j 0) + t • E j)⁻¹ E (i :: w)
    from rfl, Matrix.trace_mul_comm, sub_add_cancel_left]
  congr 1
  generalize List.permutations'Aux j w = L
  induction L with
  | nil => simp
  | cons u L ih => simp only [List.map_cons, List.sum_cons, Matrix.trace_add, ih, Function.comp_apply]

theorem hasDerivAt_logDet (M0 : Matrix V V ℝ) (E : I → Matrix V V ℝ) (j : I) (z : I → ℝ) (t : ℝ)
    (hdet : (matZ M0 E (Function.update z j t)).det ≠ 0) :
    HasDerivAt (fun s => Real.log (matZ M0 E (Function.update z j s)).det) (wordTr M0 E [j] (Function.update z j t)) t := by
  rw [matZ_update] at hdet
  have h := hasDerivAt_log_det (matZ M0 E (Function.update z j 0)) (E j) t hdet
  rw [show (fun s => Real.log (matZ M0 E (Function.update z j s)).det) =
    fun s => Real.log (matZ M0 E (Function.update z j 0) + s • E j).det from funext fun s => by rw [matZ_update M0 E z j s]]
  refine h.congr_deriv ?_
  simp only [wordTr, wordProd, Matrix.mul_one]
  rw [matZ_update M0 E z j t]

/-! ## Part C. The mixed difference is a sum of traces at one point -/

/-- the points of the cube. -/
def InCube (z : I → ℝ) : Prop := ∀ i, z i ∈ Set.Icc (0 : ℝ) 1

omit [Fintype I] in
theorem InCube.update {z : I → ℝ} (hz : InCube z) (j : I) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    InCube (Function.update z j t) := by
  intro i
  by_cases h : i = j
  · subst h; rwa [Function.update_self]
  · rw [Function.update_of_ne h]; exact hz i

/-- the mixed difference in the coordinates of a list. -/
def mdiff : List I → ((I → ℝ) → ℝ) → (I → ℝ) → ℝ
  | [], f, z => f z
  | j :: l, f, z => mdiff l f (Function.update z j 1) - mdiff l f (Function.update z j 0)

omit [Fintype I] in
theorem mdiff_neg (l : List I) (f : (I → ℝ) → ℝ) : ∀ z, mdiff l (fun x => -f x) z = -mdiff l f z := by
  induction l with
  | nil => intro z; rfl
  | cons j l ih => intro z; simp only [mdiff, ih]; ring

omit [Fintype I] in
/-- the derivative in `z_j` commutes with the differences in other coordinates. -/
theorem hasDerivAt_mdiff (j : I) (f f' : (I → ℝ) → ℝ)
    (hf : ∀ z, InCube z → ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun s => f (Function.update z j s)) (f' (Function.update z j t)) t)
    (l : List I) : j ∉ l → ∀ z, InCube z → ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun s => mdiff l f (Function.update z j s)) (mdiff l f' (Function.update z j t)) t := by
  induction l with
  | nil => intro _ z hz t ht; exact hf z hz t ht
  | cons a l ih =>
    intro hj z hz t ht
    have haj : j ≠ a := fun h => hj (by simp [h])
    have hjl : j ∉ l := fun h => hj (by simp [h])
    have h1 := ih hjl (Function.update z a 1) (hz.update a (by constructor <;> norm_num)) t ht
    have h0 := ih hjl (Function.update z a 0) (hz.update a (by constructor <;> norm_num)) t ht
    simp only [mdiff]
    simp only [Function.update_comm haj]
    exact h1.sub h0

omit [Fintype I] in
/-- one step of the induction: the difference in `z_j` is the derivative at a point of the interval. -/
theorem mdiff_cons_eq (j : I) (f f' : (I → ℝ) → ℝ)
    (hf : ∀ z, InCube z → ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun s => f (Function.update z j s)) (f' (Function.update z j t)) t)
    (l : List I) (hj : j ∉ l) (z : I → ℝ) (hz : InCube z) :
    ∃ ξ, InCube ξ ∧ mdiff (j :: l) f z = mdiff l f' ξ := by
  have hd := hasDerivAt_mdiff j f f' hf l hj z hz
  obtain ⟨t, ht, h⟩ := exists_hasDerivAt_eq_slope (fun s => mdiff l f (Function.update z j s))
    (fun s => mdiff l f' (Function.update z j s)) (zero_lt_one' ℝ)
    (fun s hs => (hd s hs).continuousAt.continuousWithinAt) (fun s hs => hd s (Set.Ioo_subset_Icc_self hs))
  refine ⟨Function.update z j t, hz.update j (Set.Ioo_subset_Icc_self ht), ?_⟩
  simp only [sub_zero, div_one] at h
  rw [h]
  rfl

theorem hasDerivAt_sum_words (M0 : Matrix V V ℝ) (E : I → Matrix V V ℝ) (i j : I) (z : I → ℝ) (t : ℝ)
    (hdet : (matZ M0 E (Function.update z j t)).det ≠ 0) (ws : List (List I)) :
    HasDerivAt (fun s => (ws.map fun w => wordTr M0 E (i :: w) (Function.update z j s)).sum)
      (-((ws.flatMap (List.permutations'Aux j)).map fun w => wordTr M0 E (i :: w) (Function.update z j t)).sum) t := by
  induction ws with
  | nil => simpa using hasDerivAt_const t (0 : ℝ)
  | cons w ws ih =>
    simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append, List.sum_append, neg_add]
    exact (hasDerivAt_wordTr M0 E i j w z t hdet).add ih

/-- steps 1 and 2 of the proof, after the first difference. -/
theorem mdiff_words (M0 : Matrix V V ℝ) (E : I → Matrix V V ℝ) (hdet : ∀ z, InCube z → (matZ M0 E z).det ≠ 0) (i : I)
    (l : List I) : l.Nodup → ∀ (l₀ : List I) (z : I → ℝ), InCube z → ∃ ξ, InCube ξ ∧
      mdiff l (fun x => ((List.permutations' l₀).map fun w => wordTr M0 E (i :: w) x).sum) z =
        (-1) ^ l.length * ((List.permutations' (l.reverse ++ l₀)).map fun w => wordTr M0 E (i :: w) ξ).sum := by
  induction l with
  | nil => intro _ l₀ z hz; exact ⟨z, hz, by simp [mdiff]⟩
  | cons j l ih =>
    intro hn l₀ z hz
    obtain ⟨hj, hl⟩ := List.nodup_cons.mp hn
    obtain ⟨ξ, hξ, h⟩ := mdiff_cons_eq j (fun x => ((List.permutations' l₀).map fun w => wordTr M0 E (i :: w) x).sum)
      (fun x => -((List.permutations' (j :: l₀)).map fun w => wordTr M0 E (i :: w) x).sum)
      (fun z hz t ht => hasDerivAt_sum_words M0 E i j z t (hdet _ (hz.update j ht)) (List.permutations' l₀)) l hj z hz
    obtain ⟨ξ', hξ', h'⟩ := ih hl (j :: l₀) ξ hξ
    refine ⟨ξ', hξ', ?_⟩
    rw [h, mdiff_neg, h']
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons, pow_succ]
    ring

/-- the mixed difference of `log det` in the coordinates `i` and `l`. -/
theorem mdiff_logDet (M0 : Matrix V V ℝ) (E : I → Matrix V V ℝ) (hdet : ∀ z, InCube z → (matZ M0 E z).det ≠ 0) (i : I)
    (l : List I) (hn : (i :: l).Nodup) (z : I → ℝ) (hz : InCube z) : ∃ ξ, InCube ξ ∧
      mdiff (i :: l) (fun x => Real.log (matZ M0 E x).det) z =
        (-1) ^ l.length * ((List.permutations' l.reverse).map fun w => wordTr M0 E (i :: w) ξ).sum := by
  obtain ⟨hi, hl⟩ := List.nodup_cons.mp hn
  obtain ⟨ξ, hξ, h⟩ := mdiff_cons_eq i (fun x => Real.log (matZ M0 E x).det) (fun x => wordTr M0 E [i] x)
    (fun z hz t ht => hasDerivAt_logDet M0 E i z t (hdet _ (hz.update i ht))) l hi z hz
  obtain ⟨ξ', hξ', h'⟩ := mdiff_words M0 E hdet i l hl [] ξ hξ
  refine ⟨ξ', hξ', ?_⟩
  rw [List.append_nil] at h'
  rw [h, ← h']
  simp

omit [Fintype I] in
/-- the mixed difference as a sum over subsets. -/
theorem mdiff_eq_sum (f : (I → ℝ) → ℝ) (l : List I) : l.Nodup → ∀ z : I → ℝ, mdiff l f z =
    ∑ K ∈ l.toFinset.powerset, (-1) ^ (l.toFinset \ K).card *
      f (fun i => if i ∈ K then 1 else if i ∈ l.toFinset then 0 else z i) := by
  induction l with
  | nil => intro _ z; simp [mdiff]
  | cons j l ih =>
    intro hn z
    obtain ⟨hj, hl⟩ := List.nodup_cons.mp hn
    have hj' : j ∉ l.toFinset := by simpa using hj
    rw [List.toFinset_cons, Finset.sum_powerset_insert hj']
    simp only [mdiff]
    rw [ih hl, ih hl, sub_eq_add_neg, add_comm, ← Finset.sum_neg_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun K hK => ?_
      have hjK : j ∉ K := fun h => hj' (Finset.mem_powerset.mp hK h)
      rw [Finset.insert_sdiff_of_notMem _ hjK, Finset.card_insert_of_notMem (by simp [hj'])]
      rw [pow_succ, mul_neg_one, neg_mul]
      congr 3
      funext i
      by_cases h : i = j
      · subst h; simp [hjK, hj]
      · simp [h]
    · refine Finset.sum_congr rfl fun K hK => ?_
      have hjK : j ∉ K := fun h => hj' (Finset.mem_powerset.mp hK h)
      rw [Finset.insert_sdiff_insert, Finset.sdiff_insert_of_notMem hj']
      congr 2
      funext i
      by_cases h : i = j
      · subst h; simp [hjK, hj]
      · simp [h]

/-- `Δ_J` is, up to the sign, the sum over the orders of the other letters, at one point of the cube. -/
theorem abs_DeltaJ_le (M0 : Matrix V V ℝ) (E : I → Matrix V V ℝ) (hdet : ∀ z, InCube z → (matZ M0 E z).det ≠ 0) (i : I)
    (J : Finset I) (hi : i ∈ J) : ∃ ξ, InCube ξ ∧
      |DeltaJ M0 E J| ≤ ∑ w ∈ (List.permutations' (J.erase i).toList.reverse).toFinset, |wordTr M0 E (i :: w) ξ| := by
  have hn : (i :: (J.erase i).toList).Nodup := by
    rw [List.nodup_cons]
    exact ⟨by simp, Finset.nodup_toList _⟩
  have hJ : (i :: (J.erase i).toList).toFinset = J := by
    rw [List.toFinset_cons, Finset.toList_toFinset, Finset.insert_erase hi]
  obtain ⟨ξ, hξ, h⟩ := mdiff_logDet M0 E hdet i _ hn (fun _ => 0) (fun _ => by constructor <;> norm_num)
  refine ⟨ξ, hξ, ?_⟩
  have h1 : DeltaJ M0 E J = mdiff (i :: (J.erase i).toList) (fun x => Real.log (matZ M0 E x).det) (fun _ => 0) := by
    rw [mdiff_eq_sum _ _ hn, hJ]
    simp only [DeltaJ, ite_self]
  have hnd : (List.permutations' (J.erase i).toList.reverse).Nodup :=
    (List.permutations_perm_permutations' _).nodup_iff.mp
      (List.nodup_permutations _ (List.nodup_reverse.mpr (Finset.nodup_toList _)))
  rw [h1, h, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, ← List.sum_toFinset _ hnd]
  exact Finset.abs_sum_le_sum_abs _ _

/-! ## Part D. The lemma -/

omit [DecidableEq I] [Fintype I] in
/-- the entries of a word are bounded by the sum over the paths. -/
theorem abs_wordProd_le (D : LabelDist V) (Rg : I → Finset V) {a b κ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (A : Matrix V V ℝ) (E : I → Matrix V V ℝ) (hA : ∀ x y, |A x y| ≤ a * Real.exp (-κ * D.d x y))
    (hE : ∀ i x y, |E i x y| ≤ b * Real.exp (-κ * (D.d x y + D.toSet x (Rg i) + D.toSet y (Rg i)))) (w : List I) :
    ∀ x z, |wordProd A E w x z| ≤ (a * b) ^ w.length * pathSum D Rg κ w x z := by
  induction w with
  | nil =>
    intro x z
    simp only [wordProd, pathSum, Matrix.one_apply, List.length_nil, pow_zero, one_mul]
    split_ifs <;> simp
  | cons i w ih =>
    intro x z
    simp only [wordProd, pathSum, Matrix.mul_apply]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ => ?_)
    rw [Finset.sum_mul, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ => ?_)
    rw [abs_mul, abs_mul]
    refine (mul_le_mul (mul_le_mul (hA x u) (hE i u v) (abs_nonneg _) (by positivity)) (ih v z) (abs_nonneg _)
      (by positivity)).trans (le_of_eq ?_)
    have hexp : Real.exp (-κ * stepLen D Rg i x u v) =
        Real.exp (-κ * D.d x u) * Real.exp (-κ * (D.d u v + D.toSet u (Rg i) + D.toSet v (Rg i))) := by
      rw [stepLen, mul_add, Real.exp_add]
    rw [hexp, List.length_cons, pow_succ]
    ring

theorem det_ne_zero_of_lower {c : ℝ} (hc : 0 < c) (M : Matrix V V ℝ) (h : ∀ v, c * (v ⬝ᵥ v) ≤ v ⬝ᵥ (M *ᵥ v)) :
    M.det ≠ 0 := by
  intro h0
  obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  have h1 := h v
  rw [hMv, dotProduct_zero] at h1
  have h2 : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
  have h3 : v ⬝ᵥ v = 0 := le_antisymm (by nlinarith) h2
  exact hv (dotProduct_self_eq_zero.mp h3)

/-- steps 3 to 5 for one region set `J`. -/
theorem abs_DeltaJ_weighted (D : LabelDist V) (Rg : I → Finset V) (hne : ∀ i, (Rg i).Nonempty) {κ d₀ a b : ℝ}
    (hκ : 0 < κ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hsep : ∀ i j, i ≠ j → ∀ x ∈ Rg i, ∀ y ∈ Rg j, d₀ ≤ D.d x y) (M0 : Matrix V V ℝ) (E : I → Matrix V V ℝ)
    (hdet : ∀ z, InCube z → (matZ M0 E z).det ≠ 0)
    (hA : ∀ z, InCube z → ∀ x y, |(matZ M0 E z)⁻¹ x y| ≤ a * Real.exp (-κ * D.d x y))
    (hE : ∀ i x y, |E i x y| ≤ b * Real.exp (-κ * (D.d x y + D.toSet x (Rg i) + D.toSet y (Rg i))))
    (i : I) (n : ℕ) (J : Finset I) (hi : i ∈ J) (hJ : J.card = n + 1) :
    Real.exp (κ / 2 * D.tour Rg J) * |DeltaJ M0 E J| ≤
      (a * b) ^ (n + 1) * Real.exp (-(κ / 4) * (n * d₀)) *
        ∑ w ∈ wordsOf I n with insert i w.toFinset = J, ∑ x, pathSum D Rg (κ / 4) (i :: w) x x := by
  obtain ⟨ξ, hξ, h⟩ := abs_DeltaJ_le M0 E hdet i J hi
  have hq : 0 ≤ (a * b) ^ (n + 1) := by positivity
  have hw : ∀ w ∈ (List.permutations' (J.erase i).toList.reverse).toFinset,
      (i :: w).Nodup ∧ w.length = n ∧ insert i w.toFinset = J := by
    intro w hw
    have hp : w.Perm (J.erase i).toList :=
      (List.mem_permutations'.mp (List.mem_toFinset.mp hw)).trans (List.reverse_perm _)
    refine ⟨?_, ?_, ?_⟩
    · rw [(List.Perm.cons i hp).nodup_iff, List.nodup_cons]
      exact ⟨by simp, Finset.nodup_toList _⟩
    · rw [hp.length_eq, Finset.length_toList, Finset.card_erase_of_mem hi, hJ]
      rfl
    · rw [List.toFinset_eq_of_perm _ _ hp, Finset.toList_toFinset, Finset.insert_erase hi]
  calc Real.exp (κ / 2 * D.tour Rg J) * |DeltaJ M0 E J|
      ≤ Real.exp (κ / 2 * D.tour Rg J) *
          ∑ w ∈ (List.permutations' (J.erase i).toList.reverse).toFinset, |wordTr M0 E (i :: w) ξ| :=
        mul_le_mul_of_nonneg_left h (Real.exp_nonneg _)
    _ = ∑ w ∈ (List.permutations' (J.erase i).toList.reverse).toFinset,
          Real.exp (κ / 2 * D.tour Rg J) * |wordTr M0 E (i :: w) ξ| := Finset.mul_sum _ _ _
    _ ≤ ∑ w ∈ (List.permutations' (J.erase i).toList.reverse).toFinset,
          (a * b) ^ (n + 1) * Real.exp (-(κ / 4) * (n * d₀)) * ∑ x, pathSum D Rg (κ / 4) (i :: w) x x := by
        refine Finset.sum_le_sum fun w hw' => ?_
        obtain ⟨hn, hlen, hset⟩ := hw w hw'
        have h1 : |wordTr M0 E (i :: w) ξ| ≤ ∑ x, (a * b) ^ (n + 1) * pathSum D Rg κ (i :: w) x x := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
          have h2 := abs_wordProd_le D Rg ha hb _ E (hA ξ hξ) hE (i :: w) x x
          rwa [List.length_cons, hlen] at h2
        refine (mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg _)).trans ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun x _ => ?_
        have h3 := pathSum_gain D Rg hne hκ hsep i w hn x
        rw [List.toFinset_cons, hset, hlen] at h3
        have h4 := mul_le_mul_of_nonneg_left h3 hq
        calc _ = (a * b) ^ (n + 1) * (Real.exp (κ / 2 * D.tour Rg J) * pathSum D Rg κ (i :: w) x x) := by ring
          _ ≤ _ := h4
          _ = _ := by ring
    _ = (a * b) ^ (n + 1) * Real.exp (-(κ / 4) * (n * d₀)) *
          ∑ w ∈ (List.permutations' (J.erase i).toList.reverse).toFinset, ∑ x, pathSum D Rg (κ / 4) (i :: w) x x :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun w _ _ =>
          Finset.sum_nonneg fun x _ => pathSum_nonneg D Rg _ _ x x
        intro w hw'
        obtain ⟨_, hlen, hset⟩ := hw w hw'
        exact Finset.mem_filter.mpr ⟨(mem_wordsOf n w).mpr hlen, hset⟩

/-- **Lemma 8.3.** With `C₁ = (2/c) C max(1, S)³`. -/
theorem lemma63 : Lemma63 := by
  intro c C κ₁ S hc hC hκ hS0
  have ha : 0 ≤ 2 / c := by positivity
  have hm1 : 1 ≤ max 1 S := le_max_left _ _
  have hmS : S ≤ max 1 S := le_max_right _ _
  generalize max 1 S = m at hm1 hmS
  have hm0 : 0 ≤ m := zero_le_one.trans hm1
  refine ⟨2 / c * C * m ^ 3, by positivity, ?_⟩
  intro V I _ _ _ _ D Rg M0 E d₀ hS hne hdisj hd₀ hsep hM hinv hE i k hk
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  have hdet : ∀ z, InCube z → (matZ M0 E z).det ≠ 0 := fun z hz => det_ne_zero_of_lower hc _ (hM z hz).2
  set G : List I → ℝ := fun w => ∑ x, pathSum D Rg (κ₁ / 4) (i :: w) x x with hG
  have hG0 : ∀ w, 0 ≤ G w := fun w => Finset.sum_nonneg fun x _ => pathSum_nonneg D Rg _ _ x x
  have hq : 0 ≤ (2 / c * C) ^ (n + 1) := by positivity
  have hpow : S * (S * (S ^ 3) ^ n) ≤ (m ^ 3) ^ (n + 1) := by
    have h3 : S ^ 3 ≤ m ^ 3 := pow_le_pow_left₀ hS0 hmS 3
    have h4 : (S ^ 3) ^ n ≤ (m ^ 3) ^ n := pow_le_pow_left₀ (by positivity) h3 n
    calc S * (S * (S ^ 3) ^ n) ≤ m * (m * (m ^ 3) ^ n) := by gcongr
      _ ≤ m * (m * (m * (m ^ 3) ^ n)) := by
          gcongr
          exact le_mul_of_one_le_left (by positivity) hm1
      _ = (m ^ 3) ^ (n + 1) := by ring
  calc ∑ J : Finset I with i ∈ J ∧ J.card = n + 1, Real.exp (κ₁ / 2 * D.tour Rg J) * |DeltaJ M0 E J|
      ≤ ∑ J : Finset I with i ∈ J ∧ J.card = n + 1, (2 / c * C) ^ (n + 1) * Real.exp (-(κ₁ / 4) * (n * d₀)) *
          ∑ w ∈ wordsOf I n with insert i w.toFinset = J, G w := by
        refine Finset.sum_le_sum fun J hJ => ?_
        obtain ⟨hi, hJc⟩ := (Finset.mem_filter.mp hJ).2
        exact abs_DeltaJ_weighted D Rg hne hκ ha hC hsep M0 E hdet hinv hE i n J hi hJc
    _ ≤ ∑ J : Finset I, (2 / c * C) ^ (n + 1) * Real.exp (-(κ₁ / 4) * (n * d₀)) *
          ∑ w ∈ wordsOf I n with insert i w.toFinset = J, G w :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun J _ _ =>
          mul_nonneg (by positivity) (Finset.sum_nonneg fun w _ => hG0 w)
    _ = (2 / c * C) ^ (n + 1) * Real.exp (-(κ₁ / 4) * (n * d₀)) * ∑ w ∈ wordsOf I n, G w := by
        rw [← Finset.mul_sum, Finset.sum_fiberwise]
    _ ≤ (2 / c * C) ^ (n + 1) * Real.exp (-(κ₁ / 4) * (n * d₀)) * ((Rg i).card * S * (S * (S ^ 3) ^ n)) :=
        mul_le_mul_of_nonneg_left (sum_words_closed D Rg hne hdisj (by linarith) hS0 hS n i) (by positivity)
    _ = (2 / c * C) ^ (n + 1) * Real.exp (-(κ₁ / 4) * (n * d₀)) * (Rg i).card * (S * (S * (S ^ 3) ^ n)) := by ring
    _ ≤ (2 / c * C) ^ (n + 1) * Real.exp (-(κ₁ / 4) * (n * d₀)) * (Rg i).card * (m ^ 3) ^ (n + 1) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = (Rg i).card * (2 / c * C * m ^ 3) ^ (n + 1) * Real.exp (-(κ₁ / 4) * d₀ * (((n + 1 : ℕ) : ℝ) - 1)) := by
        rw [mul_pow (2 / c * C) (m ^ 3) (n + 1),
          show -(κ₁ / 4) * d₀ * (((n + 1 : ℕ) : ℝ) - 1) = -(κ₁ / 4) * (n * d₀) by push_cast; ring]
        ring

end

end PaperLean

#print axioms PaperLean.lemma63
