import PaperS5

/-!
# Section 10 of the paper: the bounds of Lemma 8.1, Lemma 8.2 and Theorem C make the pieces of 7.2 a gas

Paper, 10.1 to 10.3. The statement `GoodOfBounds` is in the module `PaperS5`.

1. A connected graph through a set `A` gives a walk that visits `A`, of length at most twice the length of the graph (`tour_set`); hence the sum
   over all sets through a cube, with decay in `treeLen` and a small factor for each cube, is small (`sum_sets_small`).
2. The sums over residues and ties at a cube (`res_sum`, `tie_sum`).
3. Lemma 10.1 as a comparison of two densities on the labels of the components and the defects: `exp(ζ|y|²)` times the density of covariance `lam·S`
   is at most `(1+2η)^(n/2)` times the density of covariance `(1+2η)·S`, `ζ = μη/6` (`pdens_compare`, `gauss_main`).
4. Sets of pieces: products kind by kind, removed labels, the cubes of `q` of a legal tie lie in different components.
5. The function of a legal set: residues and ties go out with their sup norms, defects are indicators, components stay (`phi_le`).
6. What the function reads, measurability, the rescaling, the price (`phi_reads`, `phi_meas`, `pinMass_rescale`, `price_legal`).
7. The choice of `τ`; it depends on `μ, κ', Cq, κ₀, η, ε` and not on `R, K, E, cm, D` (`exists_tau`, `sums_le`, `main`).

All lemmas are in the namespace `PaperLean.Sec8`; the theorem is `PaperLean.goodOfBounds`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false

open Finset MeasureTheory Matrix
open scoped BigOperators Classical
open NewLeanP5 ShipGas
open RecB.GenPK80.GTiIface (dVar)

namespace PaperLean

namespace Sec8

noncomputable section

/-! ## 1. A connected graph through `A` gives a walk that visits `A`, of length at most twice the length of the graph -/

section tour

variable {V : Type} [DecidableEq V] (d : V → V → ℕ)

/-- the length of the walk `z, y₁, y₂, …`. -/
def plen : V → List V → ℕ
  | _, [] => 0
  | z, y :: l => d z y + plen y l

/-- connected in the graph `G`. -/
abbrev Cn (G : Finset (V × V)) : V → V → Prop := Relation.ReflTransGen (fun s t => (s, t) ∈ G ∨ (t, s) ∈ G)

theorem plen_tri (ht : ∀ x y z, d x z ≤ d x y + d y z) (z a : V) (l : List V) : plen d z l ≤ d z a + plen d a l := by
  cases l with
  | nil => exact Nat.zero_le _
  | cons y l =>
    have := ht z a y
    show d z y + plen d y l ≤ d z a + (d a y + plen d y l)
    omega

theorem plen_sublist (ht : ∀ x y z, d x z ≤ d x y + d y z) {l' l : List V} (h : l'.Sublist l) :
    ∀ z, plen d z l' ≤ plen d z l := by
  induction h with
  | slnil => exact fun _ => le_rfl
  | cons a _ ih => exact fun z => (plen_tri d ht z a _).trans (Nat.add_le_add_left (ih a) _)
  | cons_cons a _ ih => exact fun z => Nat.add_le_add_left (ih a) _

theorem plen_append (l l' : List V) (w : V) : ∀ z, plen d z (l ++ w :: l') = plen d z (l ++ [w]) + plen d w l' := by
  induction l with
  | nil => intro z; show d z w + plen d w l' = d z w + 0 + plen d w l'; omega
  | cons y l ih =>
    intro z
    have h := ih y
    show d z y + plen d y (l ++ w :: l') = d z y + plen d y (l ++ [w]) + _
    omega

/-- a closed walk from `b` can be put into a walk that visits `a`. -/
theorem plen_insert (a b w : V) (l2 : List V) : ∀ (l : List V) (v : V), a = v ∨ a ∈ l →
    ∃ l' : List V, (∀ x ∈ l, x ∈ l') ∧ (∀ x ∈ b :: l2, x ∈ l') ∧
      plen d v (l' ++ [w]) = plen d v (l ++ [w]) + (d a b + plen d b (l2 ++ [b]) + d b a) := by
  have key : ∀ (l : List V), ∃ l' : List V, (∀ x ∈ l, x ∈ l') ∧ (∀ x ∈ b :: l2, x ∈ l') ∧
      plen d a (l' ++ [w]) = plen d a (l ++ [w]) + (d a b + plen d b (l2 ++ [b]) + d b a) := by
    intro l
    refine ⟨b :: (l2 ++ b :: a :: l), fun x hx => ?_, fun x hx => ?_, ?_⟩
    · simp [hx]
    · rcases List.mem_cons.mp hx with h | h <;> simp [h]
    · show d a b + plen d b ((l2 ++ b :: a :: l) ++ [w]) = _
      rw [List.append_assoc, List.cons_append, List.cons_append, plen_append]
      show d a b + (_ + (d b a + plen d a (l ++ [w]))) = _
      omega
  intro l
  induction l with
  | nil =>
    intro v hv
    rcases hv with rfl | hv
    · exact key []
    · exact absurd hv (List.not_mem_nil)
  | cons y l ih =>
    intro v hv
    rcases hv with rfl | hv
    · exact key _
    · obtain ⟨l', h1, h2, h3⟩ := ih y (List.mem_cons.mp hv)
      refine ⟨y :: l', fun x hx => ?_, fun x hx => List.mem_cons_of_mem _ (h2 x hx), ?_⟩
      · rcases List.mem_cons.mp hx with h | h
        · simp [h]
        · exact List.mem_cons_of_mem _ (h1 x h)
      · show d v y + plen d y (l' ++ [w]) = d v y + plen d y (l ++ [w]) + _
        omega

theorem Cn_symm (G : Finset (V × V)) {x y : V} (h : Cn G x y) : Cn G y x :=
  rtg_symm (fun _ _ h => h.symm) h

theorem Cn_insert (G : Finset (V × V)) (a b : V) {v w : V} (h : Cn (insert (a, b) G) v w) :
    Cn G v w ∨ (Cn G v a ∧ Cn G b w) ∨ (Cn G v b ∧ Cn G a w) := by
  induction h with
  | refl => exact Or.inl Relation.ReflTransGen.refl
  | @tail x y _ hs ih =>
    have hst : ((x, y) ∈ G ∨ (y, x) ∈ G) ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
      rcases hs with h | h
      · rcases Finset.mem_insert.mp h with h | h
        · exact Or.inr (Or.inl ⟨(Prod.mk.inj h).1, (Prod.mk.inj h).2⟩)
        · exact Or.inl (Or.inl h)
      · rcases Finset.mem_insert.mp h with h | h
        · exact Or.inr (Or.inr ⟨(Prod.mk.inj h).2, (Prod.mk.inj h).1⟩)
        · exact Or.inl (Or.inr h)
    rcases hst with hG | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases ih with h | ⟨h, h'⟩ | ⟨h, h'⟩
      · exact Or.inl (h.tail hG)
      · exact Or.inr (Or.inl ⟨h, h'.tail hG⟩)
      · exact Or.inr (Or.inr ⟨h, h'.tail hG⟩)
    · rcases ih with h | ⟨h, _⟩ | ⟨h, _⟩
      · exact Or.inr (Or.inl ⟨h, Relation.ReflTransGen.refl⟩)
      · exact Or.inr (Or.inl ⟨h, Relation.ReflTransGen.refl⟩)
      · exact Or.inl h
    · rcases ih with h | ⟨h, _⟩ | ⟨h, _⟩
      · exact Or.inr (Or.inr ⟨h, Relation.ReflTransGen.refl⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inr ⟨h, Relation.ReflTransGen.refl⟩)

theorem Cn_mono {G G' : Finset (V × V)} (h : G ⊆ G') {v w : V} (hc : Cn G v w) : Cn G' v w := by
  induction hc with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hs ih => exact ih.tail (hs.imp (fun x => h x) (fun x => h x))

/-- the closed tour of a component of a graph. -/
theorem tour (h0 : ∀ x, d x x = 0) (hs : ∀ x y, d x y = d y x) (G : Finset (V × V)) : ∀ v, ∃ l : List V, (∀ w, Cn G v w → w = v ∨ w ∈ l) ∧
    plen d v (l ++ [v]) ≤ 2 * ∑ e ∈ G with Cn G v e.1, d e.1 e.2 := by
  induction G using Finset.induction_on with
  | empty =>
    intro v
    refine ⟨[], fun w hw => Or.inl ?_, by simp [plen, h0]⟩
    induction hw with
    | refl => rfl
    | tail _ h _ => simp at h
  | @insert e G he ih =>
    obtain ⟨a, b⟩ := e
    intro v
    obtain ⟨l1, h1, h1'⟩ := ih v
    have hsub : ∑ e ∈ G with Cn G v e.1, d e.1 e.2 ≤ ∑ e ∈ insert (a, b) G with Cn (insert (a, b) G) v e.1, d e.1 e.2 := by
      refine Finset.sum_le_sum_of_subset fun e he => ?_
      rw [Finset.mem_filter] at he ⊢
      exact ⟨Finset.mem_insert_of_mem he.1, Cn_mono (Finset.subset_insert _ _) he.2⟩
    -- the case where one end of the new edge is new
    have two : ∀ a' b' : V, (a' = a ∧ b' = b) ∨ (a' = b ∧ b' = a) → Cn G v a' → ¬ Cn G v b' →
        ∃ l : List V, (∀ w, Cn (insert (a, b) G) v w → w = v ∨ w ∈ l) ∧
          plen d v (l ++ [v]) ≤ 2 * ∑ e ∈ insert (a, b) G with Cn (insert (a, b) G) v e.1, d e.1 e.2 := by
      intro a' b' hab hva hvb
      obtain ⟨l2, h2, h2'⟩ := ih b'
      obtain ⟨l, h3, h4, h5⟩ := plen_insert d a' b' v l2 l1 v (h1 a' hva)
      refine ⟨l, fun w hw => ?_, ?_⟩
      · have hw' : Cn G v w ∨ Cn G b' w := by
          rcases Cn_insert G a b hw with h | ⟨h, h'⟩ | ⟨h, h'⟩
          · exact Or.inl h
          · rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inr h'
            · exact absurd h hvb
          · rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact absurd h hvb
            · exact Or.inr h'
        rcases hw' with h | h
        · exact (h1 w h).imp id (h3 w)
        · exact Or.inr (h4 w (List.mem_cons.mpr (h2 w h)))
      · have hb' : Cn (insert (a, b) G) v b' := by
          refine (Cn_mono (Finset.subset_insert (a, b) G) hva).tail ?_
          rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl (Finset.mem_insert_self _ _)
          · exact Or.inr (Finset.mem_insert_self _ _)
        have ha' : Cn (insert (a, b) G) v a' := Cn_mono (Finset.subset_insert (a, b) G) hva
        have hdab : d a b = d a' b' := by
          rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · exact hs _ _
        have hva1 : Cn (insert (a, b) G) v a := by
          rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ha'
          · exact hb'
        have hsum : d a b + (∑ e ∈ G with Cn G v e.1, d e.1 e.2 + ∑ e ∈ G with Cn G b' e.1, d e.1 e.2) ≤
            ∑ e ∈ insert (a, b) G with Cn (insert (a, b) G) v e.1, d e.1 e.2 := by
          rw [Finset.filter_insert, ite_eq_left hva1, Finset.sum_insert (fun h => he (Finset.mem_filter.mp h).1)]
          refine Nat.add_le_add_left ?_ _
          rw [← Finset.sum_union]
          · refine Finset.sum_le_sum_of_subset fun e he => ?_
            rcases Finset.mem_union.mp he with h | h
            · rw [Finset.mem_filter] at h ⊢
              exact ⟨h.1, Cn_mono (Finset.subset_insert _ _) h.2⟩
            · rw [Finset.mem_filter] at h ⊢
              exact ⟨h.1, hb'.trans (Cn_mono (Finset.subset_insert _ _) h.2)⟩
          · rw [Finset.disjoint_left]
            intro e h h'
            exact hvb ((Finset.mem_filter.mp h).2.trans (Cn_symm G (Finset.mem_filter.mp h').2))
        rw [h5]
        have := hs a' b'
        omega
    by_cases hva : Cn G v a
    · by_cases hvb : Cn G v b
      · refine ⟨l1, fun w hw => ?_, h1'.trans (by omega)⟩
        rcases Cn_insert G a b hw with h | ⟨_, h⟩ | ⟨_, h⟩
        · exact h1 w h
        · exact h1 w (hvb.trans h)
        · exact h1 w (hva.trans h)
      · exact two a b (Or.inl ⟨rfl, rfl⟩) hva hvb
    · by_cases hvb : Cn G v b
      · exact two b a (Or.inr ⟨rfl, rfl⟩) hvb hva
      · refine ⟨l1, fun w hw => ?_, h1'.trans (by omega)⟩
        rcases Cn_insert G a b hw with h | ⟨h, _⟩ | ⟨h, _⟩
        · exact h1 w h
        · exact absurd h hva
        · exact absurd h hvb

/-- a list of the other points of `A`, each once, whose walk from `z` has length at most twice the length of the graph. -/
theorem tour_set (h0 : ∀ x, d x x = 0) (hs : ∀ x y, d x y = d y x) (ht : ∀ x y z, d x z ≤ d x y + d y z)
    (G : Finset (V × V)) (A : Finset V) (z : V) (hG : ∀ w ∈ A, Cn G z w) :
    ∃ l : List V, l.Nodup ∧ l.toFinset = A.erase z ∧ plen d z l ≤ 2 * ∑ e ∈ G, d e.1 e.2 := by
  obtain ⟨l, h1, h2⟩ := tour d h0 hs G z
  refine ⟨(l.filter fun x => x ∈ A.erase z).dedup, List.nodup_dedup _, ?_, ?_⟩
  · ext x
    simp only [List.toFinset_dedup, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    exact (h1 x (hG x (Finset.mem_of_mem_erase h))).resolve_left (Finset.ne_of_mem_erase h)
  · refine (plen_sublist d ht ((List.dedup_sublist _).trans (List.filter_sublist)) z).trans ?_
    refine (plen_sublist d ht (List.sublist_append_left l [z]) z).trans (h2.trans ?_)
    exact Nat.mul_le_mul_left 2 (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))

/-- points at mutual distance at least `r`: the walk is long. -/
theorem plen_far (r : ℕ) : ∀ (l : List V) (z : V), (z :: l).Nodup → (∀ x ∈ z :: l, ∀ y ∈ z :: l, x ≠ y → r ≤ d x y) →
    l.length * r ≤ plen d z l := by
  intro l
  induction l with
  | nil => intro z _ _; simp [plen]
  | cons y l ih =>
    intro z hn hr
    have h1 := ih y (List.nodup_cons.mp hn).2 fun x hx y hy => hr x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)
    have h2 : r ≤ d z y := hr z (by simp) y (by simp) fun h => (List.nodup_cons.mp hn).1 (by simp [h])
    show (l.length + 1) * r ≤ d z y + plen d y l
    rw [Nat.add_mul]
    omega

/-- the sum over the walks with `n` steps. -/
theorem sum_walks [Fintype V] {κ C : ℝ} (hC : ∀ x, ∑ y, Real.exp (-κ * (d x y : ℝ)) ≤ C) (n : ℕ) :
    ∀ z, ∑ f : Fin n → V, Real.exp (-κ * (plen d z (List.ofFn f) : ℝ)) ≤ C ^ n := by
  induction n with
  | zero => intro z; simp [plen]
  | succ n ih =>
    intro z
    have hC0 : 0 ≤ C := (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans (hC z)
    rw [← (Fin.consEquiv fun _ => V).sum_comp, Fintype.sum_prod_type]
    calc ∑ y, ∑ f : Fin n → V, Real.exp (-κ * (plen d z (List.ofFn (Fin.consEquiv (fun _ => V) (y, f))) : ℝ))
        = ∑ y, Real.exp (-κ * (d z y : ℝ)) * ∑ f : Fin n → V, Real.exp (-κ * (plen d y (List.ofFn f) : ℝ)) := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun f _ => ?_
          rw [← Real.exp_add]
          congr 1
          have : List.ofFn (Fin.consEquiv (fun _ => V) (y, f)) = y :: List.ofFn f := by
            rw [List.ofFn_succ]
            rfl
          rw [this]
          show -κ * ((d z y + plen d y (List.ofFn f) : ℕ) : ℝ) = _
          push_cast
          ring
      _ ≤ ∑ y, Real.exp (-κ * (d z y : ℝ)) * C ^ n :=
          Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (ih y) (Real.exp_pos _).le
      _ = (∑ y, Real.exp (-κ * (d z y : ℝ))) * C ^ n := (Finset.sum_mul _ _ _).symm
      _ ≤ C * C ^ n := mul_le_mul_of_nonneg_right (hC z) (pow_nonneg hC0 _)
      _ = C ^ (n + 1) := by ring

/-- the sum over the sets with `n + 1` points through `z`, for any function `L` of a set that bounds half of a walk. -/
theorem sum_sets [Fintype V] {κ C : ℝ} (hκ : 0 ≤ κ) (hC : ∀ x, ∑ y, Real.exp (-κ * (d x y : ℝ)) ≤ C) (L : Finset V → ℕ) (z : V)
    (hL : ∀ A : Finset V, z ∈ A → ∃ l : List V, l.Nodup ∧ l.toFinset = A.erase z ∧ plen d z l ≤ 2 * L A) (n : ℕ) :
    ∑ A : Finset V with z ∈ A ∧ A.card = n + 1, Real.exp (-(2 * κ) * (L A : ℝ)) ≤ C ^ n := by
  have h1 : ∀ A : Finset V, z ∈ A ∧ A.card = n + 1 → ∃ f : Fin n → V, (List.ofFn f).toFinset = A.erase z ∧
      plen d z (List.ofFn f) ≤ 2 * L A := by
    intro A ⟨hz, hn⟩
    obtain ⟨l, h1, h2, h3⟩ := hL A hz
    have hl : l.length = n := by
      rw [← List.toFinset_card_of_nodup h1, h2, Finset.card_erase_of_mem hz, hn]
      rfl
    subst hl
    exact ⟨l.get, by rw [List.ofFn_get]; exact h2, by rw [List.ofFn_get]; exact h3⟩
  have : Nonempty (Fin n → V) := ⟨fun _ => z⟩
  choose! f hf using h1
  calc ∑ A : Finset V with z ∈ A ∧ A.card = n + 1, Real.exp (-(2 * κ) * (L A : ℝ))
      ≤ ∑ A : Finset V with z ∈ A ∧ A.card = n + 1, Real.exp (-κ * (plen d z (List.ofFn (f A)) : ℝ)) := by
        refine Finset.sum_le_sum fun A hA => Real.exp_le_exp.mpr ?_
        have := (hf A (Finset.mem_filter.mp hA).2).2
        have h' : (plen d z (List.ofFn (f A)) : ℝ) ≤ 2 * (L A : ℝ) := by exact_mod_cast this
        nlinarith
    _ = ∑ g ∈ (univ.filter fun A : Finset V => z ∈ A ∧ A.card = n + 1).image f, Real.exp (-κ * (plen d z (List.ofFn g) : ℝ)) := by
        rw [Finset.sum_image]
        intro A hA B hB hAB
        have hA' := (Finset.mem_filter.mp hA).2
        have hB' := (Finset.mem_filter.mp hB).2
        have e : A.erase z = B.erase z := by rw [← (hf A hA').1, ← (hf B hB').1, hAB]
        rw [← Finset.insert_erase hA'.1, ← Finset.insert_erase hB'.1, e]
    _ ≤ ∑ g : Fin n → V, Real.exp (-κ * (plen d z (List.ofFn g) : ℝ)) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => (Real.exp_pos _).le
    _ ≤ C ^ n := sum_walks d hC n z

/-- the sum over all sets through `z`, with a small factor for each point. -/
theorem sum_sets_small [Fintype V] {κ C t : ℝ} (hκ : 0 ≤ κ) (hC : ∀ x, ∑ y, Real.exp (-κ * (d x y : ℝ)) ≤ C) (L : Finset V → ℕ)
    (z : V) (hL : ∀ A : Finset V, z ∈ A → ∃ l : List V, l.Nodup ∧ l.toFinset = A.erase z ∧ plen d z l ≤ 2 * L A)
    (ht : 0 ≤ t) (htC : t * C ≤ 1 / 2) :
    ∑ A : Finset V with z ∈ A, t ^ A.card * Real.exp (-(2 * κ) * (L A : ℝ)) ≤ 2 * t := by
  have hC0 : 0 ≤ C := (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans (hC z)
  have h1 : ∑ A : Finset V with z ∈ A, t ^ A.card * Real.exp (-(2 * κ) * (L A : ℝ)) =
      ∑ n ∈ Finset.range (Fintype.card V + 1), ∑ A ∈ (univ.filter fun A : Finset V => z ∈ A) with A.card - 1 = n,
        t ^ A.card * Real.exp (-(2 * κ) * (L A : ℝ)) := by
    refine (Finset.sum_fiberwise_of_maps_to (fun A _ => ?_) _).symm
    rw [Finset.mem_range]
    have := Finset.card_le_univ A
    omega
  have h2 : ∀ n, ∑ A ∈ (univ.filter fun A : Finset V => z ∈ A) with A.card - 1 = n, t ^ A.card * Real.exp (-(2 * κ) * (L A : ℝ)) ≤
      t * (1 / 2) ^ n := by
    intro n
    have e : (univ.filter fun A : Finset V => z ∈ A).filter (fun A => A.card - 1 = n) =
        univ.filter fun A : Finset V => z ∈ A ∧ A.card = n + 1 := by
      ext A
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun h => ⟨h.1, ?_⟩, fun h => ⟨h.1, by omega⟩⟩
      have := Finset.card_pos.mpr ⟨z, h.1⟩
      omega
    rw [e]
    calc ∑ A : Finset V with z ∈ A ∧ A.card = n + 1, t ^ A.card * Real.exp (-(2 * κ) * (L A : ℝ))
        = t ^ (n + 1) * ∑ A : Finset V with z ∈ A ∧ A.card = n + 1, Real.exp (-(2 * κ) * (L A : ℝ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun A hA => ?_
          rw [(Finset.mem_filter.mp hA).2.2]
      _ ≤ t ^ (n + 1) * C ^ n := mul_le_mul_of_nonneg_left (sum_sets d hκ hC L z hL n) (pow_nonneg ht _)
      _ = t * (t * C) ^ n := by rw [mul_pow]; ring
      _ ≤ t * (1 / 2) ^ n := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg ht hC0) htC n) ht
  rw [h1]
  refine (Finset.sum_le_sum fun n _ => h2 n).trans ?_
  rw [← Finset.mul_sum]
  have h3 : ∀ N : ℕ, ∑ n ∈ Finset.range N, (1 / 2 : ℝ) ^ n = 2 - 2 * (1 / 2) ^ N := by
    intro N
    induction N with
    | zero => norm_num
    | succ N ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  rw [h3]
  have h4 : (0 : ℝ) ≤ (1 / 2) ^ (Fintype.card V + 1) := by positivity
  nlinarith

end tour

/-! ## 2. `treeLen` and the sums over residues and ties -/

section trees

variable {R : ℕ} [NeZero R]

theorem dT_zero (x : Cube R) : dT x x = 0 := RecB.GenPK80.GTiIface.dT_self x

theorem dT_symm (x y : Cube R) : dT x y = dT y x := NewLeanP5.dT_comm_P6 x y

theorem dT_tri (x y z : Cube R) : dT x z ≤ dT x y + dT y z := by
  refine Finset.sup_le fun i _ => ?_
  exact (RecB.GenPK12.SpLettersV3b.cd_triangle _ (y i) _).trans
    (Nat.add_le_add (RecB.GenPMH2.TreeClause.cd_le_dT _ _ i) (RecB.GenPMH2.TreeClause.cd_le_dT _ _ i))

theorem cubeDist1_le_dT (x y : Cube R) : RecB.GenPK80.GTiIface.cubeDist1 x y ≤ 3 * dT x y := by
  have h : ∀ k ∈ (univ : Finset (Fin 3)), min ((x k - y k).val) ((y k - x k).val) ≤ dT x y :=
    fun k _ => RecB.GenPMH2.TreeClause.cd_le_dT x y k
  exact (Finset.sum_le_card_nsmul _ _ _ h).trans (by simp)

/-- the lattice sum, with one bound for all tori. -/
theorem lattice_sum {κ : ℝ} (hκ : 0 < κ) : ∃ C : ℝ, 0 < C ∧ ∀ (R : ℕ) [NeZero R] (x : Cube R),
    ∑ y, Real.exp (-κ * (dT x y : ℝ)) ≤ C := by
  refine ⟨max 1 (RecB.GenPK80.GTiIface.Params.Smu (κ / 3)), lt_max_of_lt_left one_pos, fun R _ x => le_max_of_le_right ?_⟩
  refine le_trans (Finset.sum_le_sum fun y _ => Real.exp_le_exp.mpr ?_)
    (RecB.GenPK110.GTiT125.sum_exp_cubeDist1_le_smu (by positivity : (0 : ℝ) < κ / 3) x)
  have h : (RecB.GenPK80.GTiIface.cubeDist1 x y : ℝ) ≤ 3 * (dT x y : ℝ) := by exact_mod_cast cubeDist1_le_dT x y
  have := mul_le_mul_of_nonneg_left h hκ.le
  linarith

/-- `treeLen` is attained. -/
theorem treeLen_graph (A : Finset (Cube R)) : ∃ G : Finset (Cube R × Cube R), ∑ e ∈ G, dT e.1 e.2 = treeLen A ∧
    ∀ z ∈ A, ∀ y ∈ A, Relation.ReflTransGen (fun s t => (s, t) ∈ G ∨ (t, s) ∈ G) z y := by
  have h : {n | ∃ G : Finset (Cube R × Cube R), ∑ e ∈ G, dT e.1 e.2 = n ∧
      ∀ z ∈ A, ∀ y ∈ A, Relation.ReflTransGen (fun s t => (s, t) ∈ G ∨ (t, s) ∈ G) z y}.Nonempty :=
    ⟨_, univ, rfl, fun z _ y _ => Relation.ReflTransGen.single (Or.inl (Finset.mem_univ _))⟩
  exact Nat.sInf_mem h

theorem treeLen_walk (A : Finset (Cube R)) (z : Cube R) (hz : z ∈ A) :
    ∃ l : List (Cube R), l.Nodup ∧ l.toFinset = A.erase z ∧ plen dT z l ≤ 2 * treeLen A := by
  obtain ⟨G, h1, h2⟩ := treeLen_graph A
  rw [← h1]
  exact tour_set dT dT_zero dT_symm dT_tri G A z fun w hw => h2 z hz w hw

/-- a graph that connects points at mutual distance at least `r` is long. -/
theorem treeLen_far {r : ℝ} (q B : Finset (Cube R)) (hqB : q ⊆ B) (h2 : 2 ≤ q.card)
    (hr : ∀ x ∈ q, ∀ y ∈ q, x ≠ y → r ≤ (dT x y : ℝ)) (hr0 : 0 ≤ r) : (q.card : ℝ) * r ≤ 4 * (treeLen B : ℝ) := by
  obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < q.card)
  obtain ⟨l, h3, h4, h5⟩ := treeLen_walk B z (hqB hz)
  set l' := l.filter (fun x => x ∈ q) with hl'
  have hs : plen dT z l' ≤ plen dT z l := plen_sublist dT dT_tri List.filter_sublist z
  have hzl : z ∉ l := fun h => by
    have : z ∈ B.erase z := by rw [← h4]; exact List.mem_toFinset.mpr h
    exact Finset.notMem_erase z B this
  have hn : (z :: l').Nodup := List.nodup_cons.mpr ⟨fun h => hzl (List.mem_filter.mp h).1, h3.filter _⟩
  have hmem : ∀ x ∈ z :: l', x ∈ q := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hz
    · simpa using (List.mem_filter.mp hx).2
  have hset : l'.toFinset = q.erase z := by
    ext x
    simp only [hl', List.mem_toFinset, List.mem_filter, decide_eq_true_eq, Finset.mem_erase]
    constructor
    · rintro ⟨h, h'⟩
      exact ⟨fun e => hzl (e ▸ h), h'⟩
    · rintro ⟨h, h'⟩
      refine ⟨?_, h'⟩
      have : x ∈ B.erase z := Finset.mem_erase.mpr ⟨h, hqB h'⟩
      rw [← h4] at this
      exact List.mem_toFinset.mp this
  have hlen : l'.length + 1 = q.card := by
    rw [← List.toFinset_card_of_nodup (List.nodup_cons.mp hn).2, hset]
    exact Finset.card_erase_add_one hz
  have h6 := plen_far dT ⌈r⌉₊ l' z hn fun x hx y hy hxy => Nat.ceil_le.mpr (hr x (hmem x hx) y (hmem y hy) hxy)
  have h7 : l'.length * ⌈r⌉₊ ≤ 2 * treeLen B := h6.trans (hs.trans h5)
  have h8 : (l'.length : ℝ) * (⌈r⌉₊ : ℝ) ≤ 2 * (treeLen B : ℝ) := by exact_mod_cast h7
  have h9 : (l'.length : ℝ) * r ≤ (l'.length : ℝ) * (⌈r⌉₊ : ℝ) := mul_le_mul_of_nonneg_left (Nat.le_ceil r) (Nat.cast_nonneg _)
  have h10 : (q.card : ℝ) = (l'.length : ℝ) + 1 := by exact_mod_cast hlen.symm
  have h11 : (1 : ℝ) ≤ (l'.length : ℝ) := by exact_mod_cast (by omega : 1 ≤ l'.length)
  have h12 : r ≤ (l'.length : ℝ) * r := by nlinarith
  rw [h10]
  linarith

/-- the price of a residue. -/
def aRes (θ κ' : ℝ) (A : Finset (Cube R)) : ℝ := 2 * θ ^ A.card * Real.exp (-κ' * (treeLen A : ℝ))

/-- the condition on a tie: `A` is disjoint from `q` and the cubes of `q` have mutual distance at least `r`. -/
def Far (r : ℝ) (q A : Finset (Cube R)) : Prop := Disjoint q A ∧ ∀ x ∈ q, ∀ y ∈ q, x ≠ y → r ≤ (dT x y : ℝ)

/-- the price of a tie. -/
def aTie (θ κ' Cq r : ℝ) (q A : Finset (Cube R)) : ℝ :=
  if Far r q A then 2 * (Cq ^ q.card * θ ^ A.card * Real.exp (-κ' * (treeLen (q ∪ A) : ℝ))) else 0

theorem aRes_nonneg {θ κ' : ℝ} (hθ : 0 ≤ θ) (A : Finset (Cube R)) : 0 ≤ aRes θ κ' A := by
  unfold aRes; positivity

theorem aTie_nonneg {θ κ' Cq r : ℝ} (hθ : 0 ≤ θ) (hC : 0 ≤ Cq) (q A : Finset (Cube R)) : 0 ≤ aTie θ κ' Cq r q A := by
  unfold aTie; split_ifs <;> positivity

/-- one residue with its decay. -/
theorem res_one {θ κ' κ₀ δ : ℝ} (hθ : 0 ≤ θ) (hκ : κ₀ ≤ κ' / 16) (hκ' : 0 < κ') (h1 : θ * Real.exp κ₀ ≤ δ) (A : Finset (Cube R)) :
    aRes θ κ' A * Real.exp (κ₀ * ((A.card : ℝ) + (treeLen A : ℝ))) ≤ 2 * (δ ^ A.card * Real.exp (-(2 * (κ' / 4)) * (treeLen A : ℝ))) := by
  unfold aRes
  have e1 : Real.exp (κ₀ * ((A.card : ℝ) + (treeLen A : ℝ))) = Real.exp κ₀ ^ A.card * Real.exp (κ₀ * (treeLen A : ℝ)) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
  rw [e1]
  have e2 : 2 * θ ^ A.card * Real.exp (-κ' * (treeLen A : ℝ)) * (Real.exp κ₀ ^ A.card * Real.exp (κ₀ * (treeLen A : ℝ))) =
      2 * ((θ * Real.exp κ₀) ^ A.card * Real.exp (-κ' * (treeLen A : ℝ) + κ₀ * (treeLen A : ℝ))) := by
    rw [Real.exp_add, mul_pow θ (Real.exp κ₀)]; ring
  rw [e2]
  refine mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ (by positivity) h1 _) (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le
    (pow_nonneg (le_trans (by positivity) h1) _)) (by norm_num)
  have hL : (0 : ℝ) ≤ (treeLen A : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- one tie with its decay. -/
theorem tie_one {θ κ' κ₀ δ Cq r : ℝ} (hθ : 0 ≤ θ) (hκ₀ : 0 ≤ κ₀) (hκ : κ₀ ≤ κ' / 16) (hκ' : 0 < κ') (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hC : 1 ≤ Cq)
    (hr : 0 ≤ r) (h1 : θ * Real.exp κ₀ ≤ δ * (δ / (Cq * Real.exp κ₀))) (h2 : Cq * Real.exp κ₀ * Real.exp (-(κ' * r / 16)) ≤ δ)
    (q A : Finset (Cube R)) (hq : q.Nonempty) (hqA : 2 ≤ q.card + A.card) (hF : Far r q A) :
    2 * (Cq ^ q.card * θ ^ A.card * Real.exp (-κ' * (treeLen (q ∪ A) : ℝ))) *
        Real.exp (κ₀ * (((q ∪ A).card : ℝ) + (treeLen (q ∪ A) : ℝ))) ≤
      2 * (δ ^ (q ∪ A).card * Real.exp (-(2 * (κ' / 4)) * (treeLen (q ∪ A) : ℝ))) := by
  set L : ℝ := (treeLen (q ∪ A) : ℝ) with hL
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  have hcard : (q ∪ A).card = q.card + A.card := Finset.card_union_of_disjoint hF.1
  have hE1 : 1 ≤ Real.exp κ₀ := Real.one_le_exp hκ₀
  have hCE : 1 ≤ Cq * Real.exp κ₀ := one_le_mul_of_one_le_of_one_le hC hE1
  have hCE0 : 0 < Cq * Real.exp κ₀ := by linarith
  have e1 : 2 * (Cq ^ q.card * θ ^ A.card * Real.exp (-κ' * L)) * Real.exp (κ₀ * (((q ∪ A).card : ℝ) + L)) =
      2 * ((Cq * Real.exp κ₀) ^ q.card * (θ * Real.exp κ₀) ^ A.card * Real.exp (-κ' * L + κ₀ * L)) := by
    have : Real.exp (κ₀ * (((q ∪ A).card : ℝ) + L)) = Real.exp κ₀ ^ q.card * Real.exp κ₀ ^ A.card * Real.exp (κ₀ * L) := by
      rw [hcard, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
      congr 1; push_cast; ring
    rw [this, Real.exp_add, mul_pow Cq, mul_pow θ (Real.exp κ₀)]
    ring
  rw [e1, hcard, pow_add]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have hx : 0 ≤ θ * Real.exp κ₀ := by positivity
  have hg : δ / (Cq * Real.exp κ₀) ≤ 1 := by rw [div_le_one hCE0]; linarith
  have hg0 : 0 < δ / (Cq * Real.exp κ₀) := div_pos hδ0 hCE0
  have hxδ : θ * Real.exp κ₀ ≤ δ := h1.trans (by nlinarith)
  by_cases h : 2 ≤ q.card
  · have hfar := treeLen_far (r := r) q (q ∪ A) Finset.subset_union_left h hF.2 hr
    have e2 : Real.exp (-κ' * L + κ₀ * L) ≤ Real.exp (-(κ' * r / 16)) ^ q.card * Real.exp (-(2 * (κ' / 4)) * L) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have := mul_le_mul_of_nonneg_left hfar (by positivity : 0 ≤ κ' / 16)
      nlinarith
    calc (Cq * Real.exp κ₀) ^ q.card * (θ * Real.exp κ₀) ^ A.card * Real.exp (-κ' * L + κ₀ * L)
        ≤ (Cq * Real.exp κ₀) ^ q.card * δ ^ A.card * (Real.exp (-(κ' * r / 16)) ^ q.card * Real.exp (-(2 * (κ' / 4)) * L)) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxδ _) (by positivity)) e2 (Real.exp_pos _).le (by positivity)
      _ = (Cq * Real.exp κ₀ * Real.exp (-(κ' * r / 16))) ^ q.card * δ ^ A.card * Real.exp (-(2 * (κ' / 4)) * L) := by
          rw [mul_pow (Cq * Real.exp κ₀)]; ring
      _ ≤ δ ^ q.card * δ ^ A.card * Real.exp (-(2 * (κ' / 4)) * L) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h2 _) (by positivity)) (Real.exp_pos _).le
  · have hq1 : q.card = 1 := by have := hq.card_pos; omega
    have hA1 : 1 ≤ A.card := by omega
    have e2 : Real.exp (-κ' * L + κ₀ * L) ≤ Real.exp (-(2 * (κ' / 4)) * L) := Real.exp_le_exp.mpr (by nlinarith)
    rw [hq1, pow_one, pow_one]
    refine mul_le_mul ?_ e2 (Real.exp_pos _).le (by positivity)
    calc Cq * Real.exp κ₀ * (θ * Real.exp κ₀) ^ A.card
        ≤ Cq * Real.exp κ₀ * (δ * (δ / (Cq * Real.exp κ₀))) ^ A.card :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx h1 _) hCE0.le
      _ = Cq * Real.exp κ₀ * (δ ^ A.card * (δ / (Cq * Real.exp κ₀)) ^ A.card) := by rw [mul_pow δ]
      _ ≤ Cq * Real.exp κ₀ * (δ ^ A.card * (δ / (Cq * Real.exp κ₀)) ^ 1) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hg0.le hg hA1) (by positivity)) hCE0.le
      _ = δ * δ ^ A.card := by field_simp

/-- the sum of the prices of the residues at a cube. -/
theorem res_sum {θ κ' κ₀ δ C : ℝ} (hθ : 0 ≤ θ) (hκ : κ₀ ≤ κ' / 16) (hκ' : 0 < κ') (h1 : θ * Real.exp κ₀ ≤ δ)
    (hC : ∀ x : Cube R, ∑ y, Real.exp (-(κ' / 4) * (dT x y : ℝ)) ≤ C) (hδC : δ * C ≤ 1 / 2) (z : Cube R) :
    ∑ A : Finset (Cube R) with z ∈ A, aRes θ κ' A * Real.exp (κ₀ * ((A.card : ℝ) + (treeLen A : ℝ))) ≤ 4 * δ := by
  have hδ : 0 ≤ δ := le_trans (by positivity) h1
  refine (Finset.sum_le_sum fun A _ => res_one hθ hκ hκ' h1 A).trans ?_
  rw [← Finset.mul_sum]
  have := sum_sets_small dT (by positivity : 0 ≤ κ' / 4) hC treeLen z (fun A hA => treeLen_walk A z hA) hδ hδC
  linarith

/-- the sum of the prices of the ties at a cube. -/
theorem tie_sum {θ κ' κ₀ δ Cq r C : ℝ} (hθ : 0 ≤ θ) (hκ₀ : 0 ≤ κ₀) (hκ : κ₀ ≤ κ' / 16) (hκ' : 0 < κ') (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hCq : 1 ≤ Cq)
    (hr : 0 ≤ r) (h1 : θ * Real.exp κ₀ ≤ δ * (δ / (Cq * Real.exp κ₀))) (h2 : Cq * Real.exp κ₀ * Real.exp (-(κ' * r / 16)) ≤ δ)
    (hC : ∀ x : Cube R, ∑ y, Real.exp (-(κ' / 4) * (dT x y : ℝ)) ≤ C) (hδC : 2 * δ * C ≤ 1 / 2) (z : Cube R) :
    ∑ p : Finset (Cube R) × Finset (Cube R) with (p.1.Nonempty ∧ 2 ≤ p.1.card + p.2.card) ∧ z ∈ p.1 ∪ p.2,
      aTie θ κ' Cq r p.1 p.2 * Real.exp (κ₀ * (((p.1 ∪ p.2).card : ℝ) + (treeLen (p.1 ∪ p.2) : ℝ))) ≤ 8 * δ := by
  set g : Finset (Cube R) → ℝ := fun B => 2 * (δ ^ B.card * Real.exp (-(2 * (κ' / 4)) * (treeLen B : ℝ))) with hg
  have hg0 : ∀ B, 0 ≤ g B := fun B => by rw [hg]; positivity
  calc ∑ p : Finset (Cube R) × Finset (Cube R) with (p.1.Nonempty ∧ 2 ≤ p.1.card + p.2.card) ∧ z ∈ p.1 ∪ p.2,
        aTie θ κ' Cq r p.1 p.2 * Real.exp (κ₀ * (((p.1 ∪ p.2).card : ℝ) + (treeLen (p.1 ∪ p.2) : ℝ)))
      ≤ ∑ p : Finset (Cube R) × Finset (Cube R) with (p.1.Nonempty ∧ 2 ≤ p.1.card + p.2.card) ∧ z ∈ p.1 ∪ p.2,
          (if Disjoint p.1 p.2 then g (p.1 ∪ p.2) else 0) := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hp' := (Finset.mem_filter.mp hp).2.1
        unfold aTie
        by_cases hF : Far r p.1 p.2
        · rw [ite_eq_left hF, ite_eq_left hF.1]
          exact tie_one hθ hκ₀ hκ hκ' hδ0 hδ1 hCq hr h1 h2 p.1 p.2 hp'.1 hp'.2 hF
        · rw [ite_eq_right hF, zero_mul]
          split_ifs
          · exact hg0 _
          · exact le_rfl
    _ ≤ ∑ p : Finset (Cube R) × Finset (Cube R) with Disjoint p.1 p.2 ∧ z ∈ p.1 ∪ p.2, g (p.1 ∪ p.2) := by
        rw [← Finset.sum_filter, Finset.filter_filter]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun _ _ _ => hg0 _
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact ⟨hp.2, hp.1.2⟩
    _ = ∑ B : Finset (Cube R) with z ∈ B, ∑ p ∈ (univ.filter fun p : Finset (Cube R) × Finset (Cube R) =>
          Disjoint p.1 p.2 ∧ z ∈ p.1 ∪ p.2) with p.1 ∪ p.2 = B, g (p.1 ∪ p.2) := by
        refine (Finset.sum_fiberwise_of_maps_to (fun p hp => ?_) _).symm
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.2⟩
    _ ≤ ∑ B : Finset (Cube R) with z ∈ B, (2 : ℝ) ^ B.card * g B := by
        refine Finset.sum_le_sum fun B _ => ?_
        rw [Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2], Finset.sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (hg0 B)
        have : ((univ.filter fun p : Finset (Cube R) × Finset (Cube R) => Disjoint p.1 p.2 ∧ z ∈ p.1 ∪ p.2).filter
            fun p => p.1 ∪ p.2 = B).card ≤ B.powerset.card := by
          refine Finset.card_le_card_of_injOn (fun p => p.1) (fun p hp => ?_) fun p hp p' hp' h => ?_
          · have := (Finset.mem_filter.mp hp).2
            exact Finset.mem_coe.mpr (Finset.mem_powerset.mpr (this ▸ Finset.subset_union_left))
          · have h1 := (Finset.mem_filter.mp hp)
            have h2 := (Finset.mem_filter.mp hp')
            have d1 := (Finset.mem_filter.mp h1.1).2.1
            have d2 := (Finset.mem_filter.mp h2.1).2.1
            have e1 : p.2 = B \ p.1 := by rw [← h1.2]; exact (Finset.union_sdiff_cancel_left d1).symm
            have e2 : p'.2 = B \ p'.1 := by rw [← h2.2]; exact (Finset.union_sdiff_cancel_left d2).symm
            have h' : p.1 = p'.1 := h
            exact Prod.ext h' (by rw [e1, e2, h'])
        rw [Finset.card_powerset] at this
        exact_mod_cast this
    _ = 2 * ∑ B : Finset (Cube R) with z ∈ B, (2 * δ) ^ B.card * Real.exp (-(2 * (κ' / 4)) * (treeLen B : ℝ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun B _ => ?_
        rw [hg, mul_pow 2 δ]
        ring
    _ ≤ 2 * (2 * (2 * δ)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        exact sum_sets_small dT (by positivity : 0 ≤ κ' / 4) hC treeLen z (fun A hA => treeLen_walk A z hA) (by positivity) hδC
    _ = 8 * δ := by ring

end trees

/-! ## 3. Two Gaussian densities: a factor `exp(ζ|y|²)` is paid by a larger covariance -/

section gauss

theorem quad_inv_le {ι : Type} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ} (hM : M.PosDef) {μ : ℝ} (hμ : 0 < μ)
    (hf : ∀ y : ι → ℝ, μ * (y ⬝ᵥ y) ≤ y ⬝ᵥ (M *ᵥ y)) (y : ι → ℝ) : y ⬝ᵥ (M⁻¹ *ᵥ y) ≤ μ⁻¹ * (y ⬝ᵥ y) := by
  set z := M⁻¹ *ᵥ y with hz
  have hy : M *ᵥ z = y := by
    rw [hz, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit), Matrix.one_mulVec]
  have h1 := hf z
  rw [hy, dotProduct_comm z y] at h1
  have h2 : 0 ≤ (y - μ • z) ⬝ᵥ (y - μ • z) := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have h3 : (y - μ • z) ⬝ᵥ (y - μ • z) = y ⬝ᵥ y - 2 * μ * (y ⬝ᵥ z) + μ * (μ * (z ⬝ᵥ z)) := by
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul, dotProduct_comm z y]
    ring
  rw [h3] at h2
  have h4 := mul_le_mul_of_nonneg_left h1 hμ.le
  rw [inv_mul_eq_div, le_div_iff₀ hμ]
  linarith

theorem quad_inv_ge {ι : Type} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ} (hM : M.PosDef) {c : ℝ} (hc : 0 < c)
    (hf : ∀ y : ι → ℝ, y ⬝ᵥ (M *ᵥ y) ≤ c * (y ⬝ᵥ y)) (y : ι → ℝ) : c⁻¹ * (y ⬝ᵥ y) ≤ y ⬝ᵥ (M⁻¹ *ᵥ y) := by
  set z := M⁻¹ *ᵥ y with hz
  have hy : M *ᵥ z = y := by
    rw [hz, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit), Matrix.one_mulVec]
  have hs : Mᵀ = M := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, hM.isHermitian.eq]
  have hsym : z ⬝ᵥ (M *ᵥ y) = y ⬝ᵥ y := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hs, hy]
  have hpsd : 0 ≤ (z - c⁻¹ • y) ⬝ᵥ (M *ᵥ (z - c⁻¹ • y)) := by
    have := hM.posSemidef.dotProduct_mulVec_nonneg (z - c⁻¹ • y)
    rwa [star_trivial] at this
  have h3 : (z - c⁻¹ • y) ⬝ᵥ (M *ᵥ (z - c⁻¹ • y)) = y ⬝ᵥ z - 2 * c⁻¹ * (y ⬝ᵥ y) + c⁻¹ * (c⁻¹ * (y ⬝ᵥ (M *ᵥ y))) := by
    simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, hy, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul, hsym,
      dotProduct_comm z y]
    ring
  rw [h3] at hpsd
  have h5 : c⁻¹ * (y ⬝ᵥ (M *ᵥ y)) ≤ y ⬝ᵥ y := by
    rw [inv_mul_eq_div, div_le_iff₀ hc, mul_comm]
    exact hf y
  have h6 := mul_le_mul_of_nonneg_left h5 (inv_pos.mpr hc).le
  linarith

/-- the form of the marginal density on `T` has the floor of the full form. -/
theorem marg_floor {U : Type} [Fintype U] [DecidableEq U] {Q : Matrix U U ℝ} (hQ : Q.PosDef) {μ : ℝ} (hμ : 0 < μ)
    (hf : ∀ y : U → ℝ, μ * (y ⬝ᵥ y) ≤ y ⬝ᵥ (Q *ᵥ y)) (T : Finset U) (y : T → ℝ) :
    μ * (y ⬝ᵥ y) ≤ y ⬝ᵥ ((Q⁻¹.submatrix (Subtype.val : T → U) Subtype.val)⁻¹ *ᵥ y) := by
  have hS : (Q⁻¹.submatrix (Subtype.val : T → U) Subtype.val).PosDef := hQ.inv.submatrix Subtype.val_injective
  have h := quad_inv_ge hS (inv_pos.mpr hμ) (fun y => ?_) y
  · rwa [inv_inv] at h
  · rw [← PRF1P.DataA.ext_quad_P1AS6, ← PRF1P.DataA.normExtP1AS3H]
    exact quad_inv_le hQ hμ hf _

theorem smul_inv' {ι : Type} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℝ} (hS : S.PosDef) {l : ℝ} (hl : 0 < l) :
    (l • S)⁻¹ = l⁻¹ • S⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hl.ne', one_smul]
  exact Matrix.mul_nonsing_inv S ((Matrix.isUnit_iff_isUnit_det S).mp hS.isUnit)

theorem pdens_smul {ι : Type} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℝ} (hS : S.PosDef) {l : ℝ} (hl : 0 < l) (y : ι → ℝ) :
    PRF1P.pdens (l • S) y = (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * ((Real.sqrt l ^ Fintype.card ι)⁻¹ * S.det ^ (-(1 : ℝ) / 2)) *
      Real.exp (-(1 / 2) * (l⁻¹ * (y ⬝ᵥ (S⁻¹ *ᵥ y)))) := by
  unfold PRF1P.pdens
  rw [smul_inv' hS hl, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.det_smul,
    Real.mul_rpow (pow_nonneg hl.le _) hS.det_pos.le]
  have h : (l ^ Fintype.card ι) ^ (-(1 : ℝ) / 2) = (Real.sqrt l ^ Fintype.card ι)⁻¹ := by
    rw [neg_div, Real.rpow_neg (pow_nonneg hl.le _), ← Real.sqrt_eq_rpow]
    congr 1
    rw [Real.sqrt_eq_iff_mul_self_eq (pow_nonneg hl.le _) (by positivity), ← mul_pow, Real.mul_self_sqrt hl.le]
  rw [h]

/-- **the comparison**: `exp(ζ|y|²)` times the density of covariance `lam·S` is at most `(1+2η)^(n/2)` times the density of covariance
    `(1+2η)·S`. -/
theorem pdens_compare {ι : Type} [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℝ} (hS : S.PosDef) {μ η lam : ℝ} (hμ : 0 < μ) (hη : 0 < η)
    (hη2 : η ≤ 1 / 2) (h1 : 1 ≤ lam) (h2 : lam ≤ 1 + η) (hf : ∀ y : ι → ℝ, μ * (y ⬝ᵥ y) ≤ y ⬝ᵥ (S⁻¹ *ᵥ y)) (y : ι → ℝ) :
    PRF1P.pdens (lam • S) y * Real.exp (μ * η / 6 * (y ⬝ᵥ y)) ≤
      Real.sqrt (1 + 2 * η) ^ Fintype.card ι * PRF1P.pdens ((1 + 2 * η) • S) y := by
  have hl : 0 < lam := by linarith
  have hl' : 0 < 1 + 2 * η := by linarith
  rw [pdens_smul hS hl, pdens_smul hS hl']
  have hy0 : 0 ≤ y ⬝ᵥ y := Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hq := hf y
  set q := y ⬝ᵥ (S⁻¹ *ᵥ y) with hqd
  have hs : 0 < Real.sqrt (1 + 2 * η) ^ Fintype.card ι := pow_pos (Real.sqrt_pos.mpr hl') _
  have hs1 : (Real.sqrt lam ^ Fintype.card ι)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_pow₀ (Real.one_le_sqrt.mpr h1))
  have hdet : 0 ≤ S.det ^ (-(1 : ℝ) / 2) := Real.rpow_nonneg hS.det_pos.le _
  have hpi : 0 ≤ (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) := Real.rpow_nonneg (by positivity) _
  have hinv : η / 3 ≤ lam⁻¹ - (1 + 2 * η)⁻¹ := by
    have a1 : (1 + η)⁻¹ ≤ lam⁻¹ := inv_anti₀ hl h2
    have a2 : η / 3 ≤ (1 + η)⁻¹ - (1 + 2 * η)⁻¹ := by
      rw [inv_sub_inv (by linarith) (by linarith), div_le_div_iff₀ (by norm_num) (by positivity)]
      have a3 : (1 + η) * (1 + 2 * η) ≤ 3 := by nlinarith
      have a4 := mul_le_mul_of_nonneg_left a3 hη.le
      linarith
    linarith
  have hexp : Real.exp (-(1 / 2) * (lam⁻¹ * q)) * Real.exp (μ * η / 6 * (y ⬝ᵥ y)) ≤ Real.exp (-(1 / 2) * ((1 + 2 * η)⁻¹ * q)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hq0 : 0 ≤ q := le_trans (mul_nonneg hμ.le hy0) hq
    have b1 := mul_le_mul_of_nonneg_right hinv hq0
    have b2 := mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ η / 3)
    nlinarith
  calc (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * ((Real.sqrt lam ^ Fintype.card ι)⁻¹ * S.det ^ (-(1 : ℝ) / 2)) *
          Real.exp (-(1 / 2) * (lam⁻¹ * q)) * Real.exp (μ * η / 6 * (y ⬝ᵥ y))
      = (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * ((Real.sqrt lam ^ Fintype.card ι)⁻¹ * S.det ^ (-(1 : ℝ) / 2)) *
          (Real.exp (-(1 / 2) * (lam⁻¹ * q)) * Real.exp (μ * η / 6 * (y ⬝ᵥ y))) := by ring
    _ ≤ (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) * (1 * S.det ^ (-(1 : ℝ) / 2)) * Real.exp (-(1 / 2) * ((1 + 2 * η)⁻¹ * q)) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs1 hdet) hpi) hexp (by positivity) (by positivity)
    _ = _ := by
        field_simp

/-- a bounded measurable function is integrable against a pinned Gaussian density. -/
theorem pinned_integrable {U : Type} [Fintype U] [DecidableEq U] (T H : Finset U) {S : Matrix T T ℝ} (hS : S.PosDef) {μ lam : ℝ}
    (hμ : 0 < μ) (hl : 0 < lam) (hf : ∀ y : T → ℝ, μ * (y ⬝ᵥ y) ≤ y ⬝ᵥ (S⁻¹ *ᵥ y)) (G : (U → ℝ) → ℝ) (hG : Measurable G) (B : ℝ)
    (hB : ∀ x, |G x| ≤ B) :
    Integrable fun x : ((T \ H : Finset U) → ℝ) =>
      PRF1P.pdens (lam • S) (fun u : T => if h : u.1 ∈ T \ H then x ⟨u.1, h⟩ else 0) * G (PRF1P.ext (T \ H) x) := by
  have hY : ∀ x : ((T \ H : Finset U) → ℝ), (fun u : T => if h : u.1 ∈ T \ H then x ⟨u.1, h⟩ else 0) =
      fun u : T => PRF1P.ext (T \ H) x u.1 := fun x => rfl
  have hn : ∀ x : ((T \ H : Finset U) → ℝ), (fun u : T => PRF1P.ext (T \ H) x u.1) ⬝ᵥ (fun u : T => PRF1P.ext (T \ H) x u.1) = ∑ i, x i ^ 2 := by
    intro x
    have h1 := PRF1P.DataA.normExtP1AS3H (T \ H) x
    have h2 : (fun u : T => PRF1P.ext (T \ H) x u.1) ⬝ᵥ (fun u : T => PRF1P.ext (T \ H) x u.1) = PRF1P.ext (T \ H) x ⬝ᵥ PRF1P.ext (T \ H) x := by
      unfold dotProduct
      rw [PRF1P.DataA.ext_sum_P1AS6 T (fun i => PRF1P.ext (T \ H) x i * PRF1P.ext (T \ H) x i)]
      intro i hi
      have : i ∉ T \ H := fun h => hi (Finset.mem_sdiff.mp h).1
      simp [PRF1P.ext, this]
    rw [h2, h1]
    exact Finset.sum_congr rfl fun i _ => (pow_two _).symm
  set c : ℝ := (2 * Real.pi) ^ (-(Fintype.card T : ℝ) / 2) * ((Real.sqrt lam ^ Fintype.card T)⁻¹ * S.det ^ (-(1 : ℝ) / 2)) with hc
  have hc0 : 0 ≤ c := by
    have := hS.det_pos
    positivity
  have hgi := (PRF1P.gaussIntP1AS3H (↥(T \ H)) (μ / (2 * lam)) (by positivity)).const_mul (c * B)
  have hem : Measurable fun x : ((T \ H : Finset U) → ℝ) => PRF1P.ext (T \ H) x := by
    refine measurable_pi_iff.mpr fun u => ?_
    unfold PRF1P.ext
    split_ifs with h
    · exact measurable_pi_apply _
    · exact measurable_const
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  refine hgi.mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
  · refine Measurable.aestronglyMeasurable (Measurable.mul ?_ (hG.comp hem))
    simp only [hY, pdens_smul hS hl]
    have hu : ∀ u : T, Measurable fun x : ((T \ H : Finset U) → ℝ) => PRF1P.ext (T \ H) x u.1 :=
      fun u => measurable_pi_iff.mp hem u.1
    refine Measurable.const_mul (Real.measurable_exp.comp ?_) _
    simp only [dotProduct, Matrix.mulVec]
    fun_prop
  · rw [hY, pdens_smul hS hl, ← hc, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hc0 (Real.exp_pos _).le)]
    have h3 := hf (fun u : T => PRF1P.ext (T \ H) x u.1)
    rw [hn] at h3
    calc _ ≤ c * Real.exp (-(μ / (2 * lam)) * ∑ i, x i ^ 2) * B := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hc0) (hB _) (abs_nonneg _) (by positivity)
          have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 1 / 2 * lam⁻¹)
          have e : μ / (2 * lam) * ∑ i, x i ^ 2 = 1 / 2 * lam⁻¹ * (μ * ∑ i, x i ^ 2) := by field_simp
          rw [neg_mul (μ / (2 * lam)), e]
          linarith
      _ = _ := by ring

/-- the same integral on two sets of labels. -/
theorem pexp_change {U : Type} [Fintype U] [DecidableEq U] {C : Matrix U U ℝ} (hC : C.PosDef) (W T H : Finset U) (hW : H ⊆ W) (hT : H ⊆ T)
    (G : (U → ℝ) → ℝ) (hGm : Measurable G) (hG : ∀ x x' : U → ℝ, (∀ u ∈ T, x u = x' u) → G x = G x') (hTW : T ⊆ W) :
    PRF1P.pexp W H (C.submatrix Subtype.val Subtype.val) G = PRF1P.pexp T H (C.submatrix Subtype.val Subtype.val) G := by
  rw [PRF1P.pexp_marg_P1AS5 C hC W H hW G hGm (fun x x' h => hG x x' fun u hu => h u (hTW hu)), PRF1P.pexp_marg_P1AS5 C hC T H hT G hGm hG]

/-- **the price of the defects**: the integral of `f ≤ A ∏ 1(|x_u| > P) F` against the density of covariance `lam·Q⁻¹`, by the integral of `F`
    against the density of covariance `(1+2η)·Q⁻¹`. -/
theorem gauss_main {U : Type} [Fintype U] [DecidableEq U] {Q : Matrix U U ℝ} (hQ : Q.PosDef) {μ η lam : ℝ} (hμ : 0 < μ) (hη : 0 < η)
    (hη2 : η ≤ 1 / 2) (h1 : 1 ≤ lam) (h2 : lam ≤ 1 + η) (hf : ∀ y : U → ℝ, μ * (y ⬝ᵥ y) ≤ y ⬝ᵥ (Q *ᵥ y))
    (W T La H Df : Finset U) (hTW : T ⊆ W) (hLT : La ⊆ T) (hH : H ⊆ La) (hD : Df ⊆ T) (P A B : ℝ) (hP : 0 ≤ P) (hA : 0 ≤ A)
    (f F : (U → ℝ) → ℝ) (hf0 : ∀ x, 0 ≤ f x) (hF : Measurable F) (hF0 : ∀ x, 0 ≤ F x) (hFB : ∀ x, F x ≤ B)
    (hFr : ∀ x x' : U → ℝ, (∀ u ∈ La, x u = x' u) → F x = F x')
    (hfF : ∀ x, f x ≤ A * (∏ u ∈ Df, if P < |x u| then (1 : ℝ) else 0) * F x) :
    PRF1P.pexp W H (lam • (Q⁻¹.submatrix Subtype.val Subtype.val : Matrix W W ℝ)) f ≤
      A * Real.exp (-(μ * η / 6 * P ^ 2)) ^ Df.card * Real.sqrt (1 + 2 * η) ^ T.card *
        PRF1P.pexp La H ((1 + 2 * η) • (Q⁻¹.submatrix Subtype.val Subtype.val : Matrix La La ℝ)) F := by
  have hl : 0 < lam := by linarith
  have hl' : 0 < 1 + 2 * η := by linarith
  have hC : Q⁻¹.PosDef := hQ.inv
  have hB0 : 0 ≤ B := (hF0 0).trans (hFB 0)
  set f' : (U → ℝ) → ℝ := fun x => A * (∏ u ∈ Df, if P < |x u| then (1 : ℝ) else 0) * F x with hf'
  have hp01 : ∀ x : U → ℝ, 0 ≤ (∏ u ∈ Df, if P < |x u| then (1 : ℝ) else 0) ∧ (∏ u ∈ Df, if P < |x u| then (1 : ℝ) else 0) ≤ 1 := by
    intro x
    refine ⟨Finset.prod_nonneg fun u _ => by split_ifs <;> norm_num, Finset.prod_le_one₀ (fun u _ => by split_ifs <;> norm_num) fun u _ => by split_ifs <;> norm_num⟩
  have hf'0 : ∀ x, 0 ≤ f' x := fun x => mul_nonneg (mul_nonneg hA (hp01 x).1) (hF0 x)
  have hf'm : Measurable f' := by
    refine (Measurable.const_mul (Finset.measurable_prod _ fun u _ => ?_) _).mul hF
    exact Measurable.ite (measurableSet_lt measurable_const (continuous_abs.measurable.comp (measurable_pi_apply u))) measurable_const measurable_const
  have hf'B : ∀ x, |f' x| ≤ A * B := by
    intro x
    rw [abs_of_nonneg (hf'0 x)]
    have := mul_le_mul_of_nonneg_left (hp01 x).2 hA
    rw [mul_one] at this
    exact mul_le_mul this (hFB x) (hF0 x) hA
  have hf'r : ∀ x x' : U → ℝ, (∀ u ∈ T, x u = x' u) → f' x = f' x' := by
    intro x x' h
    simp only [hf']
    rw [hFr x x' fun u hu => h u (hLT hu), Finset.prod_congr rfl fun u hu => by rw [h u (hD hu)]]
  have hSW : (Q⁻¹.submatrix Subtype.val Subtype.val : Matrix W W ℝ).PosDef := hC.submatrix Subtype.val_injective
  have hST : (Q⁻¹.submatrix Subtype.val Subtype.val : Matrix T T ℝ).PosDef := hC.submatrix Subtype.val_injective
  -- the windows and all labels outside `T` go
  have s1 : PRF1P.pexp W H (lam • (Q⁻¹.submatrix Subtype.val Subtype.val : Matrix W W ℝ)) f ≤
      PRF1P.pexp W H (lam • (Q⁻¹.submatrix Subtype.val Subtype.val : Matrix W W ℝ)) f' := by
    unfold PRF1P.pexp
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => ?_)
      (pinned_integrable W H hSW hμ hl (marg_floor hQ hμ hf W) f' hf'm (A * B) hf'B) (Filter.Eventually.of_forall fun x => ?_)
    · exact mul_nonneg (PRF1P.pdens_nonneg_P1AS5 _ (hSW.smul hl) _) (hf0 _)
    · exact mul_le_mul_of_nonneg_left (hfF _) (PRF1P.pdens_nonneg_P1AS5 _ (hSW.smul hl) _)
  have s2 : PRF1P.pexp W H (lam • (Q⁻¹.submatrix Subtype.val Subtype.val : Matrix W W ℝ)) f' =
      PRF1P.pexp T H (lam • (Q⁻¹.submatrix Subtype.val Subtype.val : Matrix T T ℝ)) f' :=
    pexp_change (hC.smul hl) W T H ((hH.trans hLT).trans hTW) (hH.trans hLT) f' hf'm hf'r hTW
  -- the comparison of the densities on `T`
  have s3 : PRF1P.pexp T H (lam • (Q⁻¹.submatrix Subtype.val Subtype.val : Matrix T T ℝ)) f' ≤
      A * Real.exp (-(μ * η / 6 * P ^ 2)) ^ Df.card * Real.sqrt (1 + 2 * η) ^ T.card *
        PRF1P.pexp T H ((1 + 2 * η) • (Q⁻¹.submatrix Subtype.val Subtype.val : Matrix T T ℝ)) F := by
    unfold PRF1P.pexp
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => ?_)
      ((pinned_integrable T H hST hμ hl' (marg_floor hQ hμ hf T) F hF B (fun x => by rw [abs_of_nonneg (hF0 x)]; exact hFB x)).const_mul _)
      (Filter.Eventually.of_forall fun x => ?_)
    · exact mul_nonneg (PRF1P.pdens_nonneg_P1AS5 _ (hST.smul hl) _) (hf'0 _)
    · have hc := pdens_compare hST hμ hη hη2 h1 h2 (marg_floor hQ hμ hf T) (fun u : T => PRF1P.ext (T \ H) x u.1)
      rw [Fintype.card_coe] at hc
      set S := (Q⁻¹.submatrix Subtype.val Subtype.val : Matrix T T ℝ)
      set y : T → ℝ := fun u : T => PRF1P.ext (T \ H) x u.1 with hy
      set X := PRF1P.ext (T \ H) x
      show PRF1P.pdens (lam • S) y * (A * (∏ u ∈ Df, if P < |X u| then (1 : ℝ) else 0) * F X) ≤
        A * Real.exp (-(μ * η / 6 * P ^ 2)) ^ Df.card * Real.sqrt (1 + 2 * η) ^ T.card * (PRF1P.pdens ((1 + 2 * η) • S) y * F X)
      have hz : 0 ≤ μ * η / 6 := by positivity
      have hd1 : (∏ u ∈ Df, if P < |X u| then (1 : ℝ) else 0) ≤
          Real.exp (-(μ * η / 6 * P ^ 2)) ^ Df.card * Real.exp (μ * η / 6 * (y ⬝ᵥ y)) := by
        calc (∏ u ∈ Df, if P < |X u| then (1 : ℝ) else 0) ≤ ∏ u ∈ Df, Real.exp (-(μ * η / 6 * P ^ 2)) * Real.exp (μ * η / 6 * X u ^ 2) := by
              refine Finset.prod_le_prod₀ (fun u _ => by split_ifs <;> norm_num) fun u _ => ?_
              split_ifs with h
              · rw [← Real.exp_add]
                refine Real.one_le_exp ?_
                have : P ^ 2 ≤ X u ^ 2 := by rw [← sq_abs (X u)]; exact pow_le_pow_left₀ hP h.le 2
                have := mul_le_mul_of_nonneg_left this hz
                linarith
              · positivity
          _ = Real.exp (-(μ * η / 6 * P ^ 2)) ^ Df.card * Real.exp (μ * η / 6 * ∑ u ∈ Df, X u ^ 2) := by
              rw [Finset.prod_mul_distrib, Finset.prod_const, ← Real.exp_sum, Finset.mul_sum]
          _ ≤ _ := by
              refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hz)) (by positivity)
              calc ∑ u ∈ Df, X u ^ 2 ≤ ∑ u ∈ T, X u ^ 2 := Finset.sum_le_sum_of_subset_of_nonneg hD fun _ _ _ => sq_nonneg _
                _ = y ⬝ᵥ y := by
                  rw [← Finset.sum_coe_sort T fun u => X u ^ 2]
                  exact Finset.sum_congr rfl fun u _ => pow_two _
      have hpd := PRF1P.pdens_nonneg_P1AS5 _ (hST.smul hl) y
      calc PRF1P.pdens (lam • S) y * (A * (∏ u ∈ Df, if P < |X u| then (1 : ℝ) else 0) * F X)
          ≤ PRF1P.pdens (lam • S) y * (A * (Real.exp (-(μ * η / 6 * P ^ 2)) ^ Df.card * Real.exp (μ * η / 6 * (y ⬝ᵥ y))) * F X) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd1 hA) (hF0 _)) hpd
        _ = A * Real.exp (-(μ * η / 6 * P ^ 2)) ^ Df.card * F X * (PRF1P.pdens (lam • S) y * Real.exp (μ * η / 6 * (y ⬝ᵥ y))) := by ring
        _ ≤ A * Real.exp (-(μ * η / 6 * P ^ 2)) ^ Df.card * F X * (Real.sqrt (1 + 2 * η) ^ T.card * PRF1P.pdens ((1 + 2 * η) • S) y) := by
            refine mul_le_mul_of_nonneg_left hc ?_
            have := hF0 X
            positivity
        _ = _ := by ring
  have s4 : PRF1P.pexp T H ((1 + 2 * η) • (Q⁻¹.submatrix Subtype.val Subtype.val : Matrix T T ℝ)) F =
      PRF1P.pexp La H ((1 + 2 * η) • (Q⁻¹.submatrix Subtype.val Subtype.val : Matrix La La ℝ)) F :=
    pexp_change (hC.smul hl') T La H (hH.trans hLT) hH F hF hFr hLT
  rw [← s4]
  exact s1.trans (s2.trans_le s3)

end gauss

/-! ## 4. Sets of pieces -/

section pieces

variable {R : ℕ} [NeZero R] {K : Comps R}

theorem mem_cps {b : Finset (Fin 2 ⊕ Piece K)} {c : K.C} : c ∈ cps b ↔ Sum.inr (Sum.inl c) ∈ b := by simp [cps]
theorem mem_rss {b : Finset (Fin 2 ⊕ Piece K)} {A : {A : Finset (Cube R) // A.Nonempty}} :
    A ∈ rss b ↔ Sum.inr (Sum.inr (Sum.inl A)) ∈ b := by simp [rss]
theorem mem_tis {b : Finset (Fin 2 ⊕ Piece K)} {p : {p : Finset (Cube R) × Finset (Cube R) // p.1.Nonempty ∧ 2 ≤ p.1.card + p.2.card}} :
    p ∈ tis b ↔ Sum.inr (Sum.inr (Sum.inr (Sum.inl p))) ∈ b := by simp [tis]
theorem mem_dfs {b : Finset (Fin 2 ⊕ Piece K)} {u : A0Var R} : u ∈ dfs b ↔ Sum.inr (Sum.inr (Sum.inr (Sum.inr u))) ∈ b := by simp [dfs]
theorem mem_mks {b : Finset (Fin 2 ⊕ Piece K)} {i : Fin 2} : i ∈ mks b ↔ Sum.inl i ∈ b := by simp [mks]

/-- a product over a set of pieces, kind by kind. -/
theorem prod_pieces (b : Finset (Fin 2 ⊕ Piece K)) (f : Fin 2 ⊕ Piece K → ℝ) :
    ∏ p ∈ b, f p = (∏ i ∈ mks b, f (Sum.inl i)) * ((∏ c ∈ cps b, f (Sum.inr (Sum.inl c))) *
      ((∏ A ∈ rss b, f (Sum.inr (Sum.inr (Sum.inl A)))) * ((∏ p ∈ tis b, f (Sum.inr (Sum.inr (Sum.inr (Sum.inl p))))) *
        ∏ u ∈ dfs b, f (Sum.inr (Sum.inr (Sum.inr (Sum.inr u))))))) := by
  have h : ∀ {α : Type} [Fintype α] (s : Finset α) (g : α → ℝ), ∏ i ∈ s, g i = ∏ i, if i ∈ s then g i else 1 := by
    intro α _ s g
    rw [← Finset.prod_filter]
    exact Finset.prod_congr (by ext i; simp) fun _ _ => rfl
  rw [h b f, h (mks b), h (cps b), h (rss b), h (tis b), h (dfs b), Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_sum_type,
    Fintype.prod_sum_type]
  simp only [mem_cps, mem_rss, mem_tis, mem_dfs, mem_mks]

theorem prem_sub (K : Comps R) : ∀ p, prem K p ⊆ lab (psupp K p) := by
  intro p
  match p with
  | Sum.inl i => exact Finset.empty_subset _
  | Sum.inr (Sum.inl c) =>
    refine (K.H_sub c).trans fun u hu => ?_
    rw [mem_lab] at hu ⊢
    exact K.W_sub c hu
  | Sum.inr (Sum.inr (Sum.inl A)) => exact Finset.empty_subset _
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl p))) => exact Finset.empty_subset _
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr u))) => exact Finset.empty_subset _

theorem psupp_nonempty (K : Comps R) : ∀ p, (psupp K p).Nonempty := by
  intro p
  match p with
  | Sum.inl i => exact K.box_ne i
  | Sum.inr (Sum.inl c) => exact (K.W_ne c).mono (K.W_sub c)
  | Sum.inr (Sum.inr (Sum.inl A)) => exact A.2
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl p))) => exact p.2.1.mono Finset.subset_union_left
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr u))) => exact Finset.singleton_nonempty _

/-- the removed labels of a set of pieces are those of its components. -/
theorem pins_eq (b : Finset (Fin 2 ⊕ Piece K)) : pins (prem K) b = K.HH (cps b) := by
  ext u
  simp only [pins, Comps.HH, Finset.mem_biUnion]
  constructor
  · rintro ⟨p, hp, hu⟩
    match p, hp, hu with
    | Sum.inl i, _, hu => exact absurd hu (Finset.notMem_empty u)
    | Sum.inr (Sum.inl c), hp, hu => exact ⟨c, mem_cps.mpr hp, hu⟩
    | Sum.inr (Sum.inr (Sum.inl A)), _, hu => exact absurd hu (Finset.notMem_empty u)
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl p))), _, hu => exact absurd hu (Finset.notMem_empty u)
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr v))), _, hu => exact absurd hu (Finset.notMem_empty u)
  · rintro ⟨c, hc, hu⟩
    exact ⟨_, mem_cps.mp hc, hu⟩

theorem HH_sub (σ : Finset K.C) : K.HH σ ⊆ lab (K.WW σ) := by
  intro u hu
  obtain ⟨c, hc, h⟩ := Finset.mem_biUnion.mp hu
  exact (mem_lab _ _).mpr (Finset.mem_biUnion.mpr ⟨c, hc, (mem_lab _ _).mp (K.H_sub c h)⟩)

/-- the body and the defects lie in the region. -/
theorem body_sub (b : Finset (Fin 2 ⊕ Piece K)) : lab (body b) ⊆ region (psupp K) b := by
  intro u hu
  rw [mem_lab] at hu
  refine (mem_lab _ _).mpr (Finset.mem_biUnion.mpr ?_)
  rcases Finset.mem_union.mp hu with h | h
  · rcases Finset.mem_union.mp h with h | h
    · obtain ⟨c, hc, h⟩ := Finset.mem_biUnion.mp h
      exact ⟨_, mem_cps.mp hc, h⟩
    · obtain ⟨A, hA, h⟩ := Finset.mem_biUnion.mp h
      exact ⟨_, mem_rss.mp hA, h⟩
  · obtain ⟨p, hp, h⟩ := Finset.mem_biUnion.mp h
    exact ⟨_, mem_tis.mp hp, h⟩

theorem dfs_sub (b : Finset (Fin 2 ⊕ Piece K)) : dfs b ⊆ region (psupp K) b := by
  intro u hu
  exact (mem_lab _ _).mpr (Finset.mem_biUnion.mpr ⟨_, mem_dfs.mp hu, Finset.mem_singleton_self _⟩)

theorem WW_sub_body (b : Finset (Fin 2 ⊕ Piece K)) : K.WW (cps b) ⊆ body b := by
  intro z hz
  obtain ⟨c, hc, h⟩ := Finset.mem_biUnion.mp hz
  exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨c, hc, K.W_sub c h⟩))

theorem lab_mono {T T' : Finset (Cube R)} (h : T ⊆ T') : lab T ⊆ lab T' := fun _ hu =>
  (mem_lab _ _).mpr (h ((mem_lab _ _).mp hu))

theorem res_sub_body {b : Finset (Fin 2 ⊕ Piece K)} {A : {A : Finset (Cube R) // A.Nonempty}} (hA : A ∈ rss b) : A.1 ⊆ body b :=
  fun _ hz => Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨A, hA, hz⟩))

theorem tie_sub_body {b : Finset (Fin 2 ⊕ Piece K)}
    {p : {p : Finset (Cube R) × Finset (Cube R) // p.1.Nonempty ∧ 2 ≤ p.1.card + p.2.card}} (hp : p ∈ tis b) : p.1.1 ∪ p.1.2 ⊆ body b :=
  fun _ hz => Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hp, hz⟩)

/-- in a separated family a label over `𝒲(c)` that is removed by the family is removed by `c`. -/
theorem HH_of_W {σ : Finset K.C} (hσ : K.Sep σ) {c : K.C} (hc : c ∈ σ) {u : A0Var R} (hu : u ∈ lab (K.W c)) (h : u ∈ K.HH σ) :
    u ∈ K.H c := by
  obtain ⟨c', hc', h'⟩ := Finset.mem_biUnion.mp h
  by_cases e : c = c'
  · rw [e]; exact h'
  · exact absurd ((mem_lab _ _).mp (K.H_sub c' h')) (Finset.disjoint_left.mp (K.sep_disj c c' (hσ c hc c' hc' e)) ((mem_lab _ _).mp hu))

/-- the marks of separated components are different. -/
theorem prod_marks {b : Finset (Fin 2 ⊕ Piece K)} (hL : Legal b) (g : Fin 2 → ℝ) :
    ∏ i ∈ mks b, g i = ∏ c ∈ cps b, ∏ i ∈ K.mark c, g i := by
  rw [hL.2.1, Finset.prod_biUnion]
  intro c hc c' hc' hne
  rw [Function.onFun, Finset.disjoint_left]
  intro i hi hi'
  obtain ⟨z, hz⟩ := K.box_ne i
  exact Finset.disjoint_left.mp (K.sep_disj c c' (hL.1 c hc c' hc' hne)) (K.box_sub c i hi hz) (K.box_sub c' i hi' hz)

theorem WW_card {σ : Finset K.C} : (K.WW σ).card ≤ ∑ c ∈ σ, (K.W c).card := Finset.card_biUnion_le

/-- the cubes of `q` of a legal tie lie in different components. -/
theorem tie_far {σ : Finset K.C} (hσ : K.Sep σ) {q A : Finset (Cube R)} (hT : K.IsTie σ q A) {r : ℝ}
    (hr : ∀ c c', K.sep c c' → ∀ z ∈ K.W c, ∀ y ∈ K.W c', r ≤ (dT z y : ℝ)) : Far r q A := by
  obtain ⟨_, _, hsub, hcard, hdisj⟩ := hT
  refine ⟨Finset.disjoint_left.mpr fun z hz hz' => Finset.disjoint_left.mp hdisj hz' (hsub hz), fun x hx y hy hxy => ?_⟩
  -- the component of a cube
  have h1 : ∀ z ∈ q, ∃ c ∈ K.hit σ q, z ∈ K.W c := by
    intro z hz
    obtain ⟨c, hc, h⟩ := Finset.mem_biUnion.mp (hsub hz)
    exact ⟨c, Finset.mem_filter.mpr ⟨hc, Finset.not_disjoint_iff.mpr ⟨z, h, hz⟩⟩, h⟩
  have : Nonempty K.C := ⟨(h1 x hx).choose⟩
  choose! co hco1 hco2 using h1
  have himg : q.image co = K.hit σ q := by
    refine Finset.Subset.antisymm (fun c hc => ?_) fun c hc => ?_
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hc
      exact hco1 z hz
    · obtain ⟨hcσ, hcq⟩ := Finset.mem_filter.mp hc
      obtain ⟨z, hzc, hzq⟩ := Finset.not_disjoint_iff.mp hcq
      refine Finset.mem_image.mpr ⟨z, hzq, ?_⟩
      by_contra hne
      exact Finset.disjoint_left.mp (K.sep_disj _ _ (hσ _ (Finset.mem_filter.mp (hco1 z hzq)).1 c hcσ hne)) (hco2 z hzq) hzc
  have hinj : Set.InjOn co q := Finset.card_image_iff.mp (by rw [himg, hcard])
  have hne : co x ≠ co y := fun h => hxy (hinj hx hy h)
  exact hr _ _ (hσ _ (Finset.mem_filter.mp (hco1 x hx)).1 _ (Finset.mem_filter.mp (hco1 y hy)).1 hne) x (hco2 x hx) y (hco2 y hy)

end pieces

/-! ## 5. The function of a legal set of pieces -/

section phifun

variable {R : ℕ} [NeZero R] {K : Comps R} (E : Expo K)

theorem fc_nonneg (c : K.C) (x : A0Var R → ℝ) : 0 ≤ E.fc c x :=
  integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (Real.exp_pos _).le

theorem fc_joint (c : K.C) : Measurable fun p : (A0Var R → ℝ) × K.Om c => ‖E.Phi c p.1 p.2‖ * Real.exp (-E.gS c p.1 p.2) :=
  (E.Phi_meas c).norm.mul (Real.measurable_exp.comp (E.gS_meas c).neg)

theorem fc_int (h : E.Conv) (c : K.C) (x : A0Var R → ℝ) :
    Integrable fun w : K.Om c => ‖E.Phi c x w‖ * Real.exp (-E.gS c x w) := by
  obtain ⟨m, hm, hb⟩ := h.comp c
  refine hm.mono' ((fc_joint E c).comp measurable_prodMk_left).aestronglyMeasurable (Filter.Eventually.of_forall fun w => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)]
  exact hb x w

theorem fc_bdd (h : E.Conv) (c : K.C) : ∃ B : ℝ, 0 ≤ B ∧ ∀ x, E.fc c x ≤ B := by
  obtain ⟨m, hm, hb⟩ := h.comp c
  have h1 : ∀ x, E.fc c x ≤ ∫ w, m w := fun x =>
    integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => mul_nonneg (norm_nonneg _) (Real.exp_pos _).le) hm
      (Filter.Eventually.of_forall fun w => hb x w)
  exact ⟨_, (fc_nonneg E c 0).trans (h1 0), h1⟩

theorem fc_meas (c : K.C) : Measurable (E.fc c) :=
  ((fc_joint E c).stronglyMeasurable.integral_prod_right').measurable

theorem fc_reads (c : K.C) (x x' : A0Var R → ℝ) (h : ∀ u ∈ lab (K.W c) \ K.H c, x u = x' u) : E.fc c x = E.fc c x' := by
  unfold Expo.fc
  refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  show ‖E.Phi c x w‖ * Real.exp (-E.gS c x w) = ‖E.Phi c x' w‖ * Real.exp (-E.gS c x' w)
  rw [E.Phi_reads c w x x' h, E.gS_reads c w x x' h]

theorem chi_sub_one (x : A0Var R → ℝ) (u : A0Var R) : |E.chi x u - 1| = if E.P < |x u| then 1 else 0 := by
  unfold Expo.chi
  by_cases h : |x u| ≤ E.P
  · rw [ite_eq_left h, ite_eq_right (not_lt.mpr h)]; simp
  · rw [ite_eq_right h, ite_eq_left (not_le.mp h)]; simp

theorem chi_01 (x : A0Var R → ℝ) (u : A0Var R) : 0 ≤ E.chi x u ∧ E.chi x u ≤ 1 := by
  unfold Expo.chi
  split_ifs <;> norm_num

variable {E}

/-- **the function of a legal set of pieces**: the residues and ties go out with their sup norms, the defects are indicators, the components stay. -/
theorem phi_le (hc : E.Conv) {b : Finset (Fin 2 ⊕ Piece K)} (hL : Legal b) {θ κ' Cq : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hκ' : 0 ≤ κ') (hCq : 0 ≤ Cq)
    (hres : ∀ A : Finset (Cube R), A.Nonempty → ∀ x, (∀ u ∈ lab A, |x u| ≤ E.P) → |E.gR A x| ≤ θ ^ A.card * Real.exp (-κ' * (treeLen A : ℝ)))
    (htie : ∀ σ q A, K.Sep σ → K.IsTie σ q A → ∀ x w, (∀ c ∈ σ, E.Phi c x (w c) ≠ 0) → (∀ u ∈ lab A, |x u| ≤ E.P) →
      |E.gT q A (K.hit σ q) x w| ≤ Cq ^ q.card * θ ^ A.card * Real.exp (-κ' * (treeLen (q ∪ A) : ℝ)))
    (hone : ∀ p ∈ tis b, Cq ^ p.1.1.card * θ ^ p.1.2.card * Real.exp (-κ' * (treeLen (p.1.1 ∪ p.1.2) : ℝ)) ≤ 1) (x : A0Var R → ℝ) :
    ‖E.phi b x‖ ≤ ((∏ A ∈ rss b, aRes θ κ' A.1) *
        ∏ p ∈ tis b, 2 * (Cq ^ p.1.1.card * θ ^ p.1.2.card * Real.exp (-κ' * (treeLen (p.1.1 ∪ p.1.2) : ℝ)))) *
      (∏ u ∈ dfs b, if E.P < |x u| then (1 : ℝ) else 0) * ∏ c ∈ cps b, E.fc c x := by
  set aT : {p : Finset (Cube R) × Finset (Cube R) // p.1.Nonempty ∧ 2 ≤ p.1.card + p.2.card} → ℝ :=
    fun p => 2 * (Cq ^ p.1.1.card * θ ^ p.1.2.card * Real.exp (-κ' * (treeLen (p.1.1 ∪ p.1.2) : ℝ))) with haT
  have haT0 : ∀ p, 0 ≤ aT p := fun p => by rw [haT]; positivity
  have hR0 : 0 ≤ ∏ A ∈ rss b, aRes θ κ' A.1 := Finset.prod_nonneg fun A _ => aRes_nonneg hθ0 _
  have hT0 : 0 ≤ ∏ p ∈ tis b, aT p := Finset.prod_nonneg fun p _ => haT0 p
  have hD0 : 0 ≤ ∏ u ∈ dfs b, if E.P < |x u| then (1 : ℝ) else 0 := Finset.prod_nonneg fun u _ => by split_ifs <;> norm_num
  have hF0 : 0 ≤ ∏ c ∈ cps b, E.fc c x := Finset.prod_nonneg fun c _ => fc_nonneg E c x
  have hrhs : 0 ≤ ((∏ A ∈ rss b, aRes θ κ' A.1) * ∏ p ∈ tis b, aT p) * (∏ u ∈ dfs b, if E.P < |x u| then (1 : ℝ) else 0) *
      ∏ c ∈ cps b, E.fc c x := mul_nonneg (mul_nonneg (mul_nonneg hR0 hT0) hD0) hF0
  unfold Expo.phi
  rw [ite_eq_left hL, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Finset.abs_prod, Finset.abs_prod]
  simp only [chi_sub_one]
  by_cases hw : ∀ u ∈ lab (body b) \ lab (K.WW (cps b)), |x u| ≤ E.P
  swap
  · push Not at hw
    obtain ⟨u, hu, hu'⟩ := hw
    have h0 : ∏ u ∈ lab (body b) \ lab (K.WW (cps b)), |E.chi x u| = 0 := by
      refine Finset.prod_eq_zero hu ?_
      unfold Expo.chi
      rw [ite_eq_right (not_le.mpr hu'), abs_zero]
    rw [h0, mul_zero, zero_mul]
    exact hrhs
  have hchi : ∏ u ∈ lab (body b) \ lab (K.WW (cps b)), |E.chi x u| ≤ 1 := by
    refine Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun u _ => ?_
    rw [abs_of_nonneg (chi_01 E x u).1]
    exact (chi_01 E x u).2
  -- the residues
  have hr : |∏ A ∈ rss b, (Real.exp (-E.gR A.1 x) - 1)| ≤ ∏ A ∈ rss b, aRes θ κ' A.1 := by
    rw [Finset.abs_prod]
    refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun A hA => ?_
    have h1 := hres A.1 A.2 x fun u hu => hw u (Finset.mem_sdiff.mpr ⟨lab_mono (res_sub_body hA) hu, fun h => ?_⟩)
    · have h2 : θ ^ A.1.card * Real.exp (-κ' * (treeLen A.1 : ℝ)) ≤ 1 := by
        refine (mul_le_mul (pow_le_one₀ hθ0 hθ1) (Real.exp_le_one_iff.mpr ?_) (Real.exp_pos _).le zero_le_one).trans (le_of_eq (one_mul 1))
        have : (0 : ℝ) ≤ κ' * (treeLen A.1 : ℝ) := by positivity
        linarith
      have h3 := Real.abs_exp_sub_one_le (x := -E.gR A.1 x) (by rw [abs_neg]; exact h1.trans h2)
      rw [abs_neg] at h3
      unfold aRes
      linarith
    · exact Finset.disjoint_left.mp (hL.2.2.1 A hA) ((mem_lab _ _).mp hu) ((mem_lab _ _).mp h)
  -- the integral over the removed variables
  have hI : ‖∫ w : (∀ c : cps b, K.Om c), (∏ c : cps b, E.Phi c x (w c) * (Real.exp (-E.gS c x (w c)) : ℂ)) *
        ((∏ A ∈ rss b, (Real.exp (-E.gR A.1 x) - 1) : ℝ) : ℂ) *
        ((∏ p ∈ tis b, (Real.exp (-E.gT p.1.1 p.1.2 (K.hit (cps b) p.1.1) x (K.extw (cps b) w)) - 1) : ℝ) : ℂ)‖ ≤
      (∏ c ∈ cps b, E.fc c x) * (∏ A ∈ rss b, aRes θ κ' A.1) * ∏ p ∈ tis b, aT p := by
    have hint : Integrable fun w : (∀ c : cps b, K.Om c) => ∏ c : cps b, ‖E.Phi c x (w c)‖ * Real.exp (-E.gS c x (w c)) :=
      Integrable.fintype_prod_dep (f := fun (c : cps b) (w : K.Om c) => ‖E.Phi c x w‖ * Real.exp (-E.gS c x w)) fun c => fc_int E hc c x
    refine (norm_integral_le_of_norm_le ((hint.mul_const (∏ A ∈ rss b, aRes θ κ' A.1)).mul_const (∏ p ∈ tis b, aT p))
      (Filter.Eventually.of_forall fun w => ?_)).trans (le_of_eq ?_)
    · have h1 : ‖∏ c : cps b, E.Phi c x (w c) * (Real.exp (-E.gS c x (w c)) : ℂ)‖ =
          ∏ c : cps b, ‖E.Phi c x (w c)‖ * Real.exp (-E.gS c x (w c)) := by
        rw [norm_prod]
        refine Finset.prod_congr rfl fun c _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have hP0 : 0 ≤ ∏ c : cps b, ‖E.Phi c x (w c)‖ * Real.exp (-E.gS c x (w c)) :=
        Finset.prod_nonneg fun c _ => mul_nonneg (norm_nonneg _) (Real.exp_pos _).le
      rw [norm_mul, norm_mul, h1, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
      by_cases h0 : ∃ c : cps b, E.Phi c x (w c) = 0
      · obtain ⟨c, h0⟩ := h0
        have : ∏ c : cps b, ‖E.Phi c x (w c)‖ * Real.exp (-E.gS c x (w c)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ c) (by rw [h0, norm_zero, zero_mul])
        rw [this, zero_mul, zero_mul, zero_mul, zero_mul]
      · push Not at h0
        have ht : |∏ p ∈ tis b, (Real.exp (-E.gT p.1.1 p.1.2 (K.hit (cps b) p.1.1) x (K.extw (cps b) w)) - 1)| ≤ ∏ p ∈ tis b, aT p := by
          rw [Finset.abs_prod]
          refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun p hp => ?_
          have hT := hL.2.2.2.1 p hp
          have h1 := htie (cps b) p.1.1 p.1.2 hL.1 hT x (K.extw (cps b) w) (fun c hc => ?_)
            fun u hu => hw u (Finset.mem_sdiff.mpr ⟨lab_mono (tie_sub_body hp) (lab_mono Finset.subset_union_right hu), fun h => ?_⟩)
          · have h3 := Real.abs_exp_sub_one_le (x := -E.gT p.1.1 p.1.2 (K.hit (cps b) p.1.1) x (K.extw (cps b) w))
              (by rw [abs_neg]; exact h1.trans (hone p hp))
            rw [abs_neg] at h3
            rw [haT]
            linarith
          · unfold Comps.extw
            rw [dite_eq_left hc]
            exact h0 ⟨c, hc⟩
          · exact Finset.disjoint_left.mp hT.2.2.2.2 ((mem_lab _ _).mp hu) ((mem_lab _ _).mp h)
        exact mul_le_mul (mul_le_mul_of_nonneg_left hr hP0) ht (abs_nonneg _) (mul_nonneg hP0 hR0)
    · rw [integral_mul_const, integral_mul_const]
      congr 2
      rw [integral_fintype_prod_volume_eq_prod fun (c : cps b) (w : K.Om c) => ‖E.Phi c x w‖ * Real.exp (-E.gS c x w)]
      exact Finset.prod_coe_sort (cps b) fun c => E.fc c x
  calc _ ≤ (∏ u ∈ dfs b, if E.P < |x u| then (1 : ℝ) else 0) * 1 * ((∏ c ∈ cps b, E.fc c x) * (∏ A ∈ rss b, aRes θ κ' A.1) * ∏ p ∈ tis b, aT p) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hchi hD0) hI (norm_nonneg _) (mul_nonneg hD0 zero_le_one)
    _ = _ := by ring

end phifun

/-! ## 6. What the function reads, measurability, the rescaling, the price -/

section price

variable {R : ℕ} [NeZero R] {K : Comps R} {E : Expo K}

/-- the function of a set of pieces reads only the retained labels over its supports. -/
theorem phi_reads (b : Finset (Fin 2 ⊕ Piece K)) (x x' : A0Var R → ℝ)
    (h : ∀ u ∈ region (psupp K) b \ pins (prem K) b, x u = x' u) : E.phi b x = E.phi b x' := by
  unfold Expo.phi
  by_cases hL : Legal b
  swap
  · rw [ite_eq_right hL, ite_eq_right hL]
  rw [ite_eq_left hL, ite_eq_left hL]
  rw [pins_eq] at h
  set σ := cps b with hσ
  have hW : ∀ c ∈ σ, lab (K.W c) ⊆ lab (K.WW σ) := fun c hc => lab_mono (Finset.subset_biUnion_of_mem K.W hc)
  have hWb : lab (K.WW σ) ⊆ region (psupp K) b := (lab_mono (WW_sub_body b)).trans (body_sub b)
  have hc : ∀ c ∈ σ, ∀ u ∈ lab (K.W c) \ K.H c, x u = x' u := by
    intro c hc u hu
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hu
    exact h u (Finset.mem_sdiff.mpr ⟨hWb (hW c hc h1), fun h' => h2 (HH_of_W hL.1 hc h1 h')⟩)
  have ho : ∀ u ∈ region (psupp K) b, u ∉ lab (K.WW σ) → x u = x' u := fun u hu hu' =>
    h u (Finset.mem_sdiff.mpr ⟨hu, fun h' => hu' (HH_sub σ h')⟩)
  have hchi : ∀ u, x u = x' u → E.chi x u = E.chi x' u := fun u hu => by unfold Expo.chi; rw [hu]
  have h1 : ∏ u ∈ dfs b, (E.chi x u - 1) = ∏ u ∈ dfs b, (E.chi x' u - 1) := by
    refine Finset.prod_congr rfl fun u hu => ?_
    rw [hchi u (ho u (dfs_sub b hu) fun h' => hL.2.2.2.2 u hu (WW_sub_body b ((mem_lab _ _).mp h')))]
  have h2 : ∏ u ∈ lab (body b) \ lab (K.WW σ), E.chi x u = ∏ u ∈ lab (body b) \ lab (K.WW σ), E.chi x' u := by
    refine Finset.prod_congr rfl fun u hu => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hu
    exact hchi u (ho u (body_sub b h1) h2)
  have h3 : ∏ A ∈ rss b, (Real.exp (-E.gR A.1 x) - 1) = ∏ A ∈ rss b, (Real.exp (-E.gR A.1 x') - 1) := by
    refine Finset.prod_congr rfl fun A hA => ?_
    rw [E.gR_reads A.1 x x' fun u hu => ho u (body_sub b (lab_mono (res_sub_body hA) hu)) fun h' =>
      Finset.disjoint_left.mp (hL.2.2.1 A hA) ((mem_lab _ _).mp hu) ((mem_lab _ _).mp h')]
  have h4 : ∀ w : (∀ c : σ, K.Om c), ∏ c : σ, E.Phi c x (w c) * (Real.exp (-E.gS c x (w c)) : ℂ) =
      ∏ c : σ, E.Phi c x' (w c) * (Real.exp (-E.gS c x' (w c)) : ℂ) := by
    intro w
    refine Finset.prod_congr rfl fun c _ => ?_
    rw [E.Phi_reads c (w c) x x' (hc c c.2), E.gS_reads c (w c) x x' (hc c c.2)]
  have h5 : ∀ w : (∀ c : σ, K.Om c), ∏ p ∈ tis b, (Real.exp (-E.gT p.1.1 p.1.2 (K.hit σ p.1.1) x (K.extw σ w)) - 1) =
      ∏ p ∈ tis b, (Real.exp (-E.gT p.1.1 p.1.2 (K.hit σ p.1.1) x' (K.extw σ w)) - 1) := by
    intro w
    refine Finset.prod_congr rfl fun p hp => ?_
    have hT := hL.2.2.2.1 p hp
    rw [E.gT_reads p.1.1 p.1.2 (K.hit σ p.1.1) x x' (K.extw σ w) (K.extw σ w) (fun u hu => ?_) fun _ _ => rfl]
    obtain ⟨hu1, hu2⟩ := Finset.mem_sdiff.mp hu
    rcases Finset.mem_union.mp ((mem_lab _ _).mp hu1) with h' | h'
    · obtain ⟨c, hch, hcu⟩ := Finset.mem_biUnion.mp h'
      have hcσ := (Finset.mem_filter.mp hch).1
      exact hc c hcσ u (Finset.mem_sdiff.mpr ⟨(mem_lab _ _).mpr hcu, fun h'' => hu2 (Finset.mem_biUnion.mpr ⟨c, hch, h''⟩)⟩)
    · refine ho u (body_sub b ((mem_lab _ _).mpr (tie_sub_body hp (Finset.mem_union_right _ h')))) fun h'' => ?_
      exact Finset.disjoint_left.mp hT.2.2.2.2 h' ((mem_lab _ _).mp h'')
  rw [h1, h2, h3]
  simp only [h4, h5]

theorem chi_meas (u : A0Var R) : Measurable fun x : A0Var R → ℝ => E.chi x u := by
  unfold Expo.chi
  exact Measurable.ite (measurableSet_le (continuous_abs.measurable.comp (measurable_pi_apply u)) measurable_const) measurable_const measurable_const

theorem extw_meas (σ : Finset K.C) : Measurable (K.extw σ) := by
  refine measurable_pi_iff.mpr fun c => ?_
  unfold Comps.extw
  by_cases h : c ∈ σ
  · simp only [dite_eq_left h]
    exact measurable_pi_apply _
  · simp only [dite_eq_right h]
    exact measurable_const

theorem phi_meas (b : Finset (Fin 2 ⊕ Piece K)) : Measurable (E.phi b) := by
  unfold Expo.phi
  by_cases hL : Legal b
  swap
  · simp only [ite_eq_right hL]
    exact measurable_const
  simp only [ite_eq_left hL]
  refine Measurable.mul (Measurable.mul ?_ ?_) ?_
  · exact Complex.measurable_ofReal.comp (Finset.measurable_prod _ fun u _ => (chi_meas u).sub_const 1)
  · exact Complex.measurable_ofReal.comp (Finset.measurable_prod _ fun u _ => chi_meas u)
  have hj : Measurable fun p : (A0Var R → ℝ) × (∀ c : cps b, K.Om c) =>
      (∏ c : cps b, E.Phi c p.1 (p.2 c) * (Real.exp (-E.gS c p.1 (p.2 c)) : ℂ)) *
        ((∏ A ∈ rss b, (Real.exp (-E.gR A.1 p.1) - 1) : ℝ) : ℂ) *
        ((∏ q ∈ tis b, (Real.exp (-E.gT q.1.1 q.1.2 (K.hit (cps b) q.1.1) p.1 (K.extw (cps b) p.2)) - 1) : ℝ) : ℂ) := by
    refine Measurable.mul (Measurable.mul ?_ ?_) ?_
    · refine Finset.measurable_prod _ fun c _ => ?_
      have hp : Measurable fun p : (A0Var R → ℝ) × (∀ c : cps b, K.Om c) => (p.1, p.2 c) :=
        measurable_fst.prodMk ((measurable_pi_apply c).comp measurable_snd)
      exact ((E.Phi_meas c).comp hp).mul (Complex.measurable_ofReal.comp (Real.measurable_exp.comp ((E.gS_meas c).comp hp).neg))
    · refine Complex.measurable_ofReal.comp (Finset.measurable_prod _ fun A _ => ?_)
      exact (Real.measurable_exp.comp ((E.gR_meas A.1).comp measurable_fst).neg).sub_const 1
    · refine Complex.measurable_ofReal.comp (Finset.measurable_prod _ fun q _ => ?_)
      have hp : Measurable fun p : (A0Var R → ℝ) × (∀ c : cps b, K.Om c) => (p.1, K.extw (cps b) p.2) :=
        measurable_fst.prodMk ((extw_meas _).comp measurable_snd)
      exact (Real.measurable_exp.comp ((E.gT_meas q.1.1 q.1.2 (K.hit (cps b) q.1.1)).comp hp).neg).sub_const 1
  exact (hj.stronglyMeasurable.integral_prod_right').measurable

/-- the rescaling of the labels does not change the pinned mass. -/
theorem pinMass_rescale {Q : Matrix (A0Var R) (A0Var R) ℝ} (hQ : Q.PosDef) {s : ℝ} (hs : 0 < s) {lam : ℝ} (hl : 0 < lam)
    (W H : Finset (A0Var R)) (hHW : H ⊆ W) (g : (A0Var R → ℝ) → ℝ) :
    pinMass ((s ^ 2)⁻¹ • Q) W H lam (fun x => s ^ H.card * g (fun u => s⁻¹ * x u)) = pinMass Q W H lam g := by
  have hsn : s ≠ 0 := hs.ne'
  set S : Matrix W W ℝ := lam • (Q⁻¹.submatrix Subtype.val Subtype.val : Matrix W W ℝ) with hS
  have hSp : S.PosDef := (hQ.inv.submatrix Subtype.val_injective).smul hl
  have h1 : lam • ((((s ^ 2)⁻¹ • Q)⁻¹).submatrix Subtype.val Subtype.val : Matrix W W ℝ) = s ^ 2 • S := by
    rw [smul_inv' hQ (by positivity), inv_inv, hS, smul_comm]
    rfl
  have h2 : ∀ y : W → ℝ, PRF1P.pdens (s ^ 2 • S) y = (s ^ W.card)⁻¹ * PRF1P.pdens S (fun u => s⁻¹ * y u) := by
    intro y
    rw [pdens_smul hSp (by positivity)]
    unfold PRF1P.pdens
    rw [Real.sqrt_sq hs.le, Fintype.card_coe]
    have : (fun u => s⁻¹ * y u) ⬝ᵥ (S⁻¹ *ᵥ fun u => s⁻¹ * y u) = (s ^ 2)⁻¹ * (y ⬝ᵥ (S⁻¹ *ᵥ y)) := by
      have e : (fun u => s⁻¹ * y u) = s⁻¹ • y := rfl
      rw [e, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv, ← pow_two]
    rw [this]
    ring
  unfold pinMass PRF1P.pexp
  rw [h1]
  have h3 := Measure.integral_comp_inv_smul (volume : Measure (↥(W \ H) → ℝ))
    (fun x => PRF1P.pdens S (fun u : W => if h : u.1 ∈ W \ H then x ⟨u.1, h⟩ else 0) * g (PRF1P.ext (W \ H) x)) s
  rw [Module.finrank_fintype_fun_eq_card, abs_of_pos (pow_pos hs _), Fintype.card_coe, smul_eq_mul] at h3
  have hc : W.card = H.card + (W \ H).card := by
    rw [Finset.card_sdiff_of_subset hHW]
    have := Finset.card_le_card hHW
    omega
  have h4 : ∀ x : (↥(W \ H) → ℝ), PRF1P.pdens (s ^ 2 • S) (fun u : W => if h : u.1 ∈ W \ H then x ⟨u.1, h⟩ else 0) *
      (s ^ H.card * g (fun u => s⁻¹ * PRF1P.ext (W \ H) x u)) =
      (s ^ (W \ H).card)⁻¹ * (PRF1P.pdens S (fun u : W => if h : u.1 ∈ W \ H then (s⁻¹ • x) ⟨u.1, h⟩ else 0) * g (PRF1P.ext (W \ H) (s⁻¹ • x))) := by
    intro x
    have e1 : (fun u => s⁻¹ * PRF1P.ext (W \ H) x u) = PRF1P.ext (W \ H) (s⁻¹ • x) := by
      funext u
      unfold PRF1P.ext
      split_ifs with hu
      · rfl
      · exact mul_zero _
    have e2 : (fun u : W => s⁻¹ * (if h : u.1 ∈ W \ H then x ⟨u.1, h⟩ else 0)) =
        fun u : W => if h : u.1 ∈ W \ H then (s⁻¹ • x) ⟨u.1, h⟩ else 0 := by
      funext u
      split_ifs with hu
      · rfl
      · exact mul_zero _
    rw [h2, e1, e2, hc, pow_add]
    field_simp
  simp only [h4]
  rw [integral_const_mul, h3, inv_mul_cancel_left₀ (pow_ne_zero _ hsn)]

set_option maxHeartbeats 1600000 in
/-- **the price of a legal set of pieces** (Lemma 10.1 with Theorem C). -/
theorem price_legal (hE : E.Conv) {b : Finset (Fin 2 ⊕ Piece K)} (hL : Legal b) {μ θ κ' Cq r η lam : ℝ} {cm : Fin 2 → ℝ} {pc : K.C → ℝ}
    (hμ : 0 < μ) (hη : 0 < η) (hη2 : η ≤ 1 / 2) (hs : E.Hs.IsSymm) (hf : ∀ y : A0Var R → ℝ, μ * (y ⬝ᵥ y) ≤ y ⬝ᵥ (E.Hs *ᵥ y))
    (hP : 0 ≤ E.P) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hκ' : 0 ≤ κ') (hCq : 0 ≤ Cq)
    (hr : ∀ c c', K.sep c c' → ∀ z ∈ K.W c, ∀ y ∈ K.W c', r ≤ (dT z y : ℝ))
    (hres : ∀ A : Finset (Cube R), A.Nonempty → ∀ x, (∀ u ∈ lab A, |x u| ≤ E.P) → |E.gR A x| ≤ θ ^ A.card * Real.exp (-κ' * (treeLen A : ℝ)))
    (htie : ∀ σ q A, K.Sep σ → K.IsTie σ q A → ∀ x w, (∀ c ∈ σ, E.Phi c x (w c) ≠ 0) → (∀ u ∈ lab A, |x u| ≤ E.P) →
      |E.gT q A (K.hit σ q) x w| ≤ Cq ^ q.card * θ ^ A.card * Real.exp (-κ' * (treeLen (q ∪ A) : ℝ)))
    (hone : ∀ q A : Finset (Cube R), q.Nonempty → 2 ≤ q.card + A.card → Far r q A →
      Cq ^ q.card * θ ^ A.card * Real.exp (-κ' * (treeLen (q ∪ A) : ℝ)) ≤ 1)
    (hpc : pinMass E.Hs (lab (K.WW (cps b))) (K.HH (cps b)) (1 + 2 * η) (fun x => ∏ c ∈ cps b, E.fc c x) ≤
      ∏ c ∈ cps b, ((∏ i ∈ K.mark c, cm i) * pc c))
    (h1 : 1 ≤ lam) (h2 : lam ≤ 1 + η) :
    pinMass E.Hs (region (psupp K) b) (pins (prem K) b) lam (fun x => ‖E.phi b x‖) ≤
      (∏ i ∈ mks b, cm i) * ((∏ c ∈ cps b, pc c * (1 + 2 * η) ^ (2 * (K.W c).card)) * ((∏ A ∈ rss b, aRes θ κ' A.1) *
        ((∏ p ∈ tis b, aTie θ κ' Cq r p.1.1 p.1.2) * ∏ _u ∈ dfs b, Real.sqrt (1 + 2 * η) * Real.exp (-(μ * η / 6 * E.P ^ 2))))) := by
  have hQ : E.Hs.PosDef := PaperLean.posDef_of_floor hμ hs hf
  have hfar : ∀ p ∈ tis b, Far r p.1.1 p.1.2 := fun p hp => tie_far hL.1 (hL.2.2.2.1 p hp) hr
  have htp : ∏ p ∈ tis b, 2 * (Cq ^ p.1.1.card * θ ^ p.1.2.card * Real.exp (-κ' * (treeLen (p.1.1 ∪ p.1.2) : ℝ))) =
      ∏ p ∈ tis b, aTie θ κ' Cq r p.1.1 p.1.2 := by
    refine Finset.prod_congr rfl fun p hp => ?_
    unfold aTie
    rw [ite_eq_left (hfar p hp)]
  have hphi := phi_le hE hL hθ0 hθ1 hκ' hCq hres htie fun p hp => hone p.1.1 p.1.2 p.2.1 p.2.2 (hfar p hp)
  rw [htp] at hphi
  have hA0 : 0 ≤ (∏ A ∈ rss b, aRes θ κ' A.1) * ∏ p ∈ tis b, aTie θ κ' Cq r p.1.1 p.1.2 :=
    mul_nonneg (Finset.prod_nonneg fun A _ => aRes_nonneg hθ0 _) (Finset.prod_nonneg fun p _ => aTie_nonneg hθ0 hCq _ _)
  choose Bc hBc0 hBc using fun c => fc_bdd E hE c
  have hW := (lab_mono (WW_sub_body b)).trans (body_sub b)
  have hmain := gauss_main hQ hμ hη hη2 h1 h2 hf (region (psupp K) b) (lab (K.WW (cps b)) ∪ dfs b) (lab (K.WW (cps b))) (K.HH (cps b)) (dfs b)
    (Finset.union_subset hW (dfs_sub b)) Finset.subset_union_left (HH_sub _) Finset.subset_union_right E.P _ (∏ c ∈ cps b, Bc c) hP hA0
    (fun x => ‖E.phi b x‖) (fun x => ∏ c ∈ cps b, E.fc c x) (fun x => norm_nonneg _)
    (Finset.measurable_prod _ fun c _ => fc_meas E c) (fun x => Finset.prod_nonneg fun c _ => fc_nonneg E c x)
    (fun x => Finset.prod_le_prod₀ (fun c _ => fc_nonneg E c x) fun c _ => hBc c x)
    (fun x x' h => Finset.prod_congr rfl fun c hc => fc_reads E c x x' fun u hu =>
      h u (lab_mono (Finset.subset_biUnion_of_mem K.W hc) (Finset.mem_sdiff.mp hu).1)) hphi
  rw [pins_eq]
  refine (show pinMass E.Hs (region (psupp K) b) (K.HH (cps b)) lam (fun x => ‖E.phi b x‖) ≤ _ from hmain).trans ?_
  set X := (∏ A ∈ rss b, aRes θ κ' A.1) * ∏ p ∈ tis b, aTie θ κ' Cq r p.1.1 p.1.2 with hX
  set e := Real.exp (-(μ * η / 6 * E.P ^ 2)) with he
  set t := Real.sqrt (1 + 2 * η) with ht
  have ht1 : 1 ≤ t := Real.one_le_sqrt.mpr (by linarith)
  have ht2 : t ^ 2 = 1 + 2 * η := Real.sq_sqrt (by linarith)
  have hm0 : 0 ≤ pinMass E.Hs (lab (K.WW (cps b))) (K.HH (cps b)) (1 + 2 * η) (fun x => ∏ c ∈ cps b, E.fc c x) := by
    unfold pinMass PRF1P.pexp
    refine integral_nonneg fun x => mul_nonneg (PRF1P.pdens_nonneg_P1AS5 _ ((hQ.inv.submatrix Subtype.val_injective).smul (by linarith)) _)
      (Finset.prod_nonneg fun c _ => fc_nonneg E c _)
  have hcard : (lab (K.WW (cps b)) ∪ dfs b).card ≤ ∑ c ∈ cps b, 4 * (K.W c).card + (dfs b).card := by
    refine (Finset.card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
    rw [← Finset.mul_sum]
    exact (lab_card _).trans (Nat.mul_le_mul_left 4 WW_card)
  have hpow : t ^ (lab (K.WW (cps b)) ∪ dfs b).card ≤ (∏ c ∈ cps b, (1 + 2 * η) ^ (2 * (K.W c).card)) * t ^ (dfs b).card := by
    refine (pow_le_pow_right₀ ht1 hcard).trans (le_of_eq ?_)
    rw [pow_add, ← Finset.prod_pow_eq_pow_sum]
    congr 1
    refine Finset.prod_congr rfl fun c _ => ?_
    rw [← ht2, ← pow_mul]
    congr 1
    ring
  calc X * e ^ (dfs b).card * t ^ (lab (K.WW (cps b)) ∪ dfs b).card *
        pinMass E.Hs (lab (K.WW (cps b))) (K.HH (cps b)) (1 + 2 * η) (fun x => ∏ c ∈ cps b, E.fc c x)
      ≤ X * e ^ (dfs b).card * ((∏ c ∈ cps b, (1 + 2 * η) ^ (2 * (K.W c).card)) * t ^ (dfs b).card) *
          ∏ c ∈ cps b, ((∏ i ∈ K.mark c, cm i) * pc c) := by
        have he0 : 0 < e := Real.exp_pos _
        have hη' : 0 ≤ 1 + 2 * η := by linarith
        refine mul_le_mul (mul_le_mul_of_nonneg_left hpow (by positivity)) hpc hm0 ?_
        have : 0 ≤ ∏ c ∈ cps b, (1 + 2 * η) ^ (2 * (K.W c).card) := Finset.prod_nonneg fun c _ => pow_nonneg hη' _
        positivity
    _ = _ := by
        rw [prod_marks hL cm, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, mul_pow t e, hX]
        ring

end price

/-! ## 7. The choice of `τ` and the end -/

section final

/-- the prices of the pieces. -/
def aPc {R : ℕ} [NeZero R] {K : Comps R} (θ κ' Cq r η ζ P : ℝ) (pc : K.C → ℝ) : Piece K → ℝ
  | Sum.inl c => pc c * (1 + 2 * η) ^ (2 * (K.W c).card)
  | Sum.inr (Sum.inl A) => aRes θ κ' A.1
  | Sum.inr (Sum.inr (Sum.inl p)) => aTie θ κ' Cq r p.1.1 p.1.2
  | Sum.inr (Sum.inr (Sum.inr _)) => Real.sqrt (1 + 2 * η) * Real.exp (-(ζ * P ^ 2))

/-- the lengths of the pieces. -/
def lPc {R : ℕ} [NeZero R] {K : Comps R} (len : K.C → ℕ) : Piece K → ℕ
  | Sum.inl c => len c
  | Sum.inr (Sum.inl A) => treeLen A.1
  | Sum.inr (Sum.inr (Sum.inl p)) => treeLen (p.1.1 ∪ p.1.2)
  | Sum.inr (Sum.inr (Sum.inr _)) => 0

theorem exp_neg_le {x : ℝ} (hx : 0 < x) : Real.exp (-x) ≤ x⁻¹ := by
  rw [Real.exp_neg]
  exact inv_anti₀ hx (by have := Real.add_one_le_exp x; linarith)

/-- the choice of `τ`. -/
theorem exists_tau {κ' Cq κ₀ ε C ζ : ℝ} (hκ' : 0 < κ') (hCq : 1 ≤ Cq) (hε : 0 < ε) (hC : 0 < C) (hζ : 0 < ζ) :
    ∃ δ τ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 2 * δ * C ≤ 1 / 2 ∧ 8 * δ ≤ ε / 4 ∧ 0 < τ ∧ τ ≤ 1 ∧ τ ≤ ε / 4 ∧
      τ * Real.exp κ₀ ≤ δ * (δ / (Cq * Real.exp κ₀)) ∧ Cq * Real.exp κ₀ * Real.exp (-(κ' * (1 / τ) / 16)) ≤ δ ∧
      ∀ P, 1 / τ ≤ P → 8 * Real.exp (-(ζ * P ^ 2)) * Real.exp κ₀ ≤ ε / 4 := by
  set M := Cq * Real.exp κ₀ with hM
  have hE : 0 < Real.exp κ₀ := Real.exp_pos _
  have hM0 : 0 < M := by positivity
  set δ := min 1 (min (1 / (4 * C)) (ε / 32)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ2 : δ ≤ 1 / (4 * C) := (min_le_right _ _).trans (min_le_left _ _)
  have hδ3 : δ ≤ ε / 32 := (min_le_right _ _).trans (min_le_right _ _)
  set τ := min 1 (min (ε / 4) (min (δ * (δ / M) / Real.exp κ₀) (min (κ' * δ / (16 * M)) (ζ * ε / (32 * Real.exp κ₀))))) with hτ
  have hτ0 : 0 < τ := by positivity
  have t1 : τ ≤ 1 := min_le_left _ _
  have t2 : τ ≤ ε / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have t3 : τ ≤ δ * (δ / M) / Real.exp κ₀ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have t4 : τ ≤ κ' * δ / (16 * M) := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have t5 : τ ≤ ζ * ε / (32 * Real.exp κ₀) := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  clear_value δ τ
  refine ⟨δ, τ, hδ0, hδ1, ?_, by linarith, hτ0, t1, t2, ?_, ?_, fun P hP => ?_⟩
  · rw [le_div_iff₀ (by positivity)] at hδ2
    linarith
  · rwa [le_div_iff₀ hE] at t3
  · have h1 := exp_neg_le (x := κ' * (1 / τ) / 16) (by positivity)
    calc M * Real.exp (-(κ' * (1 / τ) / 16)) ≤ M * (κ' * (1 / τ) / 16)⁻¹ := mul_le_mul_of_nonneg_left h1 hM0.le
      _ = τ * (16 * M) / κ' := by field_simp
      _ ≤ δ := by
        rw [div_le_iff₀ hκ']
        rw [le_div_iff₀ (by positivity)] at t4
        linarith
  · have hr : 1 ≤ 1 / τ := by rw [le_div_iff₀ hτ0]; linarith
    have hP2 : 1 / τ ≤ P ^ 2 := by nlinarith
    have h1 : Real.exp (-(ζ * P ^ 2)) ≤ (ζ * (1 / τ))⁻¹ :=
      (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hP2 hζ.le))).trans (exp_neg_le (by positivity))
    calc 8 * Real.exp (-(ζ * P ^ 2)) * Real.exp κ₀ ≤ 8 * (ζ * (1 / τ))⁻¹ * Real.exp κ₀ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num)) hE.le
      _ = τ * (8 * Real.exp κ₀) / ζ := by field_simp
      _ ≤ ε / 4 := by
        rw [div_le_iff₀ hζ]
        rw [le_div_iff₀ (by positivity)] at t5
        linarith

/-- the sum of the prices at a cube. -/
theorem sums_le {R : ℕ} [NeZero R] {K : Comps R} {θ κ' κ₀ δ Cq r C η ζ P ε : ℝ} {pc : K.C → ℝ} {len : K.C → ℕ}
    (hθ : 0 ≤ θ) (hκ₀ : 0 ≤ κ₀) (hκ : κ₀ ≤ κ' / 16) (hκ' : 0 < κ') (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hCq : 1 ≤ Cq)
    (hr : 0 ≤ r) (h1 : θ * Real.exp κ₀ ≤ δ * (δ / (Cq * Real.exp κ₀))) (h2 : Cq * Real.exp κ₀ * Real.exp (-(κ' * r / 16)) ≤ δ)
    (hC : ∀ x : Cube R, ∑ y, Real.exp (-(κ' / 4) * (dT x y : ℝ)) ≤ C) (hδC : 2 * δ * C ≤ 1 / 2) (hδε : 8 * δ ≤ ε / 4)
    (hη : 0 < η) (hη2 : η ≤ 1 / 2) (hdef : 8 * Real.exp (-(ζ * P ^ 2)) * Real.exp κ₀ ≤ ε / 4) (z : Cube R)
    (hcomp : ∑ c with z ∈ K.S c, pc c * (1 + 2 * η) ^ (2 * (K.W c).card) * Real.exp (κ₀ * (((K.S c).card : ℝ) + (len c : ℝ))) ≤ ε / 4) :
    ∑ x with z ∈ psupp K (Sum.inr x), aPc θ κ' Cq r η ζ P pc x *
      Real.exp (κ₀ * (((psupp K (Sum.inr x)).card : ℝ) + (lPc len x : ℝ))) ≤ ε := by
  have hCE : 1 ≤ Cq * Real.exp κ₀ := one_le_mul_of_one_le_of_one_le hCq (Real.one_le_exp hκ₀)
  have hg : δ / (Cq * Real.exp κ₀) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have h1' : θ * Real.exp κ₀ ≤ δ := h1.trans (mul_le_of_le_one_right hδ0.le hg)
  have hC0 : 0 ≤ C := (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans (hC z)
  have hδC' : δ * C ≤ 1 / 2 := by have := mul_nonneg hδ0.le hC0; linarith
  rw [Finset.sum_filter, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  have a1 : ∑ c : K.C, (if z ∈ psupp K (Sum.inr (Sum.inl c)) then aPc θ κ' Cq r η ζ P pc (Sum.inl c) *
      Real.exp (κ₀ * (((psupp K (Sum.inr (Sum.inl c))).card : ℝ) + (lPc len (Sum.inl c) : ℝ))) else 0) ≤ ε / 4 := by
    rw [← Finset.sum_filter]
    exact hcomp
  have a2 : ∑ A : {A : Finset (Cube R) // A.Nonempty}, (if z ∈ psupp K (Sum.inr (Sum.inr (Sum.inl A))) then
      aPc θ κ' Cq r η ζ P pc (Sum.inr (Sum.inl A)) *
      Real.exp (κ₀ * (((psupp K (Sum.inr (Sum.inr (Sum.inl A)))).card : ℝ) + (lPc len (Sum.inr (Sum.inl A)) : ℝ))) else 0) ≤ ε / 4 := by
    have e := Finset.sum_subtype (F := inferInstance) (univ.filter fun A : Finset (Cube R) => A.Nonempty) (p := fun A => A.Nonempty) (fun A => by simp)
      (fun A => if z ∈ A then aRes θ κ' A * Real.exp (κ₀ * ((A.card : ℝ) + (treeLen A : ℝ))) else 0)
    refine (le_of_eq e.symm).trans ?_
    rw [← Finset.sum_filter, Finset.filter_filter]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (fun A hA => ?_) fun A _ _ => ?_).trans
      ((res_sum hθ hκ hκ' h1' hC hδC' z).trans (by linarith))
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hA).2.2⟩
    · exact mul_nonneg (aRes_nonneg hθ _) (Real.exp_pos _).le
  have a3 : ∑ p : {p : Finset (Cube R) × Finset (Cube R) // p.1.Nonempty ∧ 2 ≤ p.1.card + p.2.card},
      (if z ∈ psupp K (Sum.inr (Sum.inr (Sum.inr (Sum.inl p)))) then
      aPc θ κ' Cq r η ζ P pc (Sum.inr (Sum.inr (Sum.inl p))) *
      Real.exp (κ₀ * (((psupp K (Sum.inr (Sum.inr (Sum.inr (Sum.inl p))))).card : ℝ) + (lPc len (Sum.inr (Sum.inr (Sum.inl p))) : ℝ))) else 0) ≤
      ε / 4 := by
    have e := Finset.sum_subtype (F := inferInstance) (univ.filter fun p : Finset (Cube R) × Finset (Cube R) => p.1.Nonempty ∧ 2 ≤ p.1.card + p.2.card)
      (p := fun p => p.1.Nonempty ∧ 2 ≤ p.1.card + p.2.card) (fun p => by simp)
      (fun p => if z ∈ p.1 ∪ p.2 then aTie θ κ' Cq r p.1 p.2 * Real.exp (κ₀ * (((p.1 ∪ p.2).card : ℝ) + (treeLen (p.1 ∪ p.2) : ℝ))) else 0)
    refine (le_of_eq e.symm).trans ?_
    rw [← Finset.sum_filter, Finset.filter_filter]
    exact (tie_sum hθ hκ₀ hκ hκ' hδ0 hδ1 hCq hr h1 h2 hC hδC z).trans hδε
  have a4 : ∑ u : A0Var R, (if z ∈ psupp K (Sum.inr (Sum.inr (Sum.inr (Sum.inr u)))) then
      aPc θ κ' Cq r η ζ P pc (Sum.inr (Sum.inr (Sum.inr u))) *
      Real.exp (κ₀ * (((psupp K (Sum.inr (Sum.inr (Sum.inr (Sum.inr u))))).card : ℝ) + (lPc len (Sum.inr (Sum.inr (Sum.inr u))) : ℝ))) else 0) ≤
      ε / 4 := by
    have e : ∀ u : A0Var R, (if z ∈ psupp K (Sum.inr (Sum.inr (Sum.inr (Sum.inr u)))) then
      aPc θ κ' Cq r η ζ P pc (Sum.inr (Sum.inr (Sum.inr u))) *
      Real.exp (κ₀ * (((psupp K (Sum.inr (Sum.inr (Sum.inr (Sum.inr u))))).card : ℝ) + (lPc len (Sum.inr (Sum.inr (Sum.inr u))) : ℝ))) else 0) =
        if u ∈ lab {z} then Real.sqrt (1 + 2 * η) * Real.exp (-(ζ * P ^ 2)) * Real.exp κ₀ else 0 := by
      intro u
      have h : z ∈ psupp K (Sum.inr (Sum.inr (Sum.inr (Sum.inr u)))) ↔ u ∈ lab {z} := by
        rw [mem_lab]
        show z ∈ ({own u} : Finset (Cube R)) ↔ _
        rw [Finset.mem_singleton, Finset.mem_singleton]
        exact eq_comm
      by_cases h' : u ∈ lab {z}
      · rw [ite_eq_left h', ite_eq_left (h.mpr h')]
        show Real.sqrt (1 + 2 * η) * Real.exp (-(ζ * P ^ 2)) * Real.exp (κ₀ * (((({own u} : Finset (Cube R)).card : ℕ) : ℝ) + ((0 : ℕ) : ℝ))) = _
        rw [Finset.card_singleton]
        congr 2
        push_cast
        ring
      · rw [ite_eq_right h', ite_eq_right fun h'' => h' (h.mp h'')]
    rw [Finset.sum_congr rfl fun u _ => e u, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hcard : ((univ.filter fun u => u ∈ lab {z}).card : ℝ) ≤ 4 := by
      have := lab_card ({z} : Finset (Cube R))
      rw [Finset.card_singleton] at this
      have h' : (univ.filter fun u => u ∈ lab {z}) = lab {z} := by ext u; simp
      rw [h']
      exact_mod_cast this
    have hsq : Real.sqrt (1 + 2 * η) ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]
      linarith
    have hpos : 0 ≤ Real.exp (-(ζ * P ^ 2)) * Real.exp κ₀ := by positivity
    calc ((univ.filter fun u => u ∈ lab {z}).card : ℝ) * (Real.sqrt (1 + 2 * η) * Real.exp (-(ζ * P ^ 2)) * Real.exp κ₀)
        ≤ 4 * (2 * Real.exp (-(ζ * P ^ 2)) * Real.exp κ₀) := by
          refine mul_le_mul hcard ?_ (by positivity) (by norm_num)
          rw [mul_assoc, mul_assoc]
          exact mul_le_mul_of_nonneg_right hsq hpos
      _ = 8 * Real.exp (-(ζ * P ^ 2)) * Real.exp κ₀ := by ring
      _ ≤ ε / 4 := hdef
  linarith

set_option maxHeartbeats 1600000 in
/-- **Section 10**, the proof. -/
theorem main : GoodOfBounds := by
  intro μ Λ Kd ν κ' Cq κ₀ η ε hμ hμΛ hΛ hν hκ' hCq hκ₀ hκ hη hη2 hε D
  obtain ⟨C, hC0, hC⟩ := lattice_sum (κ := κ' / 4) (by positivity)
  have hζ : 0 < μ * η / 6 := by positivity
  obtain ⟨δ, τ, hδ0, hδ1, hδC, hδε, hτ0, hτ1, hτε, hτ2, hτ3, hτ4⟩ := exists_tau (κ₀ := κ₀) hκ' hCq hε hC0 hζ
  refine ⟨τ, hτ0, fun R _ K E cm hE hB => ?_⟩
  obtain ⟨θ, hθ0, hθτ, hres, htie⟩ := hB.small
  obtain ⟨pc, len, hpc0, hpc, hgr, hsum⟩ := hB.comps
  have hΛ0 : 0 < Λ := by linarith
  have hr0 : 0 ≤ 1 / τ := by positivity
  have hP0 : 0 ≤ E.P := hr0.trans hB.P_large
  have hQ : E.Hs.PosDef := PaperLean.posDef_of_floor hμ hB.symm hB.floor
  have hθ1 : θ ≤ 1 := hθτ.trans hτ1
  have hθ2 : θ * Real.exp κ₀ ≤ δ * (δ / (Cq * Real.exp κ₀)) := (mul_le_mul_of_nonneg_right hθτ (Real.exp_pos _).le).trans hτ2
  have hCq0 : 0 ≤ Cq := by linarith
  have hη' : 0 ≤ 1 + 2 * η := by linarith
  have hone : ∀ q A : Finset (Cube R), q.Nonempty → 2 ≤ q.card + A.card → Far (1 / τ) q A →
      Cq ^ q.card * θ ^ A.card * Real.exp (-κ' * (treeLen (q ∪ A) : ℝ)) ≤ 1 := by
    intro q A hq hqA hF
    have h := tie_one hθ0 hκ₀.le hκ hκ' hδ0 hδ1 hCq hr0 hθ2 hτ3 q A hq hqA hF
    have h1 : 1 ≤ Real.exp (κ₀ * (((q ∪ A).card : ℝ) + (treeLen (q ∪ A) : ℝ))) := Real.one_le_exp (by positivity)
    have h2 : δ ^ (q ∪ A).card * Real.exp (-(2 * (κ' / 4)) * (treeLen (q ∪ A) : ℝ)) ≤ 1 * 1 := by
      refine mul_le_mul (pow_le_one₀ hδ0.le hδ1) (Real.exp_le_one_iff.mpr ?_) (Real.exp_pos _).le zero_le_one
      have : (0 : ℝ) ≤ 2 * (κ' / 4) * (treeLen (q ∪ A) : ℝ) := by positivity
      linarith
    have h3 : 0 ≤ Cq ^ q.card * θ ^ A.card * Real.exp (-κ' * (treeLen (q ∪ A) : ℝ)) := by positivity
    have h4 := le_mul_of_one_le_right h3 h1
    linarith
  have ha0 : ∀ x, 0 ≤ aPc θ κ' Cq (1 / τ) η (μ * η / 6) E.P pc x := by
    intro x
    match x with
    | Sum.inl c => exact mul_nonneg (hpc0 c) (pow_nonneg hη' _)
    | Sum.inr (Sum.inl A) => exact aRes_nonneg hθ0 _
    | Sum.inr (Sum.inr (Sum.inl p)) => exact aTie_nonneg hθ0 hCq0 _ _
    | Sum.inr (Sum.inr (Sum.inr u)) => exact mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le
  have hinv : (Λ⁻¹ • E.Hs)⁻¹ = Λ • E.Hs⁻¹ := by rw [smul_inv' hQ (inv_pos.mpr hΛ0), inv_inv]
  have hq : ∀ y : A0Var R → ℝ, y ⬝ᵥ ((Λ⁻¹ • E.Hs) *ᵥ y) = Λ⁻¹ * (y ⬝ᵥ (E.Hs *ᵥ y)) := fun y => by
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  refine ⟨aPc θ κ' Cq (1 / τ) η (μ * η / 6) E.P pc, lPc len, ?_⟩
  constructor
  · show (Λ⁻¹ • E.Hs)ᵀ = Λ⁻¹ • E.Hs
    rw [Matrix.transpose_smul, hB.symm.eq]
  · intro y
    rw [hq, div_mul_eq_mul_div, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (hB.floor y) (inv_pos.mpr hΛ0).le
  · intro y
    rw [hq, inv_mul_le_iff₀ hΛ0]
    exact hB.ceil y
  · intro u v
    rw [hinv, Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hΛ0, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hB.decay u v) hΛ0.le
  · exact psupp_nonempty K
  · exact fun i j h => K.box_disj i j h
  · exact prem_sub K
  · intro b x x' h
    unfold Expo.phiR
    rw [phi_reads b _ (fun u => (Real.sqrt Λ)⁻¹ * x' u) fun u hu => by rw [h u hu]]
  · intro b
    unfold Expo.phiR
    refine Measurable.const_mul ((phi_meas b).comp (measurable_pi_iff.mpr fun u => (measurable_pi_apply u).const_mul _)) _
  · intro b
    by_cases hL : Legal b
    · choose Bc hBc0 hBc using fun c => fc_bdd E hE c
      have hphi := phi_le hE hL hθ0 hθ1 hκ'.le hCq0 hres htie fun p hp =>
        hone p.1.1 p.1.2 p.2.1 p.2.2 (tie_far hL.1 (hL.2.2.2.1 p hp) hB.sep_far)
      refine ⟨Real.sqrt Λ ^ (pins (prem K) b).card * (((∏ A ∈ rss b, aRes θ κ' A.1) *
        ∏ p ∈ tis b, 2 * (Cq ^ p.1.1.card * θ ^ p.1.2.card * Real.exp (-κ' * (treeLen (p.1.1 ∪ p.1.2) : ℝ)))) * 1 * ∏ c ∈ cps b, Bc c), fun x => ?_⟩
      unfold Expo.phiR
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (Real.sqrt_nonneg _) _)]
      refine mul_le_mul_of_nonneg_left ((hphi _).trans ?_) (pow_nonneg (Real.sqrt_nonneg _) _)
      have hA0 : 0 ≤ (∏ A ∈ rss b, aRes θ κ' A.1) *
          ∏ p ∈ tis b, 2 * (Cq ^ p.1.1.card * θ ^ p.1.2.card * Real.exp (-κ' * (treeLen (p.1.1 ∪ p.1.2) : ℝ))) :=
        mul_nonneg (Finset.prod_nonneg fun A _ => aRes_nonneg hθ0 _) (Finset.prod_nonneg fun p _ => by positivity)
      refine mul_le_mul (mul_le_mul_of_nonneg_left (Finset.prod_le_one₀ (fun _ _ => by split_ifs <;> norm_num) fun _ _ => by split_ifs <;> norm_num) hA0)
        (Finset.prod_le_prod₀ (fun c _ => fc_nonneg E c _) fun c _ => hBc c _) (Finset.prod_nonneg fun c _ => fc_nonneg E c _) (by rw [mul_one]; exact hA0)
    · refine ⟨0, fun x => ?_⟩
      unfold Expo.phiR Expo.phi
      rw [ite_eq_right hL, mul_zero, norm_zero]
  · exact hB.cm_nonneg
  · exact ha0
  · intro X b _ lam h1 h2
    have hs2 : Λ⁻¹ = (Real.sqrt Λ ^ 2)⁻¹ := by rw [Real.sq_sqrt hΛ0.le]
    have hHW : pins (prem K) b ⊆ region (psupp K) b := by
      rw [pins_eq]
      exact (HH_sub _).trans ((lab_mono (WW_sub_body b)).trans (body_sub b))
    have hnorm : (fun x => ‖E.phiR Λ b x‖) = fun x => Real.sqrt Λ ^ (pins (prem K) b).card * (fun y => ‖E.phi b y‖) fun u => (Real.sqrt Λ)⁻¹ * x u := by
      funext x
      unfold Expo.phiR
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (Real.sqrt_nonneg _) _)]
    rw [hnorm, hs2]
    refine (le_of_eq (pinMass_rescale hQ (Real.sqrt_pos.mpr hΛ0) (lt_of_lt_of_le one_pos h1) _ _ hHW fun y => ‖E.phi b y‖)).trans ?_
    by_cases hL : Legal b
    · refine (price_legal hE hL hμ hη hη2 hB.symm hB.floor hP0 hθ0 hθ1 hκ'.le hCq0 hB.sep_far hres htie hone
        (hpc (cps b) hL.1 (1 + 2 * η) (by linarith) le_rfl) h1 h2).trans (le_of_eq ?_)
      rw [prod_pieces b (wt cm (aPc θ κ' Cq (1 / τ) η (μ * η / 6) E.P pc))]
      rfl
    · have h0 : pinMass E.Hs (region (psupp K) b) (pins (prem K) b) lam (fun y => ‖E.phi b y‖) = 0 := by
        unfold pinMass PRF1P.pexp Expo.phi
        simp only [ite_eq_right hL, norm_zero, mul_zero, integral_zero]
      rw [h0]
      refine Finset.prod_nonneg fun p _ => ?_
      match p with
      | Sum.inl i => exact hB.cm_nonneg i
      | Sum.inr x => exact ha0 x
  · intro x
    match x with
    | Sum.inl c => exact hgr c
    | Sum.inr (Sum.inl A) =>
      obtain ⟨G, h1, h2⟩ := treeLen_graph A.1
      exact ⟨G, h1.le, h2⟩
    | Sum.inr (Sum.inr (Sum.inl p)) =>
      obtain ⟨G, h1, h2⟩ := treeLen_graph (p.1.1 ∪ p.1.2)
      exact ⟨G, h1.le, h2⟩
    | Sum.inr (Sum.inr (Sum.inr u)) =>
      refine ⟨∅, Nat.zero_le _, fun z hz y hy => ?_⟩
      have hz' : z = own u := Finset.mem_singleton.mp hz
      have hy' : y = own u := Finset.mem_singleton.mp hy
      rw [hz', hy']
  · intro z
    exact sums_le hθ0 hκ₀.le hκ hκ' hδ0 hδ1 hCq hr0 hθ2 hτ3 (hC R) hδC hδε hη hη2 (hτ4 E.P hB.P_large) z ((hsum z).trans hτε)

end final

end

end Sec8

/-- **Section 10**: the bounds of Lemma 8.1, Lemma 8.2 and Theorem C make the pieces of 7.2 a gas in the sense of `ShipGas.Good`. -/
theorem goodOfBounds : GoodOfBounds := Sec8.main

end PaperLean

#print axioms PaperLean.goodOfBounds
