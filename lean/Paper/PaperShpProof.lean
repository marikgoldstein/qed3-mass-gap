import PaperShp
import PaperMinProof

/-!
# Sums over connected sets of data: proofs of `ClusterSum` and `ShapeSum`

`ClusterSum` : exploration. For a set `A` of roots and a set `S` of free data let `F A S` be the sum of `∏ a` over the subsets `Y` of `S` whose elements are all connected with `A` inside `Y ∪ A`. Take a root `x` : the elements of `Y` that are linked with `x` become roots, the other ones lose their links with `x`. So `F A S ≤ exp (∑ x ∈ A, v x)` by induction.
-/

set_option autoImplicit false

open Finset
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

namespace ShP

theorem sum_inj {α β : Type} {s : Finset α} {t : Finset β} (i : α → β) {f : β → ℝ} (hf : ∀ y ∈ t, 0 ≤ f y) (hi : ∀ x ∈ s, i x ∈ t) (hj : ∀ x ∈ s, ∀ x' ∈ s, i x = i x' → x = x') : ∑ x ∈ s, f (i x) ≤ ∑ y ∈ t, f y := by
  rw [← sum_image (f := f) (g := i) (s := s) fun x hx x' hx' h => hj x hx x' hx' h]
  exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.2 hi) fun y hy _ => hf y hy

section Cluster

variable {D : Type} (lk : D → D → Prop)

/-- every element of `Y` is connected with a root by a path inside `Y`. -/
def Reach (A Y : Finset D) : Prop := ∀ y ∈ Y, ∃ z ∈ A, Relation.ReflTransGen (fun u w => u ∈ Y ∧ (w ∈ Y ∨ w ∈ A) ∧ lk u w) y z

def FF (a : D → ℝ) (A S : Finset D) : ℝ := ∑ Y ∈ S.powerset.filter (Reach lk A), ∏ y ∈ Y, a y

theorem reach_step {A Y : Finset D} (hAY : Disjoint A Y) {x : D} (h : Reach lk A Y) :
    Reach lk (A.erase x ∪ Y.filter (fun y => lk y x)) (Y.filter fun y => ¬ lk y x) := by
  intro y hy
  obtain ⟨z, hz, hp⟩ := h y (mem_filter.1 hy).1
  have key : ∀ u, Relation.ReflTransGen (fun u w => u ∈ Y ∧ (w ∈ Y ∨ w ∈ A) ∧ lk u w) u z → u ∈ Y.filter (fun y => ¬ lk y x) →
      ∃ z' ∈ A.erase x ∪ Y.filter (fun y => lk y x), Relation.ReflTransGen (fun u w => u ∈ Y.filter (fun y => ¬ lk y x) ∧ (w ∈ Y.filter (fun y => ¬ lk y x) ∨ w ∈ A.erase x ∪ Y.filter (fun y => lk y x)) ∧ lk u w) u z' := by
    intro u hu
    induction hu using Relation.ReflTransGen.head_induction_on with
    | refl => intro hu; exact absurd (mem_filter.1 hu).1 (Finset.disjoint_left.1 hAY hz)
    | @head u w huw hwz ih =>
      intro hu
      obtain ⟨huY, hw, hl⟩ := huw
      have hux := (mem_filter.1 hu).2
      by_cases hwA : w ∈ A
      · have hwx : w ≠ x := fun h => hux (h ▸ hl)
        have hw' : w ∈ A.erase x ∪ Y.filter (fun y => lk y x) := mem_union_left _ (mem_erase.2 ⟨hwx, hwA⟩)
        exact ⟨w, hw', Relation.ReflTransGen.single ⟨hu, Or.inr hw', hl⟩⟩
      · have hwY : w ∈ Y := hw.resolve_right hwA
        by_cases hwl : lk w x
        · have hw' : w ∈ A.erase x ∪ Y.filter (fun y => lk y x) := mem_union_right _ (mem_filter.2 ⟨hwY, hwl⟩)
          exact ⟨w, hw', Relation.ReflTransGen.single ⟨hu, Or.inr hw', hl⟩⟩
        · have hw' : w ∈ Y.filter (fun y => ¬ lk y x) := mem_filter.2 ⟨hwY, hwl⟩
          obtain ⟨z', hz', hp'⟩ := ih hw'
          exact ⟨z', hz', Relation.ReflTransGen.head ⟨hu, Or.inl hw', hl⟩ hp'⟩
  exact key y hp hy

theorem FF_step {a : D → ℝ} (ha : ∀ x, 0 ≤ a x) {A S : Finset D} (hAS : Disjoint A S) {x : D} (_hx : x ∈ A) :
    FF lk a A S ≤ ∑ Z ∈ (S.filter fun y => lk y x).powerset, (∏ y ∈ Z, a y) * FF lk a (A.erase x ∪ Z) (S.filter fun y => ¬ lk y x) := by
  unfold FF
  simp only [mul_sum]
  rw [sum_sigma']
  refine le_trans (le_of_eq (sum_congr rfl fun Y _ => ?_)) (sum_inj (s := S.powerset.filter (Reach lk A)) (fun Y => (⟨Y.filter (fun y => lk y x), Y.filter fun y => ¬ lk y x⟩ : (_ : Finset D) × Finset D))
    (f := fun p => (∏ y ∈ p.1, a y) * ∏ y ∈ p.2, a y) ?_ ?_ ?_)
  · exact (prod_filter_mul_prod_filter_not Y _ _).symm
  · intro p _
    exact mul_nonneg (prod_nonneg fun y _ => ha y) (prod_nonneg fun y _ => ha y)
  · intro Y hY
    obtain ⟨hYS, hR⟩ := mem_filter.1 hY
    rw [mem_powerset] at hYS
    refine mem_sigma.2 ⟨mem_powerset.2 (filter_subset_filter _ hYS), mem_filter.2 ⟨mem_powerset.2 (filter_subset_filter _ hYS), ?_⟩⟩
    exact reach_step lk (hAS.mono_right hYS) hR
  · intro Y _ Y' _ h
    simp only [Sigma.mk.injEq, heq_eq_eq] at h
    rw [← filter_union_filter_not_eq (fun y => lk y x) Y, ← filter_union_filter_not_eq (fun y => lk y x) Y', h.1, h.2]

theorem FF_le {a v : D → ℝ} (ha : ∀ x, 0 ≤ a x) (hs : ∀ x (S : Finset D), ∑ y ∈ S.filter (fun y => lk y x), a y * Real.exp (v y) ≤ v x) :
    ∀ (n : ℕ) (A S : Finset D), A.card + S.card ≤ n → Disjoint A S → FF lk a A S ≤ Real.exp (∑ x ∈ A, v x) := by
  intro n
  induction n with
  | zero =>
    intro A S h _
    have hA : A = ∅ := card_eq_zero.1 (by omega)
    have hS : S = ∅ := card_eq_zero.1 (by omega)
    subst hA; subst hS
    unfold FF
    rw [powerset_empty, sum_filter]
    simp only [sum_singleton, prod_empty, sum_empty, Real.exp_zero]
    split_ifs <;> norm_num
  | succ n ih =>
    intro A S h hAS
    rcases A.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · unfold FF
      have h1 : S.powerset.filter (Reach lk ∅) ⊆ {∅} := by
        intro Y hY
        rw [mem_singleton]
        by_contra hne
        obtain ⟨y, hy⟩ := nonempty_iff_ne_empty.2 hne
        obtain ⟨z, hz, _⟩ := (mem_filter.1 hY).2 y hy
        exact absurd hz (notMem_empty _)
      refine (sum_le_sum_of_subset_of_nonneg h1 fun Y _ _ => prod_nonneg fun y _ => ha y).trans ?_
      simp
    · refine (FF_step lk ha hAS hx).trans ?_
      have h1 : ∀ Z ∈ (S.filter fun y => lk y x).powerset, (∏ y ∈ Z, a y) * FF lk a (A.erase x ∪ Z) (S.filter fun y => ¬ lk y x) ≤ Real.exp (∑ y ∈ A.erase x, v y) * ∏ y ∈ Z, (a y * Real.exp (v y)) := by
        intro Z hZ
        rw [mem_powerset] at hZ
        have hZS : Z ⊆ S := hZ.trans (filter_subset _ _)
        have hd1 : Disjoint (A.erase x) Z := (hAS.mono_right hZS).mono_left (erase_subset _ _)
        have hd2 : Disjoint (A.erase x ∪ Z) (S.filter fun y => ¬ lk y x) := by
          refine disjoint_union_left.2 ⟨(hAS.mono_right (filter_subset _ _)).mono_left (erase_subset _ _), ?_⟩
          exact (disjoint_filter_filter_not S S fun y => lk y x).mono_left hZ
        have hc : (A.erase x ∪ Z).card + (S.filter fun y => ¬ lk y x).card ≤ n := by
          rw [card_union_of_disjoint hd1, card_erase_of_mem hx]
          have h3 := card_le_card hZ
          have h4 := card_filter_add_card_filter_not (s := S) (fun y => lk y x)
          have h5 : 0 < A.card := card_pos.2 ⟨x, hx⟩
          omega
        have h2 := ih _ _ hc hd2
        rw [sum_union hd1, Real.exp_add, Real.exp_sum Z] at h2
        rw [prod_mul_distrib]
        calc (∏ y ∈ Z, a y) * FF lk a (A.erase x ∪ Z) (S.filter fun y => ¬ lk y x) ≤ (∏ y ∈ Z, a y) * (Real.exp (∑ y ∈ A.erase x, v y) * ∏ y ∈ Z, Real.exp (v y)) :=
              mul_le_mul_of_nonneg_left h2 (prod_nonneg fun y _ => ha y)
          _ = _ := by ring
      refine (sum_le_sum h1).trans ?_
      rw [← mul_sum, ← prod_add_one, ← add_sum_erase A v hx, add_comm (v x), Real.exp_add]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      calc ∏ y ∈ S.filter (fun y => lk y x), (a y * Real.exp (v y) + 1) ≤ ∏ y ∈ S.filter (fun y => lk y x), Real.exp (a y * Real.exp (v y)) :=
            Finset.prod_le_prod₀ (fun y _ => add_nonneg (mul_nonneg (ha y) (Real.exp_pos _).le) zero_le_one) fun y _ => Real.add_one_le_exp _
        _ = Real.exp (∑ y ∈ S.filter (fun y => lk y x), a y * Real.exp (v y)) := (Real.exp_sum _ _).symm
        _ ≤ Real.exp (v x) := Real.exp_le_exp.2 (hs x S)

theorem reach_of_conn {x : D} {X : Finset D} (hx : x ∈ X) (h : ConnB lk X) : Reach lk {x} (X.erase x) := by
  intro y hy
  have key : ∀ u, Relation.ReflTransGen (fun u v => u ∈ X ∧ v ∈ X ∧ lk u v) u x → u ∈ X.erase x →
      ∃ z' ∈ ({x} : Finset D), Relation.ReflTransGen (fun u w => u ∈ X.erase x ∧ (w ∈ X.erase x ∨ w ∈ ({x} : Finset D)) ∧ lk u w) u z' := by
    intro u hu
    induction hu using Relation.ReflTransGen.head_induction_on with
    | refl => intro hu; exact absurd rfl (mem_erase.1 hu).1
    | @head u w huw hwz ih =>
      intro hu
      obtain ⟨huX, hwX, hl⟩ := huw
      by_cases hwx : w = x
      · exact ⟨x, mem_singleton_self x, Relation.ReflTransGen.single ⟨hu, Or.inr (mem_singleton_self x), hwx ▸ hl⟩⟩
      · obtain ⟨z', hz', hp⟩ := ih (mem_erase.2 ⟨hwx, hwX⟩)
        exact ⟨z', hz', Relation.ReflTransGen.head ⟨hu, Or.inl (mem_erase.2 ⟨hwx, hwX⟩), hl⟩ hp⟩
  exact key y (h.2 y (mem_erase.1 hy).2 x hx) hy

end Cluster

/-! ## spanning trees -/

section Tree

variable {V : Type} (E : V → V → Prop)

/-- a connected finite set has a spanning tree: at most `|S| - 1` edges. -/
theorem tree (S : Finset V) (hS : S.Nonempty) (hc : ∀ x ∈ S, ∀ y ∈ S, Relation.ReflTransGen (fun u v => u ∈ S ∧ v ∈ S ∧ E u v) x y) :
    ∃ G : Finset (V × V), G.card + 1 ≤ S.card ∧ (∀ e ∈ G, e.1 ∈ S ∧ e.2 ∈ S ∧ E e.1 e.2) ∧ ∀ x ∈ S, ∀ y ∈ S, Relation.ReflTransGen (fun s t => (s, t) ∈ G ∨ (t, s) ∈ G) x y := by
  have key : ∀ n, n + 1 ≤ S.card → ∃ (U : Finset V) (G : Finset (V × V)), U ⊆ S ∧ U.card = n + 1 ∧ G.card ≤ n ∧ (∀ e ∈ G, e.1 ∈ S ∧ e.2 ∈ S ∧ E e.1 e.2) ∧ ∀ x ∈ U, ∀ y ∈ U, Relation.ReflTransGen (fun s t => (s, t) ∈ G ∨ (t, s) ∈ G) x y := by
    intro n
    induction n with
    | zero =>
      intro _
      obtain ⟨x, hx⟩ := hS
      refine ⟨{x}, ∅, singleton_subset_iff.2 hx, card_singleton x, by simp, by simp, ?_⟩
      intro a ha b hb
      rw [mem_singleton.1 ha, mem_singleton.1 hb]
    | succ n ih =>
      intro hn
      obtain ⟨U, G, hU, hUc, hG, hGE, hUG⟩ := ih (by omega)
      have h1 : ∃ s ∈ S, s ∉ U := by
        by_contra h
        push Not at h
        have := card_le_card (show S ⊆ U from h)
        omega
      obtain ⟨s, hs, hsU⟩ := h1
      obtain ⟨u, hu⟩ : U.Nonempty := card_pos.1 (by omega)
      have h2 : ∀ w, Relation.ReflTransGen (fun u v => u ∈ S ∧ v ∈ S ∧ E u v) w s → w ∈ U → ∃ p ∈ U, ∃ q ∈ S, q ∉ U ∧ E p q := by
        intro w hw
        induction hw using Relation.ReflTransGen.head_induction_on with
        | refl => intro h; exact absurd h hsU
        | @head a b hab _ ih' =>
          intro ha
          by_cases hb : b ∈ U
          · exact ih' hb
          · exact ⟨a, ha, b, hab.2.1, hb, hab.2.2⟩
      obtain ⟨p, hp, q, hq, hqU, hpq⟩ := h2 u (hc u (hU hu) s hs) hu
      refine ⟨insert q U, insert (p, q) G, insert_subset hq hU, by rw [card_insert_of_notMem hqU, hUc], (card_insert_le _ _).trans (by omega), ?_, ?_⟩
      · intro e he
        rcases mem_insert.1 he with rfl | he
        · exact ⟨hU hp, hq, hpq⟩
        · exact hGE e he
      · have hmono : ∀ x y, Relation.ReflTransGen (fun s t => (s, t) ∈ G ∨ (t, s) ∈ G) x y → Relation.ReflTransGen (fun s t => (s, t) ∈ insert (p, q) G ∨ (t, s) ∈ insert (p, q) G) x y :=
          fun x y h => Relation.ReflTransGen.mono (r := fun s t => (s, t) ∈ G ∨ (t, s) ∈ G) (fun a b hab => Or.imp (fun h => mem_insert_of_mem h) (fun h => mem_insert_of_mem h) hab) x y h
        have hpq' : Relation.ReflTransGen (fun s t => (s, t) ∈ insert (p, q) G ∨ (t, s) ∈ insert (p, q) G) p q := Relation.ReflTransGen.single (Or.inl (mem_insert_self _ _))
        have hqp' : Relation.ReflTransGen (fun s t => (s, t) ∈ insert (p, q) G ∨ (t, s) ∈ insert (p, q) G) q p := Relation.ReflTransGen.single (Or.inr (mem_insert_self _ _))
        intro x hx y hy
        rcases mem_insert.1 hx with hx | hx <;> rcases mem_insert.1 hy with hy | hy
        · rw [hx, hy]
        · rw [hx]; exact hqp'.trans (hmono _ _ (hUG p hp y hy))
        · rw [hy]; exact (hmono _ _ (hUG x hx p hp)).trans hpq'
        · exact hmono _ _ (hUG x hx y hy)
  have hpos : 0 < S.card := card_pos.2 hS
  obtain ⟨U, G, hU, hUc, hG, hGE, hUG⟩ := key (S.card - 1) (by omega)
  have hUS : U = S := eq_of_subset_of_card_le hU (by omega)
  subst hUS
  exact ⟨G, by omega, hGE, hUG⟩

end Tree

end ShP

theorem sum_biUnion_le' {α β : Type} [DecidableEq β] (s : Finset α) (t : α → Finset β) (f : β → ℝ) (hf : ∀ y, 0 ≤ f y) : ∑ y ∈ s.biUnion t, f y ≤ ∑ x ∈ s, ∑ y ∈ t x, f y := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [biUnion_insert, sum_insert hx]
    have h1 : ∑ y ∈ t x ∪ s.biUnion t, f y ≤ ∑ y ∈ t x, f y + ∑ y ∈ s.biUnion t, f y := by
      rw [← sum_union_inter]
      exact le_add_of_nonneg_right (sum_nonneg fun y _ => hf y)
    linarith

/-- the distance of the cubes. -/
theorem cubesD (R : ℕ) [NeZero R] : Cubes (NewLeanP5.Cube R) NewLeanP5.dT := MiP.cubesT

theorem clusterSum : ClusterSum := by
  intro D _ lk a v hsym ha hv hs x
  have hs' : ∀ x (S : Finset D), ∑ y ∈ S.filter (fun y => lk y x), a y * Real.exp (v y) ≤ v x := by
    intro x S
    refine le_trans (sum_le_sum_of_subset_of_nonneg (fun y hy => ?_) fun y _ _ => mul_nonneg (ha y) (Real.exp_pos _).le) (hs x)
    exact mem_filter.2 ⟨mem_univ _, hsym _ _ (mem_filter.1 hy).2⟩
  have h1 := ShP.FF_le lk ha hs' _ {x} (univ.erase x) le_rfl (disjoint_singleton_left.2 (notMem_erase x univ))
  rw [sum_singleton] at h1
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (ha x))
  unfold ShP.FF
  rw [mul_sum]
  refine le_trans (le_of_eq (sum_congr rfl fun X hX => (mul_prod_erase X a (mem_filter.1 hX).2.1).symm)) ?_
  refine ShP.sum_inj (fun X : Finset D => X.erase x) (f := fun Y => a x * ∏ y ∈ Y, a y) (fun Y _ => mul_nonneg (ha x) (prod_nonneg fun y _ => ha y)) ?_ ?_
  · intro X hX
    obtain ⟨_, hxX, hc⟩ := mem_filter.1 hX
    exact mem_filter.2 ⟨mem_powerset.2 (erase_subset_erase x (subset_univ X)), ShP.reach_of_conn lk hxX hc⟩
  · intro X hX X' hX' h
    have h2 := (mem_filter.1 hX).2.1
    have h3 := (mem_filter.1 hX').2.1
    rw [← insert_erase h2, ← insert_erase h3]
    exact congrArg (insert x) h

theorem shapeSum : ShapeSum := by
  intro R _ D _ foot sup a r K ε hne hsub ha hK hr hε hε1 hconn hsum
  intro lk
  have hsymm : ∀ x y : NewLeanP5.Cube R, NewLeanP5.dT x y = NewLeanP5.dT y x := fun x y => NewLeanP5.dT_comm_P6 x y
  have hlk : ∀ x y, lk x y → lk y x := by
    rintro x y ⟨z, hz, w, hw, h⟩
    exact ⟨w, hw, z, hz, by rw [hsymm]; exact h⟩
  refine ⟨fun X => ∑ x ∈ X, r * (sup x).card, ?_, ?_⟩
  · -- the graph
    intro X hX
    have h1 : ∀ x : D, ∃ G : Finset (NewLeanP5.Cube R × NewLeanP5.Cube R), G.card + 1 ≤ (sup x).card ∧ (∀ e ∈ G, e.1 ∈ sup x ∧ e.2 ∈ sup x ∧ NewLeanP5.dT e.1 e.2 ≤ r) ∧ ∀ z ∈ sup x, ∀ y ∈ sup x, Relation.ReflTransGen (fun s t => (s, t) ∈ G ∨ (t, s) ∈ G) z y :=
      fun x => ShP.tree (fun u v => NewLeanP5.dT u v ≤ r) (sup x) ((hne x).mono (hsub x)) (hconn x)
    choose G hGc hGr hGp using h1
    obtain ⟨T, hTc, hTr, hTp⟩ := ShP.tree lk X hX.1 hX.2
    have h2 : ∀ e : D × D, ∃ f : NewLeanP5.Cube R × NewLeanP5.Cube R, lk e.1 e.2 → f.1 ∈ sup e.1 ∧ f.2 ∈ sup e.2 ∧ NewLeanP5.dT f.1 f.2 ≤ r := by
      intro e
      by_cases h : lk e.1 e.2
      · obtain ⟨z, hz, w, hw, hzw⟩ := h
        exact ⟨(z, w), fun _ => ⟨hsub _ hz, hsub _ hw, hzw⟩⟩
      · obtain ⟨z, _⟩ := hne e.1
        exact ⟨(z, z), fun h' => absurd h' h⟩
    choose f hf using h2
    let GG : Finset (NewLeanP5.Cube R × NewLeanP5.Cube R) := X.biUnion G ∪ T.image f
    refine ⟨GG, ?_, ?_⟩
    · have h3 : ∀ e ∈ GG, NewLeanP5.dT e.1 e.2 ≤ r := by
        intro e he
        rcases mem_union.1 he with he | he
        · obtain ⟨x, _, hx⟩ := mem_biUnion.1 he
          exact (hGr x e hx).2.2
        · obtain ⟨t, ht, rfl⟩ := mem_image.1 he
          exact (hf t (hTr t ht).2.2).2.2
      have h4 : GG.card ≤ ∑ x ∈ X, (sup x).card := by
        have h5 : (X.biUnion G).card ≤ ∑ x ∈ X, (G x).card := card_biUnion_le
        have h6 : (T.image f).card ≤ T.card := card_image_le
        have h7 : ∑ x ∈ X, ((G x).card + 1) ≤ ∑ x ∈ X, (sup x).card := sum_le_sum fun x _ => hGc x
        rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one] at h7
        have h8 := card_union_le (X.biUnion G) (T.image f)
        show (X.biUnion G ∪ T.image f).card ≤ _
        omega
      calc ∑ e ∈ GG, NewLeanP5.dT e.1 e.2 ≤ ∑ _e ∈ GG, r := sum_le_sum h3
        _ = r * GG.card := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ r * ∑ x ∈ X, (sup x).card := Nat.mul_le_mul_left r h4
        _ = _ := by rw [mul_sum]
    · have hin : ∀ x ∈ X, ∀ z ∈ sup x, ∀ y ∈ sup x, Relation.ReflTransGen (fun s t => (s, t) ∈ GG ∨ (t, s) ∈ GG) z y := by
        intro x hx z hz y hy
        refine Relation.ReflTransGen.mono (r := fun s t => (s, t) ∈ G x ∨ (t, s) ∈ G x) (fun s t h => ?_) z y (hGp x z hz y hy)
        exact Or.imp (fun h => mem_union_left _ (mem_biUnion.2 ⟨x, hx, h⟩)) (fun h => mem_union_left _ (mem_biUnion.2 ⟨x, hx, h⟩)) h
      have hacross : ∀ x x', Relation.ReflTransGen (fun s t => (s, t) ∈ T ∨ (t, s) ∈ T) x x' → x ∈ X → x' ∈ X ∧ ∀ z ∈ sup x, ∀ y ∈ sup x', Relation.ReflTransGen (fun s t => (s, t) ∈ GG ∨ (t, s) ∈ GG) z y := by
        intro x x' h hx
        induction h with
        | refl => exact ⟨hx, hin x hx⟩
        | @tail b c _ hbc ih =>
          obtain ⟨hb, ih⟩ := ih
          rcases hbc with hbc | hbc
          · have h3 := hTr _ hbc
            have h4 := hf _ h3.2.2
            refine ⟨h3.2.1, fun z hz y hy => ?_⟩
            have h5 : Relation.ReflTransGen (fun s t => (s, t) ∈ GG ∨ (t, s) ∈ GG) (f (b, c)).1 (f (b, c)).2 := Relation.ReflTransGen.single (Or.inl (mem_union_right _ (mem_image_of_mem f hbc)))
            exact (ih z hz _ h4.1).trans (h5.trans (hin c h3.2.1 _ h4.2.1 y hy))
          · have h3 := hTr _ hbc
            have h4 := hf _ h3.2.2
            refine ⟨h3.1, fun z hz y hy => ?_⟩
            have h5 : Relation.ReflTransGen (fun s t => (s, t) ∈ GG ∨ (t, s) ∈ GG) (f (c, b)).2 (f (c, b)).1 := Relation.ReflTransGen.single (Or.inr (mem_union_right _ (mem_image_of_mem f hbc)))
            exact (ih z hz _ h4.2.1).trans (h5.trans (hin c h3.1 _ h4.1 y hy))
      intro z hz y hy
      obtain ⟨x, hx, hz⟩ := mem_biUnion.1 hz
      obtain ⟨x', hx', hy⟩ := mem_biUnion.1 hy
      exact (hacross x x' (hTp x hx x' hx') hx).2 z hz y hy
  · -- the sum
    intro z
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    have hc1 : ∀ x, (1 : ℝ) ≤ ((sup x).card : ℝ) := fun x => by exact_mod_cast card_pos.2 ((hne x).mono (hsub x))
    let a' : D → ℝ := fun x => a x * Real.exp (K * ((r : ℝ) + 1) * ((sup x).card : ℝ))
    let v : D → ℝ := fun x => ((sup x).card : ℝ)
    have ha' : ∀ x, 0 ≤ a' x := fun x => mul_nonneg (ha x) (Real.exp_pos _).le
    have hav : ∀ x, a' x * Real.exp (v x) ≤ a x * Real.exp ((K + 1) * ((sup x).card : ℝ) * ((r : ℝ) + 1)) := by
      intro x
      show a x * Real.exp _ * Real.exp _ ≤ _
      rw [mul_assoc, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (ha x)
      show K * ((r : ℝ) + 1) * ((sup x).card : ℝ) + ((sup x).card : ℝ) ≤ _
      nlinarith [hc1 x, mul_nonneg hr0 (le_trans zero_le_one (hc1 x))]
    have hs1 : ∀ z, ∑ x ∈ univ.filter (fun x => z ∈ sup x), a' x * Real.exp (v x) ≤ ε / (2 * (r : ℝ) + 3) ^ 3 := fun z => (sum_le_sum fun x _ => hav x).trans (hsum z)
    have hpos3 : (0 : ℝ) < (2 * (r : ℝ) + 3) ^ 3 := by positivity
    have hcond : ∀ x, ∑ y ∈ univ.filter (fun y => lk x y), a' y * Real.exp (v y) ≤ v x := by
      intro x
      let B : Finset (NewLeanP5.Cube R) := (foot x).biUnion fun z => univ.filter fun w => NewLeanP5.dT z w ≤ r
      have hB : (B.card : ℝ) ≤ ((sup x).card : ℝ) * (2 * (r : ℝ) + 1) ^ 3 := by
        have h1 : B.card ≤ ∑ z ∈ foot x, (2 * r + 1) ^ 3 := card_biUnion_le.trans (sum_le_sum fun z _ => (cubesD R).ball z r)
        rw [sum_const, smul_eq_mul] at h1
        have h2 : B.card ≤ (sup x).card * (2 * r + 1) ^ 3 := h1.trans (Nat.mul_le_mul_right _ (card_le_card (hsub x)))
        exact_mod_cast h2
      calc ∑ y ∈ univ.filter (fun y => lk x y), a' y * Real.exp (v y) ≤ ∑ y ∈ B.biUnion (fun w => univ.filter fun y => w ∈ sup y), a' y * Real.exp (v y) := by
            refine sum_le_sum_of_subset_of_nonneg ?_ fun y _ _ => mul_nonneg (ha' y) (Real.exp_pos _).le
            intro y hy
            obtain ⟨z, hz, w, hw, hzw⟩ := (mem_filter.1 hy).2
            exact mem_biUnion.2 ⟨w, mem_biUnion.2 ⟨z, hz, mem_filter.2 ⟨mem_univ _, hzw⟩⟩, mem_filter.2 ⟨mem_univ _, hsub y hw⟩⟩
        _ ≤ ∑ w ∈ B, ∑ y ∈ univ.filter (fun y => w ∈ sup y), a' y * Real.exp (v y) :=
            sum_biUnion_le' B (fun w => univ.filter fun y => w ∈ sup y) (fun y => a' y * Real.exp (v y)) fun y => mul_nonneg (ha' y) (Real.exp_pos _).le
        _ ≤ ∑ _w ∈ B, ε / (2 * (r : ℝ) + 3) ^ 3 := sum_le_sum fun w _ => hs1 w
        _ = (B.card : ℝ) * (ε / (2 * (r : ℝ) + 3) ^ 3) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ (((sup x).card : ℝ) * (2 * (r : ℝ) + 1) ^ 3) * (1 / (2 * (r : ℝ) + 3) ^ 3) := by
            refine mul_le_mul hB (div_le_div_of_nonneg_right hε1 hpos3.le) (by positivity) (by positivity)
        _ ≤ ((sup x).card : ℝ) * 1 := by
            rw [mul_assoc]
            refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
            rw [mul_one_div, div_le_one hpos3]
            exact pow_le_pow_left₀ (by positivity) (by linarith) 3
        _ = v x := mul_one _
    have hcl := clusterSum D lk a' v hlk ha' (fun x => Nat.cast_nonneg _) (fun x => by convert hcond x)
    calc ∑ X ∈ (univ : Finset (Finset D)).filter (fun X => ConnB lk X ∧ z ∈ X.biUnion sup), (∏ x ∈ X, a x) * Real.exp (K * (((X.biUnion sup).card : ℝ) + ((∑ x ∈ X, r * (sup x).card : ℕ) : ℝ)))
        ≤ ∑ X ∈ (univ : Finset (Finset D)).filter (fun X => ConnB lk X ∧ z ∈ X.biUnion sup), ∏ x ∈ X, a' x := by
          refine sum_le_sum fun X _ => ?_
          show _ ≤ ∏ x ∈ X, a x * Real.exp (K * ((r : ℝ) + 1) * ((sup x).card : ℝ))
          rw [prod_mul_distrib, ← Real.exp_sum]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (prod_nonneg fun x _ => ha x)
          have h2 : ∑ x ∈ X, K * ((r : ℝ) + 1) * ((sup x).card : ℝ) = K * (((r : ℝ) + 1) * ∑ x ∈ X, ((sup x).card : ℝ)) := by rw [← mul_sum, mul_assoc]
          rw [h2]
          refine mul_le_mul_of_nonneg_left ?_ hK
          have h1 : ((X.biUnion sup).card : ℝ) ≤ ∑ x ∈ X, ((sup x).card : ℝ) := by exact_mod_cast (card_biUnion_le : (X.biUnion sup).card ≤ ∑ x ∈ X, (sup x).card)
          push_cast
          rw [← mul_sum]
          linarith
      _ ≤ ∑ X ∈ (univ.filter fun x => z ∈ sup x).biUnion (fun x => (univ : Finset (Finset D)).filter fun X => x ∈ X ∧ ConnB lk X), ∏ x ∈ X, a' x := by
          refine sum_le_sum_of_subset_of_nonneg ?_ fun X _ _ => prod_nonneg fun x _ => ha' x
          intro X hX
          obtain ⟨_, hc, hz⟩ := mem_filter.1 hX
          obtain ⟨x, hx, hzx⟩ := mem_biUnion.1 hz
          exact mem_biUnion.2 ⟨x, mem_filter.2 ⟨mem_univ _, hzx⟩, mem_filter.2 ⟨mem_univ _, hx, hc⟩⟩
      _ ≤ ∑ x ∈ univ.filter (fun x => z ∈ sup x), ∑ X ∈ (univ : Finset (Finset D)).filter (fun X => x ∈ X ∧ ConnB lk X), ∏ x ∈ X, a' x :=
          sum_biUnion_le' (univ.filter fun x => z ∈ sup x) (fun x => (univ : Finset (Finset D)).filter fun X => x ∈ X ∧ ConnB lk X) (fun X => ∏ x ∈ X, a' x) fun X => prod_nonneg fun x _ => ha' x
      _ ≤ ∑ x ∈ univ.filter (fun x => z ∈ sup x), a' x * Real.exp (v x) := sum_le_sum fun x _ => hcl x
      _ ≤ ε / (2 * (r : ℝ) + 3) ^ 3 := hs1 z
      _ ≤ 2 * ε := by
          rw [div_le_iff₀ hpos3]
          have h1 : (1 : ℝ) ≤ (2 * (r : ℝ) + 3) ^ 3 := one_le_pow₀ (by linarith)
          nlinarith

end

end PaperLean

#print axioms PaperLean.clusterSum
#print axioms PaperLean.shapeSum
