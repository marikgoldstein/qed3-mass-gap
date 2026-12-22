import ShipBase.B3

open Finset SimpleGraph

namespace PolymerGas

open scoped Classical

set_option linter.unusedSectionVars false

set_option linter.style.longLine false

noncomputable section

section Graph

variable {V : Type*} [Fintype V]

def ecard (G : SimpleGraph V) : ℕ := G.edgeSet.ncard

lemma ecard_bot : ecard (⊥ : SimpleGraph V) = 0 := by simp [ecard]

lemma ecard_sup_edge {G : SimpleGraph V} {u v : V} (huv : u ≠ v) (h : ¬ G.Adj u v) :
    ecard (G ⊔ edge u v) = ecard G + 1 := by
  rw [ecard, ecard, edgeSet_sup, edgeSet_edge_of_ne huv, Set.union_singleton,
    Set.ncard_insert_of_notMem _ (Set.toFinite _)]
  simpa using h

lemma eq_bot_of_ecard_eq_zero {G : SimpleGraph V} (h : ecard G = 0) : G = ⊥ := by
  rw [ecard, Set.ncard_eq_zero (Set.toFinite _)] at h
  exact edgeSet_eq_empty.mp h

lemma exists_adj_of_ne_bot {G : SimpleGraph V} (h : G ≠ ⊥) : ∃ u v, G.Adj u v := by
  by_contra hc
  simp only [not_exists] at hc
  exact h (by ext u v; simpa using hc u v)

lemma le_sdiff_edge_iff {G H : SimpleGraph V} {u v : V} :
    G ≤ H \ edge u v ↔ G ≤ H ∧ ¬ G.Adj u v := by
  rw [le_sdiff, disjoint_edge]

lemma sum_split_edge [DecidableEq V] {β : Type*} [AddCommMonoid β] (H : SimpleGraph V) {u v : V}
    (huv : H.Adj u v) (p : SimpleGraph V → Prop) [DecidablePred p] (f : SimpleGraph V → β) :
    ∑ G ∈ univ.filter (fun G => G ≤ H ∧ p G), f G =
      ∑ G ∈ univ.filter (fun G => G ≤ H \ edge u v ∧ p G), f G +
      ∑ G ∈ univ.filter (fun G => G ≤ H \ edge u v ∧ p (G ⊔ edge u v)),
        f (G ⊔ edge u v) := by
  have hne : u ≠ v := huv.ne
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun G => ¬ G.Adj u v)]
  congr 1
  · apply Finset.sum_congr _ (fun _ _ => rfl)
    ext G
    simp only [mem_filter, mem_univ, true_and, le_sdiff_edge_iff]
    tauto
  · apply Finset.sum_nbij' (fun G => G \ edge u v) (fun G => G ⊔ edge u v)
    · intro G hG
      simp only [mem_filter, mem_univ, true_and, not_not] at hG ⊢
      refine ⟨sdiff_le_sdiff_right hG.1.1, ?_⟩
      rw [sdiff_sup_cancel ((edge_le_iff _).2 (Or.inr hG.2))]
      exact hG.1.2
    · intro G hG
      simp only [mem_filter, mem_univ, true_and, not_not] at hG ⊢
      have h1 := le_sdiff_edge_iff.1 hG.1
      refine ⟨⟨sup_le h1.1 ((edge_le_iff _).2 (Or.inr huv)), hG.2⟩, ?_⟩
      exact (sup_adj _ _ _ _).2 (Or.inr ((edge_adj _ _ _ _).2 ⟨Or.inl ⟨rfl, rfl⟩, hne⟩))
    · intro G hG
      simp only [mem_filter, mem_univ, true_and, not_not] at hG
      exact sdiff_sup_cancel ((edge_le_iff _).2 (Or.inr hG.2))
    · intro G hG
      simp only [mem_filter, mem_univ, true_and] at hG
      have h1 := le_sdiff_edge_iff.1 hG.1
      rw [sup_sdiff_right_self]
      exact ((disjoint_edge _).2 h1.2).sdiff_eq_left
    · intro G hG
      simp only [mem_filter, mem_univ, true_and, not_not] at hG
      rw [sdiff_sup_cancel ((edge_le_iff _).2 (Or.inr hG.2))]

lemma ecard_sdiff_edge {H : SimpleGraph V} {u v : V} (huv : H.Adj u v) :
    ecard (H \ edge u v) + 1 = ecard H := by
  have h := ecard_sup_edge (G := H \ edge u v) huv.ne (by simp [sdiff_adj, edge_adj, huv.ne])
  rw [sdiff_sup_cancel ((edge_le_iff _).2 (Or.inr huv))] at h
  exact h.symm

theorem sum_neg_one_pow_ecard [DecidableEq V] (H : SimpleGraph V) :
    ∑ G ∈ univ.filter (fun G => G ≤ H), (-1 : ℤ) ^ ecard G = if H = ⊥ then 1 else 0 := by
  by_cases hH : H = ⊥
  · subst hH
    rw [if_pos rfl]
    have : univ.filter (fun G : SimpleGraph V => G ≤ ⊥) = {⊥} := by
      ext G; simp
    rw [this, sum_singleton, ecard_bot, pow_zero]
  · rw [if_neg hH]
    obtain ⟨u, v, huv⟩ := exists_adj_of_ne_bot hH
    have h := sum_split_edge H huv (fun _ => True) (fun G => (-1 : ℤ) ^ ecard G)
    simp only [and_true] at h
    rw [h, ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro G hG
    simp only [mem_filter, mem_univ, true_and] at hG
    rw [ecard_sup_edge huv.ne (le_sdiff_edge_iff.1 hG).2, pow_succ]
    ring

def connSumRel (H K : SimpleGraph V) : ℤ :=
  ∑ G ∈ univ.filter (fun G => G ≤ H ∧ (G ⊔ K).Connected), (-1) ^ ecard G

def treeCountRel (H K : SimpleGraph V) : ℕ :=
  (univ.filter (fun T => T ≤ H ∧ (T ⊔ K).IsTree)).card

def connSum (H : SimpleGraph V) : ℤ :=
  ∑ G ∈ univ.filter (fun G => G ≤ H ∧ G.Connected), (-1) ^ ecard G

lemma connSumRel_bot_right (H : SimpleGraph V) : connSumRel H ⊥ = connSum H := by
  simp [connSumRel, connSum]

lemma filter_le_bot_and [DecidableEq V] (q : SimpleGraph V → Prop) [DecidablePred q] :
    univ.filter (fun G => G ≤ (⊥ : SimpleGraph V) ∧ q G) = if q ⊥ then {⊥} else ∅ := by
  ext G
  split_ifs with h
  · simp only [mem_filter, mem_univ, true_and, le_bot_iff, mem_singleton]
    constructor
    · exact fun h' => h'.1
    · rintro rfl; exact ⟨rfl, h⟩
  · simp only [mem_filter, mem_univ, true_and, le_bot_iff, notMem_empty, iff_false, not_and]
    rintro rfl; exact h

lemma reachable_of_le_reachable {G₁ G₂ : SimpleGraph V}
    (h : ∀ x y, G₁.Adj x y → G₂.Reachable x y) {x y : V} (hr : G₁.Reachable x y) :
    G₂.Reachable x y := by
  obtain ⟨p⟩ := hr
  induction p with
  | nil => exact Reachable.refl _
  | cons hadj _ ih => exact (h _ _ hadj).trans ih

lemma connected_sup_edge_iff {G K : SimpleGraph V} {u v : V} (hr : K.Reachable u v) :
    (G ⊔ (K ⊔ edge u v)).Connected ↔ (G ⊔ K).Connected := by
  constructor
  · intro hc
    have := hc.nonempty
    refine ⟨fun x y => reachable_of_le_reachable ?_ (hc.preconnected x y)⟩
    intro a b hab
    rcases (sup_adj _ _ _ _).1 hab with h | h
    · exact Adj.reachable ((sup_adj _ _ _ _).2 (Or.inl h))
    rcases (sup_adj _ _ _ _).1 h with h | h
    · exact Adj.reachable ((sup_adj _ _ _ _).2 (Or.inr h))
    · rw [edge_adj] at h
      have hr' : (G ⊔ K).Reachable u v := hr.mono le_sup_right
      rcases h.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hr'
      · exact hr'.symm
  · intro hc
    exact hc.mono (sup_le_sup_left le_sup_left _)

lemma connSumRel_split (H K : SimpleGraph V) {u v : V} (huv : H.Adj u v) :
    connSumRel H K = connSumRel (H \ edge u v) K - connSumRel (H \ edge u v) (K ⊔ edge u v) := by
  unfold connSumRel
  rw [sum_split_edge H huv (fun G => (G ⊔ K).Connected), sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr
  · ext G
    simp only [mem_filter, mem_univ, true_and]
    rw [sup_assoc, sup_comm (edge u v) K]
  · intro G hG
    simp only [mem_filter, mem_univ, true_and] at hG
    rw [ecard_sup_edge huv.ne (le_sdiff_edge_iff.1 hG.1).2, pow_succ]
    ring

lemma treeCountRel_split (H K : SimpleGraph V) {u v : V} (huv : H.Adj u v) :
    treeCountRel H K =
      treeCountRel (H \ edge u v) K + treeCountRel (H \ edge u v) (K ⊔ edge u v) := by
  unfold treeCountRel
  simp only [card_eq_sum_ones]
  rw [sum_split_edge H huv (fun G => (G ⊔ K).IsTree)]
  congr 1
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext G
  simp only [mem_filter, mem_univ, true_and]
  rw [sup_assoc, sup_comm (edge u v) K]

theorem connSumRel_bound (n : ℕ) : ∀ (H K : SimpleGraph V), ecard H = n → K.IsAcyclic →
    |connSumRel H K| ≤ treeCountRel H K ∧
      0 ≤ (-1) ^ (Fintype.card V - 1 + ecard K) * connSumRel H K := by
  induction n with
  | zero =>
    intro H K hH hK
    obtain rfl := eq_bot_of_ecard_eq_zero hH
    have hc : connSumRel ⊥ K = if K.Connected then 1 else 0 := by
      unfold connSumRel
      rw [filter_le_bot_and (fun G => (G ⊔ K).Connected)]
      simp only [bot_sup_eq]
      split_ifs <;> simp [ecard_bot]
    have ht : treeCountRel ⊥ K = if K.Connected then 1 else 0 := by
      unfold treeCountRel
      rw [filter_le_bot_and (fun G => (G ⊔ K).IsTree)]
      simp only [bot_sup_eq]
      by_cases h : K.Connected
      · have : K.IsTree := ⟨h, hK⟩
        simp [this, h]
      · have : ¬ K.IsTree := fun h' => h h'.1
        simp [this, h]
    rw [hc, ht]
    by_cases h : K.Connected
    · simp only [if_pos h, Nat.cast_one, abs_one, le_refl, mul_one, true_and]
      have htree : K.IsTree := ⟨h, hK⟩
      have hcard := htree.card_edgeFinset
      have hek : ecard K = K.edgeFinset.card := by
        rw [ecard, ← Set.ncard_coe_finset, coe_edgeFinset]
      have : Fintype.card V - 1 + ecard K = 2 * ecard K := by omega
      rw [this, pow_mul]
      norm_num
    · simp [h]
  | succ n ih =>
    intro H K hH hK
    have hne : H ≠ ⊥ := by
      rintro rfl; rw [ecard_bot] at hH; omega
    obtain ⟨u, v, huv⟩ := exists_adj_of_ne_bot hne
    have hH' : ecard (H \ edge u v) = n := by
      have := ecard_sdiff_edge huv; omega
    rw [connSumRel_split H K huv, treeCountRel_split H K huv]
    by_cases hr : K.Reachable u v
    · have heq : connSumRel (H \ edge u v) (K ⊔ edge u v) = connSumRel (H \ edge u v) K := by
        unfold connSumRel
        apply Finset.sum_congr _ (fun _ _ => rfl)
        ext G
        simp only [mem_filter, mem_univ, true_and]
        rw [connected_sup_edge_iff hr]
      rw [heq, sub_self]
      simp only [abs_zero, mul_zero, le_refl, and_true]
      positivity
    · have hK' : (K ⊔ edge u v).IsAcyclic := hK.sup_edge_of_not_reachable hr
      have hadj : ¬ K.Adj u v := fun h => hr h.reachable
      have hek : ecard (K ⊔ edge u v) = ecard K + 1 := ecard_sup_edge huv.ne hadj
      obtain ⟨h1, s1⟩ := ih (H \ edge u v) K hH' hK
      obtain ⟨h2, s2⟩ := ih (H \ edge u v) (K ⊔ edge u v) hH' hK'
      rw [hek] at s2
      refine ⟨?_, ?_⟩
      · push_cast
        exact (abs_sub _ _).trans (add_le_add h1 h2)
      · rw [mul_sub]
        have : (-1 : ℤ) ^ (Fintype.card V - 1 + (ecard K + 1)) =
            - (-1) ^ (Fintype.card V - 1 + ecard K) := by
          rw [← add_assoc, pow_succ]; ring
        rw [this] at s2
        linarith

theorem connSum_sign (H : SimpleGraph V) :
    0 ≤ (-1) ^ (Fintype.card V - 1) * connSum H := by
  have := (connSumRel_bound (ecard H) H ⊥ rfl isAcyclic_bot).2
  rwa [connSumRel_bot_right, ecard_bot, add_zero] at this

theorem abs_connSum (H : SimpleGraph V) :
    (|connSum H| : ℤ) = (-1) ^ (Fintype.card V - 1) * connSum H := by
  have h := connSum_sign H
  rcases neg_one_pow_eq_or ℤ (Fintype.card V - 1) with h' | h'
  · rw [h'] at h ⊢; rw [one_mul] at h ⊢; exact abs_of_nonneg h
  · rw [h'] at h ⊢; rw [neg_one_mul] at h ⊢; exact abs_of_nonpos (by linarith)

end Graph

section Iso

variable {V W : Type*} [Fintype V] [Fintype W]

lemma ecard_map (f : V ↪ W) (G : SimpleGraph V) : ecard (G.map f) = ecard G := by
  rw [ecard, ecard, edgeSet_map, Set.ncard_image_of_injective _ f.sym2Map.injective]

theorem connSum_iso {H : SimpleGraph V} {H' : SimpleGraph W} (φ : H ≃g H') :
    connSum H = connSum H' := by
  set e : V ≃ W := φ.toEquiv with he
  unfold connSum
  apply Finset.sum_nbij' (fun G => G.map e) (fun G => G.map e.symm)
  · intro G hG
    simp only [mem_filter, mem_univ, true_and] at hG ⊢
    refine ⟨?_, (Iso.map e G).connected_iff.mp hG.2⟩
    intro a b hab
    rw [map_adj' ] at hab
    obtain ⟨-, x, y, hxy, rfl, rfl⟩ := hab
    exact φ.map_adj_iff.mpr (hG.1 hxy)
  · intro G hG
    simp only [mem_filter, mem_univ, true_and] at hG ⊢
    refine ⟨?_, (Iso.map e.symm G).connected_iff.mp hG.2⟩
    intro a b hab
    rw [map_adj'] at hab
    obtain ⟨-, x, y, hxy, rfl, rfl⟩ := hab
    exact φ.symm.map_adj_iff.mpr (hG.1 hxy)
  · intro G _
    simp only [SimpleGraph.map_map, Equiv.symm_comp_self, map_id]
  · intro G _
    simp only [SimpleGraph.map_map, Equiv.self_comp_symm, map_id]
  · intro G _
    rw [show G.map e = G.map e.toEmbedding from rfl, ecard_map]

end Iso

section Decomp

variable {V : Type*} [Fintype V]

lemma mem_of_reachable_of_closed {G : SimpleGraph V} (S : Set V)
    (hS : ∀ a b, a ∈ S → G.Adj a b → b ∈ S) {a b : V} (hr : G.Reachable a b) (ha : a ∈ S) :
    b ∈ S := by
  obtain ⟨p⟩ := hr
  induction p with
  | nil => exact ha
  | cons hadj _ ih => exact ih (hS _ _ ha hadj)

def glue (S : Set V) (G1 : SimpleGraph S) (G2 : SimpleGraph (Sᶜ : Set V)) : SimpleGraph V :=
  G1.map (Function.Embedding.subtype _) ⊔ G2.map (Function.Embedding.subtype _)

lemma glue_adj {S : Set V} {G1 : SimpleGraph S} {G2 : SimpleGraph (Sᶜ : Set V)} {x y : V} :
    (glue S G1 G2).Adj x y ↔
      (∃ (hx : x ∈ S) (hy : y ∈ S), G1.Adj ⟨x, hx⟩ ⟨y, hy⟩) ∨
      (∃ (hx : x ∈ Sᶜ) (hy : y ∈ Sᶜ), G2.Adj ⟨x, hx⟩ ⟨y, hy⟩) := by
  simp only [glue, sup_adj, map_adj, Function.Embedding.subtype_apply]
  constructor
  · rintro (⟨a, b, h, rfl, rfl⟩ | ⟨a, b, h, rfl, rfl⟩)
    · exact Or.inl ⟨a.2, b.2, h⟩
    · exact Or.inr ⟨a.2, b.2, h⟩
  · rintro (⟨hx, hy, h⟩ | ⟨hx, hy, h⟩)
    · exact Or.inl ⟨_, _, h, rfl, rfl⟩
    · exact Or.inr ⟨_, _, h, rfl, rfl⟩

lemma reachable_glue_iff {S : Set V} {G1 : SimpleGraph S} {G2 : SimpleGraph (Sᶜ : Set V)}
    (hG1 : G1.Connected) {i0 : V} (h0 : i0 ∈ S) (x : V) :
    (glue S G1 G2).Reachable i0 x ↔ x ∈ S := by
  constructor
  · intro hr
    refine mem_of_reachable_of_closed S ?_ hr h0
    intro a b ha hab
    rcases glue_adj.1 hab with ⟨_, hb, _⟩ | ⟨ha', _, _⟩
    · exact hb
    · exact absurd ha ha'
  · intro hx
    have h := hG1.preconnected ⟨i0, h0⟩ ⟨x, hx⟩
    let f : G1 →g glue S G1 G2 :=
      { toFun := Subtype.val
        map_rel' := fun {a b} hab => glue_adj.2 (Or.inl ⟨a.2, b.2, hab⟩) }
    exact h.map f

lemma glue_induce_eq {G : SimpleGraph V} {S : Set V}
    (hS : ∀ a b, G.Adj a b → (a ∈ S ↔ b ∈ S)) :
    glue S (G.induce S) (G.induce Sᶜ) = G := by
  ext x y
  rw [glue_adj]
  simp only [comap_adj, Function.Embedding.subtype_apply]
  constructor
  · rintro (⟨_, _, h⟩ | ⟨_, _, h⟩) <;> exact h
  · intro h
    by_cases hx : x ∈ S
    · exact Or.inl ⟨hx, (hS _ _ h).1 hx, h⟩
    · exact Or.inr ⟨hx, fun hy => hx ((hS _ _ h).2 hy), h⟩

lemma induce_glue_left {S : Set V} (G1 : SimpleGraph S) (G2 : SimpleGraph (Sᶜ : Set V)) :
    (glue S G1 G2).induce S = G1 := by
  ext ⟨x, hx⟩ ⟨y, hy⟩
  simp only [comap_adj, Function.Embedding.subtype_apply]
  rw [glue_adj]
  constructor
  · rintro (⟨_, _, h⟩ | ⟨hx', _, _⟩)
    · exact h
    · exact absurd hx hx'
  · intro h; exact Or.inl ⟨hx, hy, h⟩

lemma induce_glue_right {S : Set V} (G1 : SimpleGraph S) (G2 : SimpleGraph (Sᶜ : Set V)) :
    (glue S G1 G2).induce Sᶜ = G2 := by
  ext ⟨x, hx⟩ ⟨y, hy⟩
  simp only [comap_adj, Function.Embedding.subtype_apply]
  rw [glue_adj]
  constructor
  · rintro (⟨hx', _, _⟩ | ⟨_, _, h⟩)
    · exact absurd hx' hx
    · exact h
  · intro h; exact Or.inr ⟨hx, hy, h⟩

lemma ecard_glue (S : Set V) (G1 : SimpleGraph S) (G2 : SimpleGraph (Sᶜ : Set V)) :
    ecard (glue S G1 G2) = ecard G1 + ecard G2 := by
  have hdisj : Disjoint (G1.map (Function.Embedding.subtype _)).edgeSet
      (G2.map (Function.Embedding.subtype _)).edgeSet := by
    rw [edgeSet_map, edgeSet_map, Set.disjoint_left]
    rintro e ⟨e1, -, rfl⟩ ⟨e2, -, heq⟩
    induction e1 using Sym2.ind with
    | h a b =>
      have hmem : (a : V) ∈ (Function.Embedding.subtype _).sym2Map e2 := by
        rw [heq]; simp
      rw [Function.Embedding.sym2Map_apply, Sym2.mem_map] at hmem
      obtain ⟨c, -, hc⟩ := hmem
      have h1 := c.2
      simp only [Function.Embedding.subtype_apply] at hc
      rw [hc] at h1
      exact h1 a.2
  rw [ecard, glue, edgeSet_sup, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]
  rw [← ecard, ← ecard, ecard_map, ecard_map]

def reachSet (G : SimpleGraph V) (i0 : V) : Finset V := univ.filter (fun x => G.Reachable i0 x)

lemma coe_reachSet (G : SimpleGraph V) (i0 : V) :
    (reachSet G i0 : Set V) = {x | G.Reachable i0 x} := by
  ext x; simp [reachSet]

lemma connected_induce_reachSet (G : SimpleGraph V) (i0 : V) :
    (G.induce (reachSet G i0 : Set V)).Connected := by
  have h := (G.connectedComponentMk i0).connected_toSimpleGraph
  have hs : (G.connectedComponentMk i0).supp = (reachSet G i0 : Set V) := by
    ext x
    rw [coe_reachSet, ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
    exact ⟨fun h => h.symm, fun h => h.symm⟩
  change (G.induce (G.connectedComponentMk i0).supp).Connected at h
  rwa [hs] at h

theorem sum_le_decomp [DecidableEq V] (H : SimpleGraph V) (i0 : V) :
    ∑ G ∈ univ.filter (· ≤ H), (-1 : ℤ) ^ ecard G =
      ∑ B ∈ univ.filter (fun B : Finset V => i0 ∈ B),
        connSum (H.induce (B : Set V)) *
          ∑ G ∈ univ.filter (· ≤ H.induce ((B : Set V)ᶜ)), (-1 : ℤ) ^ ecard G := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun G => reachSet G i0)
    (t := univ.filter (fun B : Finset V => i0 ∈ B))]
  · apply Finset.sum_congr rfl
    intro B hB
    simp only [mem_filter, mem_univ, true_and] at hB
    rw [connSum, Finset.sum_mul_sum, ← Finset.sum_product']
    symm
    apply Finset.sum_nbij' (fun p => glue (B : Set V) p.1 p.2)
      (fun G => (G.induce (B : Set V), G.induce ((B : Set V)ᶜ)))
    · rintro ⟨G1, G2⟩ hp
      simp only [mem_product, mem_filter, mem_univ, true_and] at hp ⊢
      refine ⟨sup_le (map_le_iff_le_comap.2 hp.1.1) (map_le_iff_le_comap.2 hp.2), ?_⟩
      ext x
      simp only [reachSet, mem_filter, mem_univ, true_and]
      exact reachable_glue_iff hp.1.2 hB x
    · intro G hG
      simp only [mem_product, mem_filter, mem_univ, true_and] at hG ⊢
      obtain ⟨hle, rfl⟩ := hG
      refine ⟨⟨fun a b h => hle h, connected_induce_reachSet G i0⟩, fun a b h => hle h⟩
    · rintro ⟨G1, G2⟩ _
      simp only [induce_glue_left, induce_glue_right]
    · intro G hG
      simp only [mem_filter, mem_univ, true_and] at hG
      obtain ⟨-, rfl⟩ := hG
      apply glue_induce_eq
      intro a b hab
      simp only [coe_reachSet, Set.mem_setOf_eq]
      exact ⟨fun h => h.trans hab.reachable, fun h => h.trans hab.symm.reachable⟩
    · rintro ⟨G1, G2⟩ _
      simp only
      rw [ecard_glue, pow_add]
  · intro G _
    simp [reachSet]

end Decomp

end

end PolymerGas
