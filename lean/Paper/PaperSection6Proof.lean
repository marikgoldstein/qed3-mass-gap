import PaperSix
import PaperGoodOfBounds

/-!
# Section 8 of the paper with the inversion (7.1): proof of `PaperLean.Section6`

For a separated family `J` and a set `A` of cubes outside `𝒲(J)`, `g(J, A)` is the alternating sum over `K' ⊆ J`, `A' ⊆ A` of the exponent of the
structure `K'` with the labels over `𝒲(K') ∪ A'` and all others at `0`.
1. alternating sums, the inversion, the telescoping sum;  2. choices of one cube in each set (`transv`);  3. `netLen` and `treeLen`;
4. the differences of one term: `MM_step` turns «absent, labels 0» into «absent, labels kept» plus a sum over cubes, `MM_bound` is the bound;
5. `gt_bound`, `sum_bb`, `gg_bound`: the bound of `g(J, A)`;  6. the inversion (7.1), the ties;  7. the functions of (7.1), `section6`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.deprecated false

open Finset MeasureTheory Matrix
open scoped BigOperators Classical
open NewLeanP5 ShipGas

namespace PaperLean

namespace Sec6

noncomputable section

/-! ## 1. Alternating sums over subsets -/

section comb

variable {α : Type} [DecidableEq α]

/-- the alternating sum over the subsets of `J`. -/
def alt (J : Finset α) (f : Finset α → ℝ) : ℝ := ∑ K ∈ J.powerset, (-1) ^ (J \ K).card * f K

theorem alt_empty (f : Finset α → ℝ) : alt ∅ f = f ∅ := by simp [alt]

theorem alt_congr {J : Finset α} {f g : Finset α → ℝ} (h : ∀ K, K ⊆ J → f K = g K) : alt J f = alt J g :=
  Finset.sum_congr rfl fun K hK => by rw [h K (Finset.mem_powerset.mp hK)]

theorem alt_sub (J : Finset α) (f g : Finset α → ℝ) : alt J (fun K => f K - g K) = alt J f - alt J g := by
  simp only [alt, mul_sub, Finset.sum_sub_distrib]

theorem alt_add (J : Finset α) (f g : Finset α → ℝ) : alt J (fun K => f K + g K) = alt J f + alt J g := by
  simp only [alt, mul_add, Finset.sum_add_distrib]

theorem alt_sum {ι : Type} (s : Finset ι) (J : Finset α) (f : ι → Finset α → ℝ) :
    alt J (fun K => ∑ i ∈ s, f i K) = ∑ i ∈ s, alt J (f i) := by
  simp only [alt, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem alt_insert {J : Finset α} {c : α} (hc : c ∉ J) (f : Finset α → ℝ) :
    alt (insert c J) f = alt J (fun K => f (insert c K)) - alt J f := by
  unfold alt
  rw [Finset.sum_powerset_insert hc, add_comm, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun K hK => ?_
    have hK := Finset.mem_powerset.mp hK
    have : insert c J \ insert c K = J \ K := by
      ext z
      simp only [Finset.mem_sdiff, Finset.mem_insert]
      constructor
      · rintro ⟨h | h, h'⟩
        · exact absurd (Or.inl h) h'
        · exact ⟨h, fun h2 => h' (Or.inr h2)⟩
      · rintro ⟨h, h'⟩
        refine ⟨Or.inr h, ?_⟩
        rintro (rfl | h2)
        · exact hc h
        · exact h' h2
    rw [this]
  · refine Finset.sum_congr rfl fun K hK => ?_
    have hK := Finset.mem_powerset.mp hK
    have : insert c J \ K = insert c (J \ K) := Finset.insert_sdiff_of_notMem _ fun h => hc (hK h)
    rw [this, Finset.card_insert_of_notMem fun h => hc (Finset.mem_sdiff.mp h).1, pow_succ]
    ring

theorem alt_union {J₁ J₂ : Finset α} (h : Disjoint J₁ J₂) : ∀ f : Finset α → ℝ,
    alt (J₁ ∪ J₂) f = alt J₁ fun K₁ => alt J₂ fun K₂ => f (K₁ ∪ K₂) := by
  induction J₁ using Finset.induction_on with
  | empty => intro f; rw [alt_empty]; simp
  | @insert c J₁ hc ih =>
    intro f
    obtain ⟨h1, h2⟩ := Finset.disjoint_insert_left.mp h
    have hc' : c ∉ J₁ ∪ J₂ := by simp [hc, h1]
    rw [Finset.insert_union, alt_insert hc', alt_insert hc, ih h2, ih h2]
    simp only [Finset.insert_union]

/-- the inversion. -/
theorem alt_mobius (σ : Finset α) : ∀ f : Finset α → ℝ, ∑ J ∈ σ.powerset, alt J f = f σ := by
  induction σ using Finset.induction_on with
  | empty => intro f; simp [alt_empty]
  | @insert c σ hc ih =>
    intro f
    rw [Finset.sum_powerset_insert hc, ← ih (fun K => f (insert c K)), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun J hJ => ?_
    rw [alt_insert fun h => hc (Finset.mem_powerset.mp hJ h)]
    ring

theorem abs_alt_le {J : Finset α} {f : Finset α → ℝ} {B : ℝ} (h : ∀ K, K ⊆ J → |f K| ≤ B) : |alt J f| ≤ 2 ^ J.card * B := by
  unfold alt
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have := Finset.sum_le_card_nsmul J.powerset (fun K => |(-1) ^ (J \ K).card * f K|) B fun K hK => by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact h K (Finset.mem_powerset.mp hK)
  rw [nsmul_eq_mul, Finset.card_powerset] at this
  exact_mod_cast this

/-- all elements of `S` one after the other. -/
theorem telescope (S : Finset α) : ∃ T : α → Finset α, (∀ z ∈ S, T z ⊆ S ∧ z ∉ T z) ∧
    ∀ G : Finset α → ℝ, G S - G ∅ = ∑ z ∈ S, (G (insert z (T z)) - G (T z)) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨fun _ => ∅, by simp, fun G => by simp⟩
  | @insert a S ha ih =>
    obtain ⟨T, h1, h2⟩ := ih
    refine ⟨fun z => if z = a then S else T z, ?_, ?_⟩
    · intro z hz
      by_cases h : z = a
      · subst h
        simp only [ite_true]
        exact ⟨Finset.subset_insert _ _, ha⟩
      · simp only [h, ite_false]
        have := h1 z ((Finset.mem_insert.mp hz).resolve_left h)
        exact ⟨this.1.trans (Finset.subset_insert _ _), this.2⟩
    · intro G
      rw [Finset.sum_insert ha]
      have : ∑ z ∈ S, (G (insert z (if z = a then S else T z)) - G (if z = a then S else T z)) =
          ∑ z ∈ S, (G (insert z (T z)) - G (T z)) :=
        Finset.sum_congr rfl fun z hz => by rw [if_neg (ne_of_mem_of_not_mem hz ha)]
      rw [this, ← h2 G]
      simp

end comb

/-! ## 2. Choices of one cube in each set -/

section trans

variable {R : ℕ} [NeZero R] {C : Type} [DecidableEq C] (S : C → Finset (Cube R))

theorem mem_transv {J : Finset C} {q : Finset (Cube R)} : q ∈ transv S J ↔ q ⊆ J.biUnion S ∧ ∀ c ∈ J, (q ∩ S c).card = 1 := by
  simp [transv]

theorem transv_empty : transv S ∅ = {∅} := by
  ext q
  rw [mem_transv, Finset.mem_singleton]
  simp

/-- the choice for one more set. -/
theorem transv_insert {J : Finset C} {c : C} (hc : c ∉ J) (hd : ∀ c' ∈ J, Disjoint (S c) (S c')) (F : Finset (Cube R) → ℝ) :
    ∑ q ∈ transv S (insert c J), F q = ∑ y ∈ S c, ∑ q ∈ transv S J, F (insert y q) := by
  have hJ : ∀ q ∈ transv S J, ∀ z ∈ S c, z ∉ q := by
    intro q hq z hz hzq
    obtain ⟨c', hc', hz'⟩ := Finset.mem_biUnion.mp (((mem_transv S).mp hq).1 hzq)
    exact Finset.disjoint_left.mp (hd c' hc') hz hz'
  have hcap : ∀ q ∈ transv S J, ∀ y ∈ S c, insert y q ∩ S c = {y} := by
    intro q hq y hy
    ext z
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h | h, h'⟩
      · exact h
      · exact absurd h (hJ q hq z h')
    · rintro rfl
      exact ⟨Or.inl rfl, hy⟩
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_nbij (fun p => insert p.1 p.2) ?_ ?_ ?_ fun _ _ => rfl
  · rintro ⟨y, q⟩ hp
    obtain ⟨hy, hq⟩ := Finset.mem_product.mp hp
    have hq' := (mem_transv S).mp hq
    refine (mem_transv S).mpr ⟨?_, fun c' hc' => ?_⟩
    · rw [Finset.biUnion_insert]
      exact Finset.insert_subset (Finset.mem_union_left _ hy) (hq'.1.trans Finset.subset_union_right)
    · rcases Finset.mem_insert.mp hc' with rfl | h
      · rw [hcap q hq y hy]; exact Finset.card_singleton y
      · have : insert y q ∩ S c' = q ∩ S c' := Finset.insert_inter_of_notMem fun h' => Finset.disjoint_left.mp (hd c' h) hy h'
        rw [this]
        exact hq'.2 c' h
  · rintro ⟨y, q⟩ hp ⟨y', q'⟩ hp' h
    obtain ⟨hy, hq⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hp)
    obtain ⟨hy', hq'⟩ := Finset.mem_product.mp (Finset.mem_coe.mp hp')
    have h : insert y q = insert y' q' := h
    have h1 : y = y' := by
      have := hcap q hq y hy
      rw [h, hcap q' hq' y' hy'] at this
      exact (Finset.singleton_injective this).symm
    subst h1
    have : q = q' := by
      rw [← Finset.erase_insert (hJ q hq y hy), h, Finset.erase_insert (hJ q' hq' y hy')]
    rw [this]
  · intro q hq
    have hq := (mem_transv S).mp (Finset.mem_coe.mp hq)
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp (hq.2 c (Finset.mem_insert_self c J))
    have hy1 : y ∈ q ∩ S c := by rw [hy]; exact Finset.mem_singleton_self y
    obtain ⟨hyq, hyS⟩ := Finset.mem_inter.mp hy1
    refine ⟨(y, q.erase y), Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨hyS, (mem_transv S).mpr ⟨fun z hz => ?_, fun c' hc' => ?_⟩⟩), ?_⟩
    · obtain ⟨hzy, hzq⟩ := Finset.mem_erase.mp hz
      obtain ⟨c', hc', hz'⟩ := Finset.mem_biUnion.mp (hq.1 hzq)
      rcases Finset.mem_insert.mp hc' with rfl | h
      · exact absurd (Finset.mem_singleton.mp (hy ▸ Finset.mem_inter.mpr ⟨hzq, hz'⟩)) hzy
      · exact Finset.mem_biUnion.mpr ⟨c', h, hz'⟩
    · have : q.erase y ∩ S c' = q ∩ S c' := by
        ext z
        simp only [Finset.mem_inter, Finset.mem_erase]
        constructor
        · rintro ⟨⟨_, h⟩, h'⟩; exact ⟨h, h'⟩
        · rintro ⟨h, h'⟩
          refine ⟨⟨?_, h⟩, h'⟩
          rintro rfl
          exact Finset.disjoint_left.mp (hd c' hc') hyS h'
      rw [this]
      exact hq.2 c' (Finset.mem_insert_of_mem hc')
    · exact Finset.insert_erase hyq

end trans

/-! ## 3. Graphs -/

section graphs

variable {R : ℕ} [NeZero R]

theorem netLen_graph {X : Finset (Cube R)} (hX : X.Nonempty) (Q : Finset (Cube R)) :
    ∃ G : Finset (Cube R × Cube R), ∑ e ∈ G, dT e.1 e.2 = netLen X Q ∧
      ∀ z ∈ Q, ∃ y ∈ X, Relation.ReflTransGen (fun s t => (s, t) ∈ G ∨ (t, s) ∈ G ∨ (s ∈ X ∧ t ∈ X)) y z := by
  obtain ⟨y, hy⟩ := hX
  have h : {n | ∃ G : Finset (Cube R × Cube R), ∑ e ∈ G, dT e.1 e.2 = n ∧
      ∀ z ∈ Q, ∃ y ∈ X, Relation.ReflTransGen (fun s t => (s, t) ∈ G ∨ (t, s) ∈ G ∨ (s ∈ X ∧ t ∈ X)) y z}.Nonempty :=
    ⟨_, univ, rfl, fun z _ => ⟨y, hy, Relation.ReflTransGen.single (Or.inl (Finset.mem_univ _))⟩⟩
  exact Nat.sInf_mem h

theorem netLen_le_of {X Q : Finset (Cube R)} (G : Finset (Cube R × Cube R))
    (h : ∀ z ∈ Q, ∃ y ∈ X, Relation.ReflTransGen (fun s t => (s, t) ∈ G ∨ (t, s) ∈ G ∨ (s ∈ X ∧ t ∈ X)) y z) :
    netLen X Q ≤ ∑ e ∈ G, dT e.1 e.2 := Nat.sInf_le ⟨G, rfl, h⟩

/-- a cube of `X` costs nothing. -/
theorem netLen_insert {X : Finset (Cube R)} {y : Cube R} (hy : y ∈ X) (Q : Finset (Cube R)) : netLen X (insert y Q) ≤ netLen X Q := by
  obtain ⟨G, h1, h2⟩ := netLen_graph ⟨y, hy⟩ Q
  rw [← h1]
  refine netLen_le_of G fun z hz => ?_
  rcases Finset.mem_insert.mp hz with rfl | h
  · exact ⟨z, hy, Relation.ReflTransGen.refl⟩
  · exact h2 z h

theorem netLen_empty (X : Finset (Cube R)) : netLen X ∅ = 0 :=
  Nat.le_zero.mp ((netLen_le_of (X := X) (Q := ∅) ∅ (by simp)).trans (by simp))

/-- the tree of `Q` from the network of `Q` and the tree of `X`. -/
theorem treeLen_le {X : Finset (Cube R)} (hX : X.Nonempty) (Q : Finset (Cube R)) : treeLen Q ≤ netLen X Q + treeLen X := by
  obtain ⟨G₁, h1, h2⟩ := netLen_graph hX Q
  obtain ⟨G₂, h3, h4⟩ := Sec8.treeLen_graph X
  have hp : ∀ {y z}, Relation.ReflTransGen (fun s t => (s, t) ∈ G₁ ∨ (t, s) ∈ G₁ ∨ (s ∈ X ∧ t ∈ X)) y z → Sec8.Cn (G₁ ∪ G₂) y z := by
    intro y z h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hs ih =>
      refine ih.trans ?_
      rcases hs with h | h | ⟨h, h'⟩
      · exact Relation.ReflTransGen.single (Or.inl (Finset.mem_union_left _ h))
      · exact Relation.ReflTransGen.single (Or.inr (Finset.mem_union_left _ h))
      · exact Sec8.Cn_mono Finset.subset_union_right (h4 _ h _ h')
  refine le_trans (Nat.sInf_le ⟨G₁ ∪ G₂, rfl, fun z hz z' hz' => ?_⟩) (?_ : ∑ e ∈ G₁ ∪ G₂, dT e.1 e.2 ≤ _)
  · obtain ⟨y, hy, hyz⟩ := h2 z hz
    obtain ⟨y', hy', hyz'⟩ := h2 z' hz'
    exact (Sec8.Cn_symm _ (hp hyz)).trans ((Sec8.Cn_mono Finset.subset_union_right (h4 _ hy _ hy')).trans (hp hyz'))
  · rw [← h1, ← h3]
    have := Finset.sum_union_inter (s₁ := G₁) (s₂ := G₂) (f := fun e : Cube R × Cube R => dT e.1 e.2)
    omega

/-- a cube of `Q` is not far from `X`. -/
theorem netLen_dist {X : Finset (Cube R)} (hX : X.Nonempty) {Q : Finset (Cube R)} {z : Cube R} (hz : z ∈ Q) :
    ∃ y ∈ X, dT z y ≤ 2 * netLen X Q := by
  obtain ⟨G, h1, h2⟩ := netLen_graph hX Q
  obtain ⟨y, hy, hyz⟩ := h2 z hz
  have hp : ∃ y' ∈ X, Sec8.Cn G y' z := by
    clear hz
    induction hyz with
    | refl => exact ⟨y, hy, Relation.ReflTransGen.refl⟩
    | tail _ hs ih =>
      obtain ⟨y', hy', h⟩ := ih
      rcases hs with h' | h' | ⟨_, h'⟩
      · exact ⟨y', hy', h.tail (Or.inl h')⟩
      · exact ⟨y', hy', h.tail (Or.inr h')⟩
      · exact ⟨_, h', Relation.ReflTransGen.refl⟩
  obtain ⟨y', hy', hc⟩ := hp
  refine ⟨y', hy', ?_⟩
  by_cases h : y' = z
  · subst h; rw [Sec8.dT_zero]; exact Nat.zero_le _
  obtain ⟨l, _, h4, h5⟩ := Sec8.tour_set dT Sec8.dT_zero Sec8.dT_symm Sec8.dT_tri G {y'} z fun w hw => by
    rw [Finset.mem_singleton.mp hw]; exact Sec8.Cn_symm _ hc
  have hl : y' ∈ l := by
    have : y' ∈ l.toFinset := by rw [h4]; simp [h]
    exact List.mem_toFinset.mp this
  have h6 := Sec8.plen_sublist dT Sec8.dT_tri (List.singleton_sublist.mpr hl) z
  have h7 : Sec8.plen dT z [y'] = dT z y' := by simp [Sec8.plen]
  rw [← h1]
  omega

end graphs

/-! ## 4. One local term -/

section terms

variable {R : ℕ} [NeZero R] {K : Comps R}

theorem W_disj {J : Finset K.C} (hJ : K.Sep J) {c c' : K.C} (hc : c ∈ J) (hc' : c' ∈ J) (h : c ≠ c') : Disjoint (K.W c) (K.W c') :=
  K.sep_disj _ _ (hJ c hc c' hc' h)

theorem Sep_mono {J J' : Finset K.C} (hJ : K.Sep J) (h : J' ⊆ J) : K.Sep J' := fun c hc c' hc' => hJ c (h hc) c' (h hc')

theorem WW_empty : K.WW ∅ = ∅ := Finset.biUnion_empty

theorem WW_insert (c : K.C) (J : Finset K.C) : K.WW (insert c J) = K.W c ∪ K.WW J := Finset.biUnion_insert

theorem WW_union (J J' : Finset K.C) : K.WW (J ∪ J') = K.WW J ∪ K.WW J' := Finset.union_biUnion

theorem WW_mono {J J' : Finset K.C} (h : J ⊆ J') : K.WW J ⊆ K.WW J' := Finset.biUnion_subset_biUnion_of_subset_left _ h

theorem W_sub_WW {J : Finset K.C} {c : K.C} (h : c ∈ J) : K.W c ⊆ K.WW J := Finset.subset_biUnion_of_mem K.W h

/-- the difference over the presence of the components of `Jz` (absent: labels `0`), of those of `Jh` (absent: labels kept), and over the
    labels of the cubes of `B`; the components of `K₁` are present, the labels over `U` are kept. -/
def MM (Φ : Finset K.C → Finset (Cube R) → ℝ) (K₁ Jz Jh : Finset K.C) (B U : Finset (Cube R)) : ℝ :=
  alt Jz fun Kz => alt Jh fun Kh => alt B fun B' => Φ (K₁ ∪ (Kz ∪ Kh)) (U ∪ (K.WW Kz ∪ B'))

/-- one component goes from `Jz` to `Jh`; the rest is a sum over the cubes of `𝒲(c)`. -/
theorem MM_step (Φ : Finset K.C → Finset (Cube R) → ℝ) {c : K.C} {Jz Jh : Finset K.C} (h1 : c ∉ Jz) (h2 : c ∉ Jh) (N : Finset (Cube R))
    (hN : N ⊆ K.W c) (hΦ : ∀ K' U, Φ K' (U ∪ N) = Φ K' U) (K₁ : Finset K.C) (B U : Finset (Cube R)) (hB : Disjoint B (K.W c)) :
    ∃ T : Cube R → Finset (Cube R), (∀ z ∈ K.W c \ N, T z ⊆ K.W c \ N ∧ z ∉ T z) ∧
      MM Φ K₁ (insert c Jz) Jh B U = MM Φ K₁ Jz (insert c Jh) B (U ∪ K.W c) +
        ∑ z ∈ K.W c \ N, MM Φ K₁ Jz Jh (insert z B) (U ∪ T z) := by
  obtain ⟨T, hT1, hT2⟩ := telescope (K.W c \ N)
  refine ⟨T, hT1, ?_⟩
  have e1 : MM Φ K₁ (insert c Jz) Jh B U = alt Jz fun Kz => alt Jh fun Kh => alt B fun B' =>
      Φ (K₁ ∪ (insert c Kz ∪ Kh)) (U ∪ (K.WW (insert c Kz) ∪ B')) - Φ (K₁ ∪ (Kz ∪ Kh)) (U ∪ (K.WW Kz ∪ B')) := by
    unfold MM
    rw [alt_insert h1]
    simp only [alt_sub]
  have e2 : MM Φ K₁ Jz (insert c Jh) B (U ∪ K.W c) = alt Jz fun Kz => alt Jh fun Kh => alt B fun B' =>
      Φ (K₁ ∪ (Kz ∪ insert c Kh)) (U ∪ K.W c ∪ (K.WW Kz ∪ B')) - Φ (K₁ ∪ (Kz ∪ Kh)) (U ∪ K.W c ∪ (K.WW Kz ∪ B')) := by
    unfold MM
    simp only [alt_insert h2, alt_sub]
  have e3 : ∀ z ∈ K.W c \ N, MM Φ K₁ Jz Jh (insert z B) (U ∪ T z) = alt Jz fun Kz => alt Jh fun Kh => alt B fun B' =>
      Φ (K₁ ∪ (Kz ∪ Kh)) (U ∪ T z ∪ (K.WW Kz ∪ insert z B')) - Φ (K₁ ∪ (Kz ∪ Kh)) (U ∪ T z ∪ (K.WW Kz ∪ B')) := by
    intro z hz
    have hzB : z ∉ B := fun h => Finset.disjoint_left.mp hB h (Finset.mem_sdiff.mp hz).1
    unfold MM
    simp only [alt_insert hzB, alt_sub]
  rw [e1, e2, Finset.sum_congr rfl e3]
  simp only [← alt_sum, ← alt_add]
  refine alt_congr fun Kz _ => alt_congr fun Kh _ => alt_congr fun B' _ => ?_
  have h3 := hT2 fun V => Φ (K₁ ∪ (Kz ∪ Kh)) (U ∪ V ∪ (K.WW Kz ∪ B'))
  have h4 : Φ (K₁ ∪ (insert c Kz ∪ Kh)) (U ∪ (K.WW (insert c Kz) ∪ B')) = Φ (K₁ ∪ (Kz ∪ insert c Kh)) (U ∪ K.W c ∪ (K.WW Kz ∪ B')) := by
    congr 1
    · ext c'; simp only [Finset.mem_union, Finset.mem_insert]; tauto
    · rw [WW_insert]; ext z; simp only [Finset.mem_union]; tauto
  have h5 : Φ (K₁ ∪ (Kz ∪ Kh)) (U ∪ K.W c ∪ (K.WW Kz ∪ B')) = Φ (K₁ ∪ (Kz ∪ Kh)) (U ∪ (K.W c \ N) ∪ (K.WW Kz ∪ B')) := by
    rw [← hΦ _ (U ∪ (K.W c \ N) ∪ (K.WW Kz ∪ B'))]
    congr 1
    ext z
    have := @hN z
    simp only [Finset.mem_union, Finset.mem_sdiff]
    tauto
  have h6 : ∑ z ∈ K.W c \ N, (Φ (K₁ ∪ (Kz ∪ Kh)) (U ∪ T z ∪ (K.WW Kz ∪ insert z B')) - Φ (K₁ ∪ (Kz ∪ Kh)) (U ∪ T z ∪ (K.WW Kz ∪ B'))) =
      ∑ z ∈ K.W c \ N, (Φ (K₁ ∪ (Kz ∪ Kh)) (U ∪ insert z (T z) ∪ (K.WW Kz ∪ B')) - Φ (K₁ ∪ (Kz ∪ Kh)) (U ∪ T z ∪ (K.WW Kz ∪ B'))) := by
    refine Finset.sum_congr rfl fun z _ => ?_
    congr 2
    ext y; simp only [Finset.mem_union, Finset.mem_insert]; tauto
  rw [h4, h5, h6, ← h3, Finset.union_empty]
  ring

/-- the value of the term `t` in the structure `K'` with the labels over `U`. -/
def Ph (L : Local K) (t : L.T) (x : A0Var R → ℝ) (w : ∀ c, K.Om c) (K' : Finset K.C) (U : Finset (Cube R)) : ℝ := L.V t K' (onC U x) w

theorem Ph_removed (L : Local K) (t : L.T) (x : A0Var R → ℝ) (w : ∀ c, K.Om c) (N : Finset (Cube R)) (hN : ∀ u, own u ∈ N → x u = 0)
    (K' : Finset K.C) (U : Finset (Cube R)) : Ph L t x w K' (U ∪ N) = Ph L t x w K' U := by
  unfold Ph
  congr 1
  funext u
  unfold onC
  by_cases h : own u ∈ N
  · simp [hN u h]
  · simp [h]

theorem MM_base (L : Local K) (t : L.T) (x : A0Var R → ℝ) (w : ∀ c, K.Om c) (K₁ Jh : Finset K.C) (B U : Finset (Cube R)) (hUB : Disjoint U B)
    (hx0 : ∀ c ∈ Jh, ∀ u, own u ∈ L.Rm c → x u = 0) :
    MM (Ph L t x w) K₁ ∅ Jh B U = L.mixed t K₁ Jh B (onC (U ∪ B) x) w := by
  unfold MM Local.mixed
  rw [alt_empty]
  unfold alt
  refine Finset.sum_congr rfl fun Kh hKh => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun B' hB' => ?_
  rw [pow_add, mul_assoc]
  congr 2
  unfold Ph
  rw [Finset.empty_union, WW_empty]
  beta_reduce
  rw [Finset.empty_union]
  congr 1
  funext u
  unfold onC
  by_cases h : own u ∈ L.RR (Jh \ Kh)
  · obtain ⟨c, hc, hu⟩ := Finset.mem_biUnion.mp h
    simp [hx0 c (Finset.mem_sdiff.mp hc).1 u hu]
  · have hB1 : own u ∈ B' → own u ∈ B := fun h => Finset.mem_powerset.mp hB' h
    have hd : own u ∈ U → own u ∉ B := fun h1 h2 => Finset.disjoint_left.mp hUB h1 h2
    by_cases h1 : own u ∈ U ∪ B'
    · have h2 : own u ∈ U ∪ B := by simp only [Finset.mem_union] at h1 ⊢; tauto
      have h3 : own u ∈ univ \ (L.RR (Jh \ Kh) ∪ (B \ B')) := by
        simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and] at h1 ⊢; tauto
      rw [if_pos h1, if_pos h3, if_pos h2]
    · rw [if_neg h1]
      by_cases h2 : own u ∈ U ∪ B
      · have h3 : own u ∉ univ \ (L.RR (Jh \ Kh) ∪ (B \ B')) := by
          simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and] at h1 h2 ⊢; tauto
        rw [if_neg h3]
      · rw [if_neg h2, ite_self]

variable {adm : Finset K.C → (A0Var R → ℝ) → (∀ c, K.Om c) → Prop} {P C₀ θ c₀ κ : ℝ}

theorem onC_abs_le (hP : 0 ≤ P) {x : A0Var R → ℝ} (hx : ∀ u, |x u| ≤ P) (U : Finset (Cube R)) (u : A0Var R) : |onC U x u| ≤ P := by
  unfold onC
  split_ifs
  · exact hx u
  · simpa using hP

theorem adm_onC (hA : IsAdm K P adm) {J J' : Finset K.C} (hJ : J' ⊆ J) {x : A0Var R → ℝ} {w : ∀ c, K.Om c} (h : adm J x w) {U : Finset (Cube R)}
    (hU : K.WW J' ⊆ U) : adm J' (onC U x) w := by
  refine hA.congr J' x _ w w (fun u hu => ?_) (fun _ _ => rfl) (hA.mono J J' x w hJ h)
  have : own u ∈ K.WW J' := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hu).1).2
  unfold onC
  rw [if_pos (hU this)]

/-- the weight of a set of cubes for one term. -/
def bb (L : Local K) (c₀ : ℝ) (J : Finset K.C) (t : L.T) (Q : Finset (Cube R)) : ℝ := Real.exp (-c₀ * (netLen (L.X t) Q : ℝ)) * L.k J t

theorem bb_nonneg (L : Local K) (c₀ : ℝ) (J : Finset K.C) (t : L.T) (Q : Finset (Cube R)) : 0 ≤ bb L c₀ J t Q :=
  mul_nonneg (Real.exp_pos _).le (L.k_nonneg _ _)

set_option maxHeartbeats 1000000 in
/-- the bound of the differences: every component is reached at one of its cubes. -/
theorem MM_bound {L : Local K} (hH : L.Hyp adm P C₀ θ c₀ κ) (hA : IsAdm K P adm) (hP : 0 ≤ P) (hC₀ : 0 ≤ C₀) {C : ℝ} (hC : C₀ ≤ C) (hC1 : 1 ≤ C)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {J : Finset K.C} (hJ : K.Sep J) (t : L.T) (w : ∀ c, K.Om c) {x : A0Var R → ℝ}
    (hx0 : ∀ c ∈ J, ∀ u, own u ∈ L.Rm c → x u = 0) (hxP : ∀ u, |x u| ≤ P) (hadm : adm J x w) (K₁ : Finset K.C) (Jz : Finset K.C) :
    ∀ (Jh : Finset K.C) (B U : Finset (Cube R)), K₁ ∪ (Jz ∪ Jh) ⊆ J → Disjoint K₁ (Jz ∪ Jh) → Disjoint Jz Jh →
      (∀ c ∈ Jz ∪ Jh, Disjoint (L.X t) (K.W c)) → Disjoint B (K.WW (K₁ ∪ (Jz ∪ Jh))) → Disjoint U B → Disjoint U (K.WW Jz) →
      K.WW (K₁ ∪ Jh) ⊆ U → ((Jz ∪ Jh).Nonempty ∨ B.Nonempty) →
      |MM (Ph L t x w) K₁ Jz Jh B U| ≤ ∑ q ∈ transv K.W Jz, ∑ q' ∈ transv L.Rm Jh,
        C ^ (Jz.card + Jh.card) * θ ^ B.card * bb L c₀ J t (B ∪ (q ∪ q')) := by
  induction Jz using Finset.induction_on with
  | empty =>
    intro Jh B U h1 h2 _ h4 h5 h6 _ h8 h9
    rw [Finset.empty_union] at h1 h2 h4 h5 h9
    rw [MM_base L t x w K₁ Jh B U h6 fun c hc => hx0 c (h1 (Finset.mem_union_right _ hc)), transv_empty, Finset.sum_singleton]
    refine (hH.mixed t J K₁ Jh B hJ h1 h2 h4 h5 h9 _ w (onC_abs_le hP hxP _)
      (adm_onC hA h1 hadm (h8.trans Finset.subset_union_left))).trans ?_
    refine Finset.sum_le_sum fun q' _ => ?_
    rw [Finset.empty_union, Finset.card_empty, zero_add, bb, mul_assoc (C₀ ^ Jh.card * θ ^ B.card)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hC₀ hC _) (pow_nonneg hθ0 _)) (bb_nonneg L c₀ J t _)
  | @insert c Jz hc ih =>
    intro Jh B U h1 h2 h3 h4 h5 h6 h7 h8 h9
    obtain ⟨h3a, h3b⟩ := Finset.disjoint_insert_left.mp h3
    have hcJ : c ∈ J := h1 (by simp)
    have hcK : c ∉ K₁ := fun h => Finset.disjoint_left.mp h2 h (by simp)
    have hBW : Disjoint B (K.W c) := h5.mono_right (W_sub_WW (by simp))
    have hUW : Disjoint U (K.W c) := h7.mono_right (W_sub_WW (by simp))
    have hsub : K₁ ∪ (Jz ∪ Jh) ⊆ K₁ ∪ (insert c Jz ∪ Jh) :=
      Finset.union_subset_union_right (Finset.union_subset_union_left (Finset.subset_insert _ _))
    have hcn : c ∉ K₁ ∪ (Jz ∪ Jh) := by simp [hcK, hc, h3a]
    have hWc : Disjoint (K.W c) (K.WW (K₁ ∪ (Jz ∪ Jh))) := by
      refine (Finset.disjoint_biUnion_right _ _ _).mpr fun c' hc' => ?_
      exact W_disj hJ hcJ (h1 (hsub hc')) fun h => hcn (h ▸ hc')
    have hsub2 : Jz ⊆ K₁ ∪ (Jz ∪ Jh) := Finset.subset_union_left.trans Finset.subset_union_right
    obtain ⟨T, hT1, hT2⟩ := MM_step (Ph L t x w) hc h3a (L.Rm c) (L.Rm_sub c)
      (fun K' U => Ph_removed L t x w _ (hx0 c hcJ) K' U) K₁ B U hBW
    rw [hT2]
    refine (abs_add_le _ _).trans ?_
    have hins : Jz ∪ insert c Jh = insert c Jz ∪ Jh := by
      ext; simp only [Finset.mem_union, Finset.mem_insert]; tauto
    have hd1 : ∀ c' ∈ Jz, Disjoint (K.W c) (K.W c') := fun c' hc' => hWc.mono_right (W_sub_WW (hsub2 hc'))
    have hd2 : ∀ c' ∈ Jh, Disjoint (L.Rm c) (L.Rm c') := fun c' hc' =>
      (hWc.mono_right (W_sub_WW (by simp [hc']))).mono (L.Rm_sub c) (L.Rm_sub c')
    -- the common form of the two bounds
    set E : Cube R → ℝ := fun y => ∑ q ∈ transv K.W Jz, ∑ q' ∈ transv L.Rm Jh,
      C ^ ((insert c Jz).card + Jh.card) * θ ^ B.card * bb L c₀ J t (B ∪ (insert y q ∪ q')) with hE
    have hgoal : ∑ q ∈ transv K.W (insert c Jz), ∑ q' ∈ transv L.Rm Jh,
        C ^ ((insert c Jz).card + Jh.card) * θ ^ B.card * bb L c₀ J t (B ∪ (q ∪ q')) = ∑ y ∈ K.W c, E y :=
      transv_insert K.W hc hd1 _
    rw [hgoal, ← Finset.sum_sdiff (L.Rm_sub c), add_comm]
    refine add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z hz => ?_)) ?_
    · -- the labels of one cube of `𝒲(c)`
      obtain ⟨hzW, _⟩ := Finset.mem_sdiff.mp hz
      obtain ⟨hTz, hzT⟩ := hT1 z hz
      have hTW : T z ⊆ K.W c := hTz.trans Finset.sdiff_subset
      have hzB : z ∉ B := fun h => Finset.disjoint_left.mp hBW h hzW
      refine (ih Jh (insert z B) (U ∪ T z) (hsub.trans h1) (h2.mono_right (Finset.union_subset_union_left (Finset.subset_insert _ _))) h3b
        (fun c' hc' => h4 c' (Finset.union_subset_union_left (Finset.subset_insert _ _) hc')) ?_ ?_ ?_ (h8.trans Finset.subset_union_left)
        (Or.inr (Finset.insert_nonempty _ _))).trans ?_
      · exact Finset.disjoint_insert_left.mpr ⟨fun h => Finset.disjoint_left.mp hWc hzW h, h5.mono_right (WW_mono hsub)⟩
      · refine Finset.disjoint_insert_right.mpr ⟨fun h => ?_, Finset.disjoint_union_left.mpr ⟨h6, (hBW.mono_right hTW).symm⟩⟩
        rcases Finset.mem_union.mp h with h | h
        · exact Finset.disjoint_left.mp hUW h hzW
        · exact hzT h
      · exact Finset.disjoint_union_left.mpr ⟨h7.mono_right (WW_mono (Finset.subset_insert _ _)), (hWc.mono_left hTW).mono_right (WW_mono hsub2)⟩
      · refine Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun q' _ => ?_
        have e : insert z B ∪ (q ∪ q') = B ∪ (insert z q ∪ q') := by
          ext; simp only [Finset.mem_union, Finset.mem_insert]; tauto
        rw [e, Finset.card_insert_of_notMem hzB, Finset.card_insert_of_notMem hc]
        refine mul_le_mul_of_nonneg_right ?_ (bb_nonneg L c₀ J t _)
        refine mul_le_mul (pow_le_pow_right₀ hC1 (by omega)) (pow_le_pow_of_le_one hθ0 hθ1 (by omega)) (pow_nonneg hθ0 _)
          (pow_nonneg (zero_le_one.trans hC1) _)
    · -- the component itself
      refine (ih (insert c Jh) B (U ∪ K.W c) (hins ▸ h1) (hins ▸ h2) (Finset.disjoint_insert_right.mpr ⟨hc, h3b⟩) (hins ▸ h4) (hins ▸ h5)
        (Finset.disjoint_union_left.mpr ⟨h6, hBW.symm⟩)
        (Finset.disjoint_union_left.mpr ⟨h7.mono_right (WW_mono (Finset.subset_insert _ _)), hWc.mono_right (WW_mono hsub2)⟩) ?_
        (Or.inl (by simp))).trans (le_of_eq ?_)
      · rw [Finset.union_insert, WW_insert, Finset.union_comm]
        exact Finset.union_subset_union_left h8
      · refine Eq.trans ?_ Finset.sum_comm
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [transv_insert L.Rm h3a hd2]
        refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun q' _ => ?_
        have e : B ∪ (q ∪ insert y q') = B ∪ (insert y q ∪ q') := by
          ext; simp only [Finset.mem_union, Finset.mem_insert]; tauto
        rw [e, Finset.card_insert_of_notMem hc, Finset.card_insert_of_notMem h3a]
        congr 3
        omega

end terms

/-! ## 5. The local terms of `g(J, A)` and their sum -/

section sums

variable {R : ℕ} [NeZero R] {K : Comps R} {adm : Finset K.C → (A0Var R → ℝ) → (∀ c, K.Om c) → Prop} {P C₀ θ c₀ κ : ℝ}

/-- the term `t` of `g(J, A)`. -/
def gt (L : Local K) (t : L.T) (J : Finset K.C) (A : Finset (Cube R)) (x : A0Var R → ℝ) (w : ∀ c, K.Om c) : ℝ :=
  alt J fun K' => alt A fun A' => Ph L t x w K' (K.WW K' ∪ A')

theorem bb_insert (L : Local K) (hc₀ : 0 ≤ c₀) (J : Finset K.C) (t : L.T) {y : Cube R} (hy : y ∈ L.X t) (Q : Finset (Cube R)) :
    bb L c₀ J t Q ≤ bb L c₀ J t (insert y Q) := by
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (L.k_nonneg _ _)
  have : (netLen (L.X t) (insert y Q) : ℝ) ≤ netLen (L.X t) Q := by exact_mod_cast netLen_insert hy Q
  nlinarith

/-- in a component that the support meets one takes a cube of the support. -/
theorem pick (L : Local K) (hc₀ : 0 ≤ c₀) (J : Finset K.C) (t : L.T) (A : Finset (Cube R)) (J₂ J₁ : Finset K.C) :
    K.Sep (J₁ ∪ J₂) → Disjoint J₁ J₂ → (∀ c ∈ J₁, ¬ Disjoint (L.X t) (K.W c)) →
      ∑ q ∈ transv K.W J₂, bb L c₀ J t (A ∪ q) ≤ ∑ q ∈ transv K.W (J₁ ∪ J₂), bb L c₀ J t (A ∪ q) := by
  induction J₁ using Finset.induction_on with
  | empty => intro _ _ _; rw [Finset.empty_union]
  | @insert c J₁ hc ih =>
    intro h1 h2 h3
    obtain ⟨h2a, h2b⟩ := Finset.disjoint_insert_left.mp h2
    rw [Finset.insert_union] at h1 ⊢
    have hcn : c ∉ J₁ ∪ J₂ := by simp [hc, h2a]
    refine (ih (Sep_mono h1 (Finset.subset_insert _ _)) h2b fun c' hc' => h3 c' (Finset.mem_insert_of_mem hc')).trans ?_
    rw [transv_insert K.W hcn fun c' hc' => W_disj h1 (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hc') fun h => hcn (h ▸ hc')]
    obtain ⟨y, hyX, hyW⟩ := Finset.not_disjoint_iff.mp (h3 c (Finset.mem_insert_self _ _))
    refine le_trans ?_ (Finset.single_le_sum (f := fun y => ∑ q ∈ transv K.W (J₁ ∪ J₂), bb L c₀ J t (A ∪ insert y q))
      (fun y _ => Finset.sum_nonneg fun q _ => bb_nonneg L c₀ J t _) hyW)
    refine Finset.sum_le_sum fun q _ => ?_
    rw [Finset.union_insert]
    exact bb_insert L hc₀ J t hyX _

/-- the bound of one term, for labels that are put to `0` where the term does not read them. -/
theorem gt_bound {L : Local K} (hH : L.Hyp adm P C₀ θ c₀ κ) (hA : IsAdm K P adm) (hP : 0 ≤ P) (hC₀ : 0 ≤ C₀) {C : ℝ} (hC : C₀ ≤ C) (hC1 : 1 ≤ C)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hc₀ : 0 ≤ c₀) {J : Finset K.C} (hJ : K.Sep J) {A : Finset (Cube R)} (hAJ : Disjoint A (K.WW J))
    (h2 : A.Nonempty ∨ 2 ≤ J.card) (t : L.T) (w : ∀ c, K.Om c) {x : A0Var R → ℝ}
    (hx0 : ∀ c ∈ J, ∀ u, own u ∈ L.Rm c → x u = 0) (hxP : ∀ u, |x u| ≤ P) (hadm : adm J x w) :
    |gt L t J A x w| ≤ (2 * C) ^ J.card * θ ^ A.card * ∑ q ∈ transv K.W J, bb L c₀ J t (A ∪ q) := by
  have hC0 : 0 ≤ C := zero_le_one.trans hC1
  by_cases h : (J.filter fun c => Disjoint (L.X t) (K.W c)).Nonempty ∨ A.Nonempty
  · set J₁ := J.filter fun c => ¬ Disjoint (L.X t) (K.W c) with hJ₁
    set J₂ := J.filter fun c => Disjoint (L.X t) (K.W c) with hJ₂
    have h12 : J₁ ∪ J₂ = J := by
      ext c; simp only [hJ₁, hJ₂, Finset.mem_union, Finset.mem_filter]; tauto
    have hd : Disjoint J₁ J₂ := by
      rw [Finset.disjoint_left]
      intro c h1 h2
      exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have e : gt L t J A x w = alt J₁ fun K₁ => MM (Ph L t x w) K₁ J₂ ∅ A (K.WW K₁) := by
      unfold gt
      conv_lhs => rw [← h12]
      rw [alt_union hd]
      refine alt_congr fun K₁ _ => ?_
      unfold MM
      refine alt_congr fun K₂ _ => ?_
      rw [alt_empty]
      refine alt_congr fun A' _ => ?_
      rw [Finset.union_empty, WW_union, Finset.union_assoc]
    rw [e]
    refine (abs_alt_le fun K₁ hK₁ => MM_bound hH hA hP hC₀ hC hC1 hθ0 hθ1 hJ t w hx0 hxP hadm K₁ J₂ ∅ A (K.WW K₁) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_).trans ?_
    · rw [Finset.union_empty]
      exact h12 ▸ Finset.union_subset_union_left hK₁
    · rw [Finset.union_empty]
      exact hd.mono_left hK₁
    · exact Finset.disjoint_empty_right _
    · intro c hc
      rw [Finset.union_empty] at hc
      exact (Finset.mem_filter.mp hc).2
    · refine hAJ.mono_right (WW_mono ?_)
      rw [Finset.union_empty]
      exact h12 ▸ Finset.union_subset_union_left hK₁
    · exact (hAJ.mono_right (WW_mono (hK₁.trans (Finset.filter_subset _ _)))).symm
    · refine (Finset.disjoint_biUnion_left _ _ _).mpr fun c hc => (Finset.disjoint_biUnion_right _ _ _).mpr fun c' hc' => ?_
      refine W_disj hJ ((Finset.filter_subset _ _) (hK₁ hc)) ((Finset.filter_subset _ _) hc') ?_
      rintro rfl
      exact Finset.disjoint_left.mp hd (hK₁ hc) hc'
    · rw [Finset.union_empty]
    · rw [Finset.union_empty]
      exact h
    · rw [transv_empty]
      simp only [Finset.sum_singleton, Finset.union_empty, Finset.card_empty, add_zero]
      rw [← Finset.mul_sum, ← mul_assoc, ← mul_assoc]
      have h3 := pick L hc₀ J t A J₂ J₁ (h12.symm ▸ hJ) hd fun c hc => (Finset.mem_filter.mp hc).2
      rw [h12] at h3
      refine mul_le_mul (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hθ0 _)) h3
        (Finset.sum_nonneg fun q _ => bb_nonneg L c₀ J t _) (by positivity)
      rw [mul_pow]
      have h4 : J₁.card ≤ J.card := Finset.card_le_card (Finset.filter_subset _ _)
      have h5 : J₂.card ≤ J.card := Finset.card_le_card (Finset.filter_subset _ _)
      exact mul_le_mul (pow_le_pow_right₀ one_le_two h4) (pow_le_pow_right₀ hC1 h5) (by positivity) (by positivity)
  · obtain ⟨h3, h4⟩ := not_or.mp h
    have hA0 : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp h4
    subst hA0
    have h2 : 2 ≤ J.card := h2.resolve_left h4
    have h5 : ∀ c ∈ J, ¬ Disjoint (L.X t) (K.W c) := fun c hc hd => h3 ⟨c, Finset.mem_filter.mpr ⟨hc, hd⟩⟩
    have h6 : ∀ c ∈ J, ¬ L.X t ⊆ K.W c := by
      intro c hc hs
      obtain ⟨c', hc', hne⟩ := Finset.exists_mem_ne (by omega : 1 < J.card) c
      exact h5 c' hc' ((W_disj hJ hc hc' hne.symm).mono_left hs)
    have h7 : |gt L t J ∅ x w| ≤ 2 ^ J.card * L.k J t := by
      unfold gt
      refine abs_alt_le fun K' hK' => ?_
      rw [alt_empty]
      exact hH.value t J K' hJ hK' h6 _ w (onC_abs_le hP hxP _) (adm_onC hA hK' hadm Finset.subset_union_left)
    refine h7.trans ?_
    have h8 := pick L hc₀ J t ∅ ∅ J (by rw [Finset.union_empty]; exact hJ) (Finset.disjoint_empty_right _) h5
    rw [transv_empty, Finset.sum_singleton, Finset.union_empty, Finset.union_empty] at h8
    have h9 : bb L c₀ J t ∅ = L.k J t := by simp [bb, netLen_empty]
    rw [h9] at h8
    rw [Finset.card_empty, pow_zero, mul_one]
    refine mul_le_mul (pow_le_pow_left₀ (by norm_num) (by linarith) _) h8 (L.k_nonneg _ _) (by positivity)

/-- the sum over the local terms that reach a fixed set of cubes. -/
theorem sum_bb {L : Local K} (hH : L.Hyp adm P C₀ θ c₀ κ) (hC₀ : 0 ≤ C₀) {J : Finset K.C} (hJ : K.Sep J) {κ' Cl : ℝ} (hκ' : 0 < κ') (h1 : 2 * κ' ≤ c₀)
    (h2 : κ' ≤ κ) (hCl : ∀ x : Cube R, ∑ y, Real.exp (-(κ' / 2) * (dT x y : ℝ)) ≤ Cl) {Q : Finset (Cube R)} (hQ : Q.Nonempty) :
    ∑ t, bb L c₀ J t Q ≤ C₀ * Cl * Real.exp (-κ' * (treeLen Q : ℝ)) := by
  obtain ⟨z, hz⟩ := hQ
  set a : Cube R → ℝ := fun y => Real.exp (-(κ' / 2) * (dT z y : ℝ)) with ha
  set m : L.T → ℝ := fun t => L.k J t * Real.exp (κ * (((L.X t).card : ℝ) + (treeLen (L.X t) : ℝ))) with hm
  have hm0 : ∀ t, 0 ≤ m t := fun t => mul_nonneg (L.k_nonneg _ _) (Real.exp_pos _).le
  have ha0 : ∀ y, 0 ≤ a y := fun y => (Real.exp_pos _).le
  have h3 : ∀ t, bb L c₀ J t Q ≤ Real.exp (-κ' * (treeLen Q : ℝ)) * ∑ y, if y ∈ L.X t then a y * m t else 0 := by
    intro t
    obtain ⟨y, hy, hd⟩ := netLen_dist (L.X_ne t) hz
    have h4 : a y * m t ≤ ∑ y, if y ∈ L.X t then a y * m t else 0 := by
      have := Finset.single_le_sum (f := fun y => if y ∈ L.X t then a y * m t else 0) (s := univ)
        (fun y _ => by split_ifs; exacts [mul_nonneg (ha0 y) (hm0 t), le_rfl]) (Finset.mem_univ y)
      simpa [hy] using this
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le)
    have h5 : (dT z y : ℝ) ≤ 2 * (netLen (L.X t) Q : ℝ) := by exact_mod_cast hd
    have h6 : (treeLen Q : ℝ) ≤ netLen (L.X t) Q + treeLen (L.X t) := by exact_mod_cast treeLen_le (L.X_ne t) Q
    have h7 : (0 : ℝ) ≤ netLen (L.X t) Q := Nat.cast_nonneg _
    have h8 : (0 : ℝ) ≤ treeLen (L.X t) := Nat.cast_nonneg _
    have h9 : (0 : ℝ) ≤ (L.X t).card := Nat.cast_nonneg _
    rw [ha, hm, bb]
    dsimp only
    rw [mul_comm (L.k J t), ← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (L.k_nonneg _ _)
    have e1 := mul_le_mul_of_nonneg_left h6 hκ'.le
    have e2 := mul_le_mul_of_nonneg_left h5 (half_pos hκ').le
    have e3 := mul_le_mul_of_nonneg_right h1 h7
    have e4 := mul_le_mul_of_nonneg_right h2 h8
    have e5 := mul_nonneg (hκ'.le.trans h2) h9
    nlinarith
  refine (Finset.sum_le_sum fun t _ => h3 t).trans ?_
  rw [← Finset.mul_sum, mul_comm, Finset.sum_comm]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  have h4 : ∀ y : Cube R, (∑ t, if y ∈ L.X t then a y * m t else 0) ≤ a y * C₀ := by
    intro y
    rw [← Finset.sum_filter, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hH.sumk J hJ y) (ha0 y)
  refine (Finset.sum_le_sum fun y _ => h4 y).trans ?_
  rw [← Finset.sum_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (hCl z) hC₀

/-- what a term reads. -/
theorem gt_reads (L : Local K) (t : L.T) {J : Finset K.C} (hJ : K.Sep J) {A : Finset (Cube R)} (hAJ : Disjoint A (K.WW J))
    {x x' : A0Var R → ℝ} {w w' : ∀ c, K.Om c} (hx : ∀ u ∈ lab (K.WW J ∪ A) \ K.HH J, x u = x' u) (hw : ∀ c ∈ J, w c = w' c) :
    gt L t J A x w = gt L t J A x' w' := by
  refine alt_congr fun K' hK' => alt_congr fun A' hA' => ?_
  unfold Ph
  rw [L.V_w t K' _ w w' fun c hc => hw c (hK' hc)]
  refine L.V_x t K' _ _ w' fun u hu => ?_
  unfold onC
  split_ifs with h
  · refine hx u (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, fun hu' => ?_⟩)
    · exact Finset.union_subset_union (WW_mono hK') hA' h
    · obtain ⟨c, hc, hcu⟩ := Finset.mem_biUnion.mp hu'
      have huW : own u ∈ K.W c := (Finset.mem_filter.mp (K.H_sub c hcu)).2
      rcases Finset.mem_union.mp h with h | h
      · obtain ⟨c', hc', h'⟩ := Finset.mem_biUnion.mp h
        by_cases hcc : c = c'
        · subst hcc
          exact hu (Finset.mem_biUnion.mpr ⟨c, hc', hcu⟩)
        · exact Finset.disjoint_left.mp (W_disj hJ hc (hK' hc') hcc) huW h'
      · exact Finset.disjoint_left.mp hAJ (hA' h) (W_sub_WW hc huW)
  · rfl

/-- `g(J, A)`. -/
def gg (L : Local K) (J : Finset K.C) (A : Finset (Cube R)) (x : A0Var R → ℝ) (w : ∀ c, K.Om c) : ℝ := ∑ t, gt L t J A x w

theorem gg_reads (L : Local K) {J : Finset K.C} (hJ : K.Sep J) {A : Finset (Cube R)} (hAJ : Disjoint A (K.WW J))
    {x x' : A0Var R → ℝ} {w w' : ∀ c, K.Om c} (hx : ∀ u ∈ lab (K.WW J ∪ A) \ K.HH J, x u = x' u) (hw : ∀ c ∈ J, w c = w' c) :
    gg L J A x w = gg L J A x' w' := Finset.sum_congr rfl fun t _ => gt_reads L t hJ hAJ hx hw

/-- the bound of `g(J, A)`. -/
theorem gg_bound {L : Local K} (hH : L.Hyp adm P C₀ θ c₀ κ) (hA : IsAdm K P adm) (hP : 0 ≤ P) (hC₀ : 0 ≤ C₀) {C : ℝ} (hC : C₀ ≤ C) (hC1 : 1 ≤ C)
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) {κ' Cl : ℝ} (hκ' : 0 < κ') (h1 : 2 * κ' ≤ c₀)
    (h3 : κ' ≤ κ) (hCl : ∀ x : Cube R, ∑ y, Real.exp (-(κ' / 2) * (dT x y : ℝ)) ≤ Cl)
    {J : Finset K.C} (hJ : K.Sep J) {A : Finset (Cube R)} (hAJ : Disjoint A (K.WW J))
    (h2 : A.Nonempty ∨ 2 ≤ J.card) (w : ∀ c, K.Om c) {x : A0Var R → ℝ} (hxA : ∀ u ∈ lab A, |x u| ≤ P) (hadm : adm J x w) :
    |gg L J A x w| ≤ (2 * C) ^ J.card * θ ^ A.card * (C₀ * Cl * ∑ q ∈ transv K.W J, Real.exp (-κ' * (treeLen (q ∪ A) : ℝ))) := by
  set x' : A0Var R → ℝ := fun u => if u ∈ lab (K.WW J ∪ A) \ K.HH J then x u else 0 with hx'
  have hxx : ∀ u ∈ lab (K.WW J ∪ A) \ K.HH J, x u = x' u := fun u hu => by rw [hx']; exact (if_pos hu).symm
  rw [gg_reads L hJ hAJ hxx fun _ _ => rfl]
  have hx0 : ∀ c ∈ J, ∀ u, own u ∈ L.Rm c → x' u = 0 := by
    intro c hc u hu
    refine if_neg fun h => (Finset.mem_sdiff.mp h).2 (Finset.mem_biUnion.mpr ⟨c, hc, ?_⟩)
    rw [L.H_eq]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
  have hxP : ∀ u, |x' u| ≤ P := by
    intro u
    rw [hx']
    dsimp only
    split_ifs with h
    · obtain ⟨h4, h5⟩ := Finset.mem_sdiff.mp h
      rcases Finset.mem_union.mp (Finset.mem_filter.mp h4).2 with h | h
      · exact hA.win J x w hadm u (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, h5⟩)
      · exact hxA u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    · simpa using hP
  have hadm' : adm J x' w := by
    refine hA.congr J x x' w w (fun u hu => hxx u ?_) (fun _ _ => rfl) hadm
    obtain ⟨h4, h5⟩ := Finset.mem_sdiff.mp hu
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_union_left _ (Finset.mem_filter.mp h4).2⟩, h5⟩
  have hc₀ : 0 ≤ c₀ := by linarith
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun t _ =>
    gt_bound hH hA hP hC₀ hC hC1 hθ0 hθ1 hc₀ hJ hAJ h2 t w hx0 hxP hadm').trans ?_)
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hC0 : 0 ≤ C := zero_le_one.trans hC1
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun q hq => ?_
  have hne : (A ∪ q).Nonempty := by
    rcases h2 with h | h
    · exact h.mono Finset.subset_union_left
    · obtain ⟨c, hc⟩ := Finset.card_pos.mp (by omega : 0 < J.card)
      obtain ⟨y, hy⟩ := Finset.card_pos.mp (by rw [((mem_transv K.W).mp hq).2 c hc]; exact one_pos : 0 < (q ∩ K.W c).card)
      exact ⟨y, Finset.mem_union_right _ (Finset.mem_inter.mp hy).1⟩
  rw [Finset.union_comm q A]
  exact sum_bb hH hC₀ hJ hκ' h1 h3 hCl hne

end sums

/-! ## 6. The inversion (7.1) -/

section inversion

/-- the four kinds of terms of (7.1). -/
theorem split_kinds {α β : Type} [DecidableEq α] [DecidableEq β] (g : Finset α → Finset β → ℝ) (σ : Finset α) (U : Finset β) :
    ∑ A ∈ U.powerset, ∑ J ∈ σ.powerset, g J A = g ∅ ∅ + ∑ A ∈ U.powerset.erase ∅, g ∅ A + ∑ c ∈ σ, g {c} ∅ +
      ∑ A ∈ U.powerset, ∑ J ∈ σ.powerset, if J.Nonempty ∧ 2 ≤ J.card + A.card then g J A else 0 := by
  have h : ∀ J A, g J A = ((if J = ∅ then (if A = ∅ then g ∅ ∅ else 0) else 0) + (if J = ∅ then (if A = ∅ then 0 else g ∅ A) else 0) +
      (if A = ∅ then (if J.card = 1 then g J ∅ else 0) else 0)) + (if J.Nonempty ∧ 2 ≤ J.card + A.card then g J A else 0) := by
    intro J A
    by_cases hJ : J = ∅
    · subst hJ
      by_cases hA : A = ∅
      · subst hA; simp
      · simp [hA]
    · have h1 : 0 < J.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hJ)
      by_cases hA : A = ∅
      · subst hA
        by_cases h2 : J.card = 1
        · simp [hJ, h2]
        · have : 2 ≤ J.card := by omega
          simp [hJ, h2, this, Finset.nonempty_iff_ne_empty]
      · have h2 : 0 < A.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hA)
        have : 2 ≤ J.card + A.card := by omega
        simp [hJ, hA, this, Finset.nonempty_iff_ne_empty]
  have h1 : ∑ A ∈ U.powerset, ∑ J ∈ σ.powerset, (if J = ∅ then (if A = ∅ then g ∅ ∅ else 0) else 0) = g ∅ ∅ := by simp
  have h2 : ∑ A ∈ U.powerset, ∑ J ∈ σ.powerset, (if J = ∅ then (if A = ∅ then 0 else g ∅ A) else 0) = ∑ A ∈ U.powerset.erase ∅, g ∅ A := by
    simp only [Finset.sum_ite_eq', Finset.empty_mem_powerset, if_true]
    rw [← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset U), if_pos rfl, zero_add]
    exact Finset.sum_congr rfl fun A hA => if_neg (Finset.ne_of_mem_erase hA)
  have h3 : ∑ A ∈ U.powerset, ∑ J ∈ σ.powerset, (if A = ∅ then (if J.card = 1 then g J ∅ else 0) else 0) = ∑ c ∈ σ, g {c} ∅ := by
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.empty_mem_powerset, if_true]
    rw [← Finset.sum_filter]
    have : σ.powerset.filter (fun J => J.card = 1) = σ.powersetCard 1 := by
      ext J; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
    rw [this, Finset.powersetCard_one, Finset.sum_map]
    rfl
  refine Eq.trans (Finset.sum_congr rfl fun A _ => Finset.sum_congr rfl fun J _ => h J A) ?_
  simp only [Finset.sum_add_distrib]
  rw [h1, h2, h3]

variable {R : ℕ} [NeZero R] {K : Comps R}

theorem gg_eq (L : Local K) (J : Finset K.C) (A : Finset (Cube R)) (x : A0Var R → ℝ) (w : ∀ c, K.Om c) :
    gg L J A x w = alt J fun K' => alt A fun A' => L.tot K' (onC (K.WW K' ∪ A') x) w := by
  unfold gg gt Local.tot Ph
  simp only [alt_sum]

/-- the sum of all `g(J, A)` is the exponent. -/
theorem inversion (L : Local K) (σ : Finset K.C) (x : A0Var R → ℝ) (w : ∀ c, K.Om c) :
    ∑ A ∈ (univ \ K.WW σ).powerset, ∑ J ∈ σ.powerset, gg L J A x w = L.tot σ x w := by
  rw [Finset.sum_comm]
  have h : ∀ J, ∑ A ∈ (univ \ K.WW σ).powerset, gg L J A x w = alt J fun K' => L.tot K' (onC (K.WW K' ∪ (univ \ K.WW σ)) x) w := by
    intro J
    simp only [gg_eq]
    rw [← alt_sum]
    exact alt_congr fun K' _ => alt_mobius (univ \ K.WW σ) fun A' => L.tot K' (onC (K.WW K' ∪ A') x) w
  rw [Finset.sum_congr rfl fun J _ => h J, alt_mobius]
  congr 1
  funext u
  unfold onC
  refine if_pos ?_
  simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]
  exact em _

theorem gg_empty (L : Local K) (x : A0Var R → ℝ) (w : ∀ c, K.Om c) : gg L ∅ ∅ x w = L.tot ∅ (fun _ => 0) w := by
  have h : onC (K.WW ∅ ∪ ∅) x = fun _ => 0 := by
    funext u
    simp [onC, WW_empty]
  rw [gg_eq, alt_empty, alt_empty, h]

theorem onC_meas (U : Finset (Cube R)) : Measurable (onC U : (A0Var R → ℝ) → A0Var R → ℝ) := by
  refine measurable_pi_iff.mpr fun u => ?_
  by_cases h : own u ∈ U
  · simp only [onC, h, if_true]
    exact measurable_pi_apply u
  · simp only [onC, h, if_false]
    exact measurable_const

theorem gg_meas (L : Local K) (J : Finset K.C) (A : Finset (Cube R)) :
    Measurable fun p : (A0Var R → ℝ) × (∀ c, K.Om c) => gg L J A p.1 p.2 := by
  unfold gg gt alt Ph
  refine Finset.measurable_sum _ fun t _ => Finset.measurable_sum _ fun K' _ => Measurable.const_mul (Finset.measurable_sum _ fun A' _ =>
    Measurable.const_mul ?_ _) _
  exact (L.V_meas t K').comp (((onC_meas _).comp measurable_fst).prodMk measurable_snd)

/-- a choice of one cube in each set has as many cubes as there are sets. -/
theorem transv_card {J : Finset K.C} (hJ : K.Sep J) {q : Finset (Cube R)} (hq : q ∈ transv K.W J) : q.card = J.card := by
  obtain ⟨h1, h2⟩ := (mem_transv K.W).mp hq
  have e : q = J.biUnion fun c => q ∩ K.W c := by
    rw [← Finset.inter_biUnion]
    exact (Finset.inter_eq_left.mpr h1).symm
  rw [e, Finset.card_biUnion fun c hc c' hc' hne => (W_disj hJ hc hc' hne).mono Finset.inter_subset_right Finset.inter_subset_right,
    Finset.sum_congr rfl h2]
  simp

/-- the first sets of the ties of `σ` in the components `J` are the choices of one cube in each `𝒲(c)`. -/
theorem tie_iff {σ : Finset K.C} (hσ : K.Sep σ) {J : Finset K.C} (hJσ : J ⊆ σ) (q : Finset (Cube R)) :
    q ∈ transv K.W J ↔ q ⊆ K.WW σ ∧ (K.hit σ q).card = q.card ∧ K.hit σ q = J := by
  constructor
  · intro hq
    obtain ⟨h1, h2⟩ := (mem_transv K.W).mp hq
    have h3 : K.hit σ q = J := by
      ext c
      simp only [Comps.hit, Finset.mem_filter]
      constructor
      · rintro ⟨hc, h⟩
        obtain ⟨z, hz, hzq⟩ := Finset.not_disjoint_iff.mp h
        obtain ⟨c', hc', hz'⟩ := Finset.mem_biUnion.mp (h1 hzq)
        by_cases hcc : c = c'
        · exact hcc ▸ hc'
        · exact absurd hz' (Finset.disjoint_left.mp (W_disj hσ hc (hJσ hc') hcc) hz)
      · intro hc
        refine ⟨hJσ hc, ?_⟩
        obtain ⟨z, hz⟩ := Finset.card_pos.mp (by rw [h2 c hc]; exact one_pos : 0 < (q ∩ K.W c).card)
        obtain ⟨hz1, hz2⟩ := Finset.mem_inter.mp hz
        exact Finset.not_disjoint_iff.mpr ⟨z, hz2, hz1⟩
    exact ⟨h1.trans (WW_mono hJσ), by rw [h3, transv_card (Sep_mono hσ hJσ) hq], h3⟩
  · rintro ⟨h1, h2, rfl⟩
    have h3 : q ⊆ (K.hit σ q).biUnion K.W := by
      intro z hz
      obtain ⟨c, hc, hzc⟩ := Finset.mem_biUnion.mp (h1 hz)
      exact Finset.mem_biUnion.mpr ⟨c, Finset.mem_filter.mpr ⟨hc, Finset.not_disjoint_iff.mpr ⟨z, hzc, hz⟩⟩, hzc⟩
    refine (mem_transv K.W).mpr ⟨h3, ?_⟩
    have h4 : ∀ c ∈ K.hit σ q, 1 ≤ (q ∩ K.W c).card := by
      intro c hc
      obtain ⟨z, hz, hzq⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hc).2
      exact Finset.card_pos.mpr ⟨z, Finset.mem_inter.mpr ⟨hzq, hz⟩⟩
    have e : q.card = ∑ c ∈ K.hit σ q, (q ∩ K.W c).card := by
      conv_lhs => rw [← Finset.inter_eq_left.mpr h3, Finset.inter_biUnion]
      exact Finset.card_biUnion fun c hc c' hc' hne =>
        (W_disj hσ ((Finset.filter_subset _ _) hc) ((Finset.filter_subset _ _) hc') hne).mono Finset.inter_subset_right Finset.inter_subset_right
    have h5 : ∑ c ∈ K.hit σ q, 1 = ∑ c ∈ K.hit σ q, (q ∩ K.W c).card := by
      rw [← e, ← h2]; simp
    intro c hc
    exact ((Finset.sum_eq_sum_iff_of_le h4).mp h5 c hc).symm

/-- the sum over the ties, ordered by the components that they join. -/
theorem sum_ties {σ : Finset K.C} (hσ : K.Sep σ) (f : Finset (Cube R) → Finset (Cube R) → Finset K.C → ℝ) :
    ∑ p : Finset (Cube R) × Finset (Cube R) with K.IsTie σ p.1 p.2, f p.1 p.2 (K.hit σ p.1) =
      ∑ A ∈ (univ \ K.WW σ).powerset, ∑ J ∈ σ.powerset, if J.Nonempty ∧ 2 ≤ J.card + A.card then ∑ q ∈ transv K.W J, f q A J else 0 := by
  rw [Finset.sum_filter, ← Finset.univ_product_univ, Finset.sum_product_right,
    ← Finset.sum_subset (Finset.subset_univ (univ \ K.WW σ).powerset)]
  · refine Finset.sum_congr rfl fun A hA => ?_
    have hAd : Disjoint A (K.WW σ) := (Finset.subset_sdiff.mp (Finset.mem_powerset.mp hA)).2
    rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := σ.powerset) (g := fun q => K.hit σ q)
      fun q _ => Finset.mem_powerset.mpr (Finset.filter_subset _ _)]
    refine Finset.sum_congr rfl fun J hJ => ?_
    have hJσ := Finset.mem_powerset.mp hJ
    rw [Finset.sum_filter]
    have hr : (if J.Nonempty ∧ 2 ≤ J.card + A.card then ∑ q ∈ transv K.W J, f q A J else 0) =
        ∑ q : Finset (Cube R), if J.Nonempty ∧ 2 ≤ J.card + A.card then (if q ∈ transv K.W J then f q A J else 0) else 0 := by
      split_ifs with h
      · rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      · simp
    rw [hr]
    refine Finset.sum_congr rfl fun q _ => ?_
    dsimp only
    by_cases hq : q ∈ transv K.W J
    · obtain ⟨h1, h2, h3⟩ := (tie_iff hσ hJσ q).mp hq
      have h4 : K.IsTie σ q A ↔ J.Nonempty ∧ 2 ≤ J.card + A.card := by
        have h5 : q.card = J.card := by rw [← h2, h3]
        unfold Comps.IsTie
        rw [h5]
        constructor
        · rintro ⟨h6, h7, _⟩
          exact ⟨Finset.card_pos.mp (h5 ▸ Finset.card_pos.mpr h6), h7⟩
        · rintro ⟨h6, h7⟩
          exact ⟨Finset.card_pos.mp (h5 ▸ Finset.card_pos.mpr h6), h7, h1, by rw [h3], hAd⟩
      rw [if_pos h3, if_pos hq, h3]
      simp only [h4]
    · rw [if_neg hq, ite_self]
      by_cases h3 : K.hit σ q = J
      · rw [if_pos h3, if_neg]
        rintro ⟨_, _, h6, h7, _⟩
        exact hq ((tie_iff hσ hJσ q).mpr ⟨h6, h7, h3⟩)
      · rw [if_neg h3]
  · intro A _ hA
    refine Finset.sum_eq_zero fun q _ => if_neg fun h => hA ?_
    exact Finset.mem_powerset.mpr (Finset.subset_sdiff.mpr ⟨Finset.subset_univ _, h.2.2.2.2⟩)

theorem transv_nonempty (K : Comps R) (J : Finset K.C) (hJ : K.Sep J) : (transv K.W J).Nonempty := by
  have : ∀ J' ⊆ J, (transv K.W J').Nonempty := by
    intro J'
    induction J' using Finset.induction_on with
    | empty => intro _; rw [transv_empty]; exact Finset.singleton_nonempty _
    | @insert c J' hc ih =>
      intro h
      obtain ⟨q, hq⟩ := ih ((Finset.subset_insert _ _).trans h)
      obtain ⟨y, hy⟩ := K.W_ne c
      have hs := transv_insert K.W hc (fun c' hc' => W_disj hJ (h (Finset.mem_insert_self _ _)) (h (Finset.mem_insert_of_mem hc'))
        fun e => hc (e ▸ hc')) (fun _ => (1 : ℝ))
      have h1 : (0 : ℝ) < ∑ y ∈ K.W c, ∑ q ∈ transv K.W J', (1 : ℝ) :=
        Finset.sum_pos (fun _ _ => Finset.sum_pos (fun _ _ => one_pos) ⟨q, hq⟩) ⟨y, hy⟩
      rw [← hs] at h1
      by_contra h2
      rw [Finset.not_nonempty_iff_eq_empty.mp h2, Finset.sum_empty] at h1
      exact lt_irrefl _ h1
  exact this J (Finset.Subset.refl _)

end inversion

/-! ## 7. The functions of (7.1), and the theorem -/

section final

variable {R : ℕ} [NeZero R] {K : Comps R}

/-- values of all removed variables. -/
def arbw (K : Comps R) : ∀ c, K.Om c := fun c => Classical.arbitrary (K.Om c)

/-- `g({c}, ∅)`. -/
def dSing (L : Local K) (c : K.C) (x : A0Var R → ℝ) (wc : K.Om c) : ℝ := gg L {c} ∅ x (Function.update (arbw K) c wc)

/-- `g(∅, A)`. -/
def dRes (L : Local K) (A : Finset (Cube R)) (x : A0Var R → ℝ) : ℝ := gg L ∅ A x (arbw K)

/-- the weight of a tie. -/
def Bw (κ' : ℝ) (A q : Finset (Cube R)) : ℝ := Real.exp (-κ' * (treeLen (q ∪ A) : ℝ))

/-- `g(q, A)`: `g(J, A)` divided in proportion to the weights. -/
def dTie (L : Local K) (κ' : ℝ) (q A : Finset (Cube R)) (J : Finset K.C) (x : A0Var R → ℝ) (w : ∀ c, K.Om c) : ℝ :=
  if K.Sep J ∧ Disjoint A (K.WW J) ∧ q ∈ transv K.W J then gg L J A x w * (Bw κ' A q / ∑ q' ∈ transv K.W J, Bw κ' A q') else 0

theorem Bw_sum_pos (κ' : ℝ) (A : Finset (Cube R)) {J : Finset K.C} (hJ : K.Sep J) : 0 < ∑ q ∈ transv K.W J, Bw κ' A q :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) (transv_nonempty K J hJ)

theorem dTie_sum (L : Local K) (κ' : ℝ) {A : Finset (Cube R)} {J : Finset K.C} (hJ : K.Sep J) (hAJ : Disjoint A (K.WW J)) (x : A0Var R → ℝ)
    (w : ∀ c, K.Om c) : ∑ q ∈ transv K.W J, dTie L κ' q A J x w = gg L J A x w := by
  have h : ∀ q ∈ transv K.W J, dTie L κ' q A J x w = gg L J A x w * (Bw κ' A q / ∑ q' ∈ transv K.W J, Bw κ' A q') :=
    fun q hq => if_pos ⟨hJ, hAJ, hq⟩
  rw [Finset.sum_congr rfl h, ← Finset.mul_sum, ← Finset.sum_div, div_self (Bw_sum_pos κ' A hJ).ne', mul_one]

theorem dSing_meas (L : Local K) (c : K.C) : Measurable fun p : (A0Var R → ℝ) × K.Om c => dSing L c p.1 p.2 := by
  have h : Measurable fun p : (A0Var R → ℝ) × K.Om c => (p.1, Function.update (arbw K) c p.2) :=
    measurable_fst.prodMk ((measurable_update (arbw K)).comp measurable_snd)
  have h2 := (gg_meas L {c} ∅).comp h
  unfold dSing
  exact h2

theorem dRes_meas (L : Local K) (A : Finset (Cube R)) : Measurable (dRes L A) := by
  have h : Measurable fun x : A0Var R → ℝ => (x, arbw K) := measurable_id.prodMk measurable_const
  have h2 := (gg_meas L ∅ A).comp h
  unfold dRes
  exact h2

theorem Sep_empty (K : Comps R) : K.Sep ∅ := fun c hc => absurd hc (Finset.notMem_empty c)

theorem Sep_single (c : K.C) : K.Sep {c} := fun _ ha _ hb hne =>
  absurd ((Finset.mem_singleton.mp ha).trans (Finset.mem_singleton.mp hb).symm) hne

theorem formula (L : Local K) (κ' : ℝ) {σ : Finset K.C} (hσ : K.Sep σ) (x : A0Var R → ℝ) (w : ∀ c, K.Om c) :
    L.tot σ x w = L.tot ∅ (fun _ => 0) w
      + ∑ A : Finset (Cube R) with A.Nonempty ∧ Disjoint A (K.WW σ), dRes L A x
      + ∑ c ∈ σ, dSing L c x (w c)
      + ∑ p : Finset (Cube R) × Finset (Cube R) with K.IsTie σ p.1 p.2, dTie L κ' p.1 p.2 (K.hit σ p.1) x w := by
  rw [← inversion L σ x w, split_kinds (fun J A => gg L J A x w) σ (univ \ K.WW σ), sum_ties hσ fun q A J => dTie L κ' q A J x w]
  congr 1
  · congr 1
    · congr 1
      · exact gg_empty L x w
      · refine Finset.sum_congr ?_ fun A _ => ?_
        · ext A
          simp only [Finset.mem_erase, Finset.mem_powerset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.subset_sdiff,
            Finset.subset_univ, Finset.nonempty_iff_ne_empty]
        · exact gg_reads L (Sep_empty K) (by rw [WW_empty]; exact Finset.disjoint_empty_right _) (fun _ _ => rfl)
            fun c hc => absurd hc (Finset.notMem_empty c)
    · refine Finset.sum_congr rfl fun c _ => gg_reads L (Sep_single c) (Finset.disjoint_empty_left _) (fun _ _ => rfl) fun c' hc' => ?_
      rw [Finset.mem_singleton.mp hc', Function.update_self]
  · refine Finset.sum_congr rfl fun A hA => Finset.sum_congr rfl fun J hJ => ?_
    split_ifs with h
    · have hJσ := Finset.mem_powerset.mp hJ
      refine (dTie_sum L κ' (Sep_mono hσ hJσ) ?_ x w).symm
      exact ((Finset.subset_sdiff.mp (Finset.mem_powerset.mp hA)).2).mono_right (WW_mono hJσ)
    · rfl

/-- the constants. -/
theorem const_le {C M θ S : ℝ} (hC1 : 1 ≤ C) {D : ℝ} (hD : D ≤ M) (hM : 1 ≤ M) (hθ0 : 0 ≤ θ) (hS : 0 ≤ S) {j a : ℕ} (h : 1 ≤ j + a) :
    (2 * C) ^ j * θ ^ a * (D * S) ≤ (2 * C * M) ^ j * (2 * C * M * θ) ^ a * S := by
  have hC0 : 0 ≤ C := zero_le_one.trans hC1
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  have h1 : D ≤ M ^ j * M ^ a := by
    rw [← pow_add]
    exact hD.trans (le_self_pow₀ hM (by omega))
  have h2 : (1 : ℝ) ≤ (2 * C) ^ a := one_le_pow₀ (by linarith)
  have h3 : D ≤ M ^ j * M ^ a * (2 * C) ^ a := h1.trans (le_mul_of_one_le_right (by positivity) h2)
  calc (2 * C) ^ j * θ ^ a * (D * S) = (2 * C) ^ j * θ ^ a * S * D := by ring
    _ ≤ (2 * C) ^ j * θ ^ a * S * (M ^ j * M ^ a * (2 * C) ^ a) := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = (2 * C * M) ^ j * (2 * C * M * θ) ^ a * S := by rw [mul_pow (2 * C) M, mul_pow (2 * C * M) θ, mul_pow (2 * C) M]; ring

theorem main : Section6 := by
  intro C₀ c₀ κ hC₀ hc₀ hκ
  have hκ' : 0 < min c₀ κ / 2 := half_pos (lt_min hc₀ hκ)
  set κ' := min c₀ κ / 2 with hκ'd
  have h1 : 2 * κ' ≤ c₀ := by have := min_le_left c₀ κ; rw [hκ'd]; linarith
  have h2 : κ' ≤ κ := by have := min_le_right c₀ κ; rw [hκ'd]; linarith
  obtain ⟨Cl, hCl0, hCl⟩ := Sec8.lattice_sum (half_pos hκ')
  have hC1 : 1 ≤ max C₀ 1 := le_max_right _ _
  have hM : 1 ≤ max 1 (C₀ * Cl) := le_max_left _ _
  set C := max C₀ 1 with hCd
  set M := max 1 (C₀ * Cl) with hMd
  have hC : C₀ ≤ C := le_max_left _ _
  have hD : C₀ * Cl ≤ M := le_max_right _ _
  refine ⟨κ', 2 * C * M, hκ', by nlinarith, ?_⟩
  intro R _ K L adm P θ hP hθ0 hθ1 hA hH
  -- the common bound
  have hb : ∀ {J : Finset K.C}, K.Sep J → ∀ {A : Finset (Cube R)}, Disjoint A (K.WW J) → (A.Nonempty ∨ 2 ≤ J.card) → ∀ (w : ∀ c, K.Om c)
      {x : A0Var R → ℝ}, (∀ u ∈ lab A, |x u| ≤ P) → adm J x w →
      |gg L J A x w| ≤ (2 * C * M) ^ J.card * (2 * C * M * θ) ^ A.card * ∑ q ∈ transv K.W J, Bw κ' A q := by
    intro J hJ A hAJ h3 w x hxA hadm
    refine (gg_bound hH hA hP hC₀ hC hC1 hθ0 hθ1 hκ' h1 h2 (fun x => hCl R x) hJ hAJ h3 w hxA hadm).trans ?_
    refine const_le hC1 hD hM hθ0 (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) ?_
    rcases h3 with h | h
    · have := Finset.card_pos.mpr h; omega
    · omega
  refine ⟨dSing L, dRes L, dTie L κ', fun σ hσ x w => formula L κ' hσ x w, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c w x x' h
    refine gg_reads L (Sep_single c) (Finset.disjoint_empty_left _) (fun u hu => h u ?_) fun _ _ => rfl
    simpa [Comps.WW, Comps.HH] using hu
  · intro A x x' h
    refine gg_reads L (Sep_empty K) (by rw [WW_empty]; exact Finset.disjoint_empty_right _) (fun u hu => h u ?_) fun _ _ => rfl
    simpa [Comps.WW, Comps.HH] using hu
  · intro q A J x x' w w' h h'
    unfold dTie
    split_ifs with h3
    · rw [gg_reads L h3.1 h3.2.1 h h']
    · rfl
  · exact dSing_meas L
  · exact dRes_meas L
  · intro q A J
    unfold dTie
    split_ifs
    · exact (gg_meas L J A).mul_const _
    · exact measurable_const
  · intro A hAn x hx
    have := hb (Sep_empty K) (A := A) (by rw [WW_empty]; exact Finset.disjoint_empty_right _) (Or.inl hAn) (arbw K) hx (hA.empty x _)
    rw [transv_empty, Finset.sum_singleton, Finset.card_empty, pow_zero, one_mul, Bw, Finset.empty_union] at this
    exact this
  · intro σ q A hσ ht x w hadm hx
    have hJσ : K.hit σ q ⊆ σ := Finset.filter_subset _ _
    obtain ⟨_, h4, h5, h6, h7⟩ := ht
    have hq := (tie_iff hσ hJσ q).mpr ⟨h5, h6, rfl⟩
    have hJ := Sep_mono hσ hJσ
    have hAJ := h7.mono_right (WW_mono hJσ)
    have h8 := hb hJ hAJ (by
      rcases Finset.eq_empty_or_nonempty A with h | h
      · right; rw [h6]; rw [h, Finset.card_empty] at h4; exact h4
      · exact Or.inl h) w hx (hA.mono σ _ x w hJσ hadm)
    have h9 := Bw_sum_pos κ' A hJ
    rw [dTie, if_pos ⟨hJ, hAJ, hq⟩, abs_mul, abs_of_nonneg (div_nonneg (Real.exp_pos _).le h9.le : 0 ≤ Bw κ' A q / _)]
    refine (mul_le_mul_of_nonneg_right h8 (div_nonneg (Real.exp_pos _).le h9.le)).trans (le_of_eq ?_)
    rw [h6, mul_assoc, mul_div_cancel₀ _ h9.ne']

end final

end

end Sec6

/-- **Section 8 with the inversion (7.1)**. -/
theorem section6 : Section6 := Sec6.main

end PaperLean

#print axioms PaperLean.section6
