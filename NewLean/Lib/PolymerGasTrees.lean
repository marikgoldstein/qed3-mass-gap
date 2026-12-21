import ShipBase.B3
import NewLean.Lib.PolymerGasCumulant

open Finset SimpleGraph

namespace PolymerGas

open scoped Classical

set_option linter.unusedSectionVars false

set_option linter.style.longLine false

noncomputable section

variable {T : Type*} [Fintype T]

def rtp (κ : T → T → ℝ) : ℕ → Finset T → T → ℝ
  | 0, A, i => if A = {i} then 1 else 0
  | n + 1, A, i =>
      if i ∈ A then ∑ PP ∈ setParts (A.erase i), ∏ B ∈ PP, ∑ c ∈ B, κ i c * rtp κ n B c else 0

lemma rtp_nonneg (κ : T → T → ℝ) (hκ : ∀ i j, 0 ≤ κ i j) (n : ℕ) :
    ∀ A i, 0 ≤ rtp κ n A i := by
  induction n with
  | zero => intro A i; simp only [rtp]; split_ifs <;> norm_num
  | succ n ih =>
    intro A i
    simp only [rtp]
    split_ifs
    · exact sum_nonneg fun PP _ => prod_nonneg fun B _ => sum_nonneg fun c _ =>
        mul_nonneg (hκ _ _) (ih _ _)
    · exact le_refl _

lemma prod_one_add_le_exp {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ x ∈ s, 0 ≤ f x) :
    ∏ x ∈ s, (1 + f x) ≤ Real.exp (∑ x ∈ s, f x) := by
  rw [Real.exp_sum]
  apply prod_le_prod₀ (fun x hx => by linarith [hf x hx]) (fun x _ => ?_)
  have := Real.add_one_le_exp (f x)
  linarith

theorem rt_bound (κ : T → T → ℝ) (w a : T → ℝ) (hκ : ∀ i j, 0 ≤ κ i j) (hw : ∀ i, 0 ≤ w i)
    (hcrit : ∀ i, ∑ j, κ i j * w j * Real.exp (a j) ≤ a i) (n : ℕ) :
    ∀ i, ∑ A ∈ univ.filter (fun A : Finset T => i ∈ A), (∏ j ∈ A.erase i, w j) * rtp κ n A i ≤
      Real.exp (a i) := by
  induction n with
  | zero =>
    intro i
    have : ∑ A ∈ univ.filter (fun A : Finset T => i ∈ A), (∏ j ∈ A.erase i, w j) * rtp κ 0 A i =
        (∏ j ∈ ({i} : Finset T).erase i, w j) := by
      rw [sum_eq_single {i}]
      · simp [rtp]
      · intro A _ hA
        simp [rtp, hA]
      · intro h
        exact absurd (by simp) h
    rw [this, erase_singleton, prod_empty]
    exact Real.one_le_exp (le_trans (sum_nonneg fun j _ => mul_nonneg (mul_nonneg (hκ _ _) (hw _))
      (Real.exp_pos _).le) (hcrit i))
  | succ n ih =>
    intro i
    set FF := (univ.erase i).powerset.filter (fun B => B.Nonempty) with hFF
    set φ : Finset T → ℝ := fun B => (∏ j ∈ B, w j) * ∑ c ∈ B, κ i c * rtp κ n B c with hφ
    have hφ0 : ∀ B, 0 ≤ φ B := fun B => mul_nonneg (prod_nonneg fun j _ => hw j)
      (sum_nonneg fun c _ => mul_nonneg (hκ _ _) (rtp_nonneg κ hκ n _ _))

    have h1 : ∀ A ∈ univ.filter (fun A : Finset T => i ∈ A),
        (∏ j ∈ A.erase i, w j) * rtp κ (n + 1) A i = ∑ PP ∈ setParts (A.erase i), ∏ B ∈ PP, φ B := by
      intro A hA
      simp only [mem_filter, mem_univ, true_and] at hA
      simp only [rtp, if_pos hA, mul_sum]
      apply sum_congr rfl
      intro PP hPP
      rw [mem_setParts] at hPP
      rw [hφ]
      simp only
      rw [prod_mul_distrib]
      congr 1
      rw [← hPP.2.2, prod_biUnion]
      · rfl
      · intro P hP Q hQ hPQ
        exact hPP.2.1 P hP Q hQ hPQ
    rw [sum_congr rfl h1, sum_sigma']

    have h2 : ∑ x ∈ (univ.filter (fun A : Finset T => i ∈ A)).sigma (fun A => setParts (A.erase i)),
        ∏ B ∈ x.2, φ B ≤ ∑ PP ∈ FF.powerset, ∏ B ∈ PP, φ B := by
      rw [← sum_image (s := (univ.filter (fun A : Finset T => i ∈ A)).sigma (fun A => setParts (A.erase i)))
        (g := fun x => x.2) (f := fun PP => ∏ B ∈ PP, φ B)]
      · apply sum_le_sum_of_subset_of_nonneg
        · intro PP hPP
          rw [mem_image] at hPP
          obtain ⟨⟨A, PP'⟩, hx, rfl⟩ := hPP
          simp only [mem_sigma, mem_filter, mem_univ, true_and, mem_setParts] at hx
          rw [mem_powerset]
          intro B hB
          rw [hFF, mem_filter, mem_powerset]
          refine ⟨?_, hx.2.1 B hB⟩
          intro x hxB
          have := hx.2.subset hB hxB
          rw [mem_erase] at this
          exact mem_erase.2 ⟨this.1, mem_univ _⟩
        · intro PP _ _
          exact prod_nonneg fun B _ => hφ0 B
      · intro x hx y hy hxy
        simp only [coe_sigma, Set.mem_sigma_iff, coe_filter, mem_univ, true_and, Set.mem_setOf_eq,
          mem_coe, mem_setParts] at hx hy
        have hA : x.1 = y.1 := by
          rw [← insert_erase hx.1, ← insert_erase hy.1, ← hx.2.2.2, ← hy.2.2.2]
          simp only at hxy
          rw [hxy]
        exact Sigma.ext hA (heq_of_eq hxy)
    refine h2.trans ?_

    have h3 : ∑ PP ∈ FF.powerset, ∏ B ∈ PP, φ B = ∏ B ∈ FF, (1 + φ B) := by
      simp_rw [add_comm (1 : ℝ)]
      rw [prod_add]
      apply sum_congr rfl
      intro PP _
      rw [prod_const_one, mul_one]
    rw [h3]
    refine (prod_one_add_le_exp FF φ (fun B _ => hφ0 B)).trans (Real.exp_le_exp.2 ?_)

    refine le_trans ?_ (hcrit i)
    have h4 : ∑ B ∈ FF, φ B = ∑ c, κ i c * w c *
        ∑ B ∈ FF.filter (fun B => c ∈ B), (∏ j ∈ B.erase c, w j) * rtp κ n B c := by
      rw [hφ]
      simp only [mul_sum]
      rw [sum_comm' (t' := univ) (s' := fun c => FF.filter (fun B => c ∈ B))]
      · apply sum_congr rfl
        intro c _
        apply sum_congr rfl
        intro B hB
        rw [mem_filter] at hB
        rw [← mul_prod_erase B w hB.2]
        ring
      · intro B c
        simp only [mem_filter, mem_univ, true_and]
        tauto
    rw [h4]
    apply sum_le_sum
    intro c _
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hκ _ _) (hw _))
    refine le_trans ?_ (ih c)
    apply sum_le_sum_of_subset_of_nonneg
    · intro B hB
      simp only [mem_filter, mem_univ, true_and] at hB ⊢
      exact hB.2
    · intro B _ _
      exact mul_nonneg (prod_nonneg fun j _ => hw j) (rtp_nonneg κ hκ n _ _)

section TreeConv

variable {V : Type*} [Fintype V]

def IsTreeOn (A : Finset V) (G : SimpleGraph V) : Prop :=
  (∀ u v, G.Adj u v → u ∈ A ∧ v ∈ A) ∧ (∀ u ∈ A, ∀ v ∈ A, G.Reachable u v) ∧ G.IsAcyclic

def tps (κ : Sym2 V → ℝ) (A : Finset V) : ℝ :=
  ∑ G ∈ univ.filter (IsTreeOn A), ∏ e ∈ G.edgeFinset, κ e

def avoidG (G : SimpleGraph V) (i : V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ u ≠ i ∧ v ≠ i
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => G.irrefl h.1⟩

def restrictG (G : SimpleGraph V) (B : Finset V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ u ∈ B ∧ v ∈ B
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => G.irrefl h.1⟩

def brOf (G : SimpleGraph V) (i v0 : V) : Finset V :=
  univ.filter (fun v => (avoidG G i).Reachable v0 v)

lemma restrictG_le (G : SimpleGraph V) (B : Finset V) : restrictG G B ≤ G := fun _ _ h => h.1

lemma isTreeOn_singleton (i : V) : IsTreeOn {i} (⊥ : SimpleGraph V) :=
  ⟨by simp, by simp, isAcyclic_bot⟩

lemma eq_bot_of_isTreeOn_singleton {i : V} {G : SimpleGraph V} (h : IsTreeOn {i} G) : G = ⊥ := by
  ext u v
  simp only [bot_adj, iff_false]
  intro huv
  have h1 := h.1 u v huv
  simp only [mem_singleton] at h1
  rw [h1.1, h1.2] at huv
  exact G.irrefl huv

section Split

variable {A : Finset V} {G : SimpleGraph V} {i v0 : V}

lemma walk_avoid_mem (h : IsTreeOn A G) : ∀ {x v : V} (_q : (avoidG G i).Walk x v),
    x ∈ A ∧ x ≠ i → v ∈ A ∧ v ≠ i
  | _, _, .nil, hx => hx
  | _, _, .cons hadj q, _ => walk_avoid_mem h q ⟨(h.1 _ _ hadj.1).2, hadj.2.2⟩

lemma brOf_props (h : IsTreeOn A G) (hv0 : v0 ∈ A) (hv0i : v0 ≠ i) {v : V}
    (hv : (avoidG G i).Reachable v0 v) : v ∈ A ∧ v ≠ i := by
  obtain ⟨p⟩ := hv
  exact walk_avoid_mem h p ⟨hv0, hv0i⟩

lemma brOf_subset (h : IsTreeOn A G) (hv0 : v0 ∈ A) (hv0i : v0 ≠ i) : brOf G i v0 ⊆ A.erase i := by
  intro v hv
  simp only [brOf, mem_filter, mem_univ, true_and] at hv
  obtain ⟨h1, h2⟩ := brOf_props h hv0 hv0i hv
  exact mem_erase.2 ⟨h2, h1⟩

lemma mem_brOf_self : v0 ∈ brOf G i v0 := by simp [brOf]

lemma brOf_closed (x y : V) (hx : x ∈ brOf G i v0) (hxy : (avoidG G i).Adj x y) : y ∈ brOf G i v0 := by
  simp only [brOf, mem_filter, mem_univ, true_and] at hx ⊢
  exact hx.trans hxy.reachable

lemma exists_root_aux (h : IsTreeOn A G) (hv0 : v0 ∈ A) (hv0i : v0 ≠ i) :
    ∀ {x t : V} (_q : G.Walk x t), t = i → x ∈ brOf G i v0 → ∃ c ∈ brOf G i v0, G.Adj i c
  | _, _, .nil, ht, hx => by
      exfalso
      have := brOf_subset h hv0 hv0i hx
      rw [ht] at this
      simp at this
  | x, _, .cons (v := y) hadj q, ht, hx => by
      by_cases hy : y = i
      · subst hy
        exact ⟨x, hx, hadj.symm⟩
      · have hxi : x ≠ i := (mem_erase.1 (brOf_subset h hv0 hv0i hx)).1
        exact exists_root_aux h hv0 hv0i q ht
          (brOf_closed x y hx (show (avoidG G i).Adj x y from ⟨hadj, hxi, hy⟩))

lemma exists_root (h : IsTreeOn A G) (hi : i ∈ A) (hv0 : v0 ∈ A) (hv0i : v0 ≠ i) :
    ∃ c ∈ brOf G i v0, G.Adj i c := by
  obtain ⟨p⟩ := h.2.1 v0 hv0 i hi
  exact exists_root_aux h hv0 hv0i p rfl mem_brOf_self

lemma root_unique (h : IsTreeOn A G) {c c' : V} (hc : c ∈ brOf G i v0) (hc' : c' ∈ brOf G i v0)
    (hic : G.Adj i c) (hic' : G.Adj i c') : c = c' := by
  by_contra hne
  have hbr := isAcyclic_iff_forall_adj_isBridge.1 h.2.2 hic
  rw [isBridge_iff] at hbr
  apply hbr
  have hle : avoidG G i ≤ G.deleteEdges {s(i, c)} := by
    intro u v huv
    rw [deleteEdges_adj, Set.mem_singleton_iff]
    refine ⟨huv.1, fun heq => ?_⟩
    have : i ∈ s(u, v) := heq ▸ Sym2.mem_mk_left i c
    rcases Sym2.mem_iff.1 this with h1 | h1
    · exact huv.2.1 h1.symm
    · exact huv.2.2 h1.symm
  have h1 : (G.deleteEdges {s(i, c)}).Adj i c' := by
    rw [deleteEdges_adj, Set.mem_singleton_iff]
    refine ⟨hic', fun heq => hne ?_⟩
    rcases Sym2.eq_iff.1 heq with ⟨-, h2⟩ | ⟨h2, h3⟩
    · exact h2.symm
    · exact h2.symm.trans h3.symm
  have h2 : (avoidG G i).Reachable c' c := by
    simp only [brOf, mem_filter, mem_univ, true_and] at hc hc'
    exact hc'.symm.trans hc
  exact h1.reachable.trans (h2.mono hle)

lemma restrict_reachable_of_avoid {B : Finset V} (hB : ∀ x y, x ∈ B → (avoidG G i).Adj x y → y ∈ B)
    {x v : V} (hx : x ∈ B) (q : (avoidG G i).Walk x v) : (restrictG G B).Reachable x v := by
  induction q with
  | nil => exact Reachable.refl _
  | @cons x y z hadj q ih =>
    have hy : y ∈ B := hB x y hx hadj
    exact (show (restrictG G B).Adj x y from ⟨hadj.1, hx, hy⟩).reachable.trans (ih hy)

lemma isTreeOn_brOf (h : IsTreeOn A G) (hv0 : v0 ∈ A) (hv0i : v0 ≠ i) :
    IsTreeOn (brOf G i v0) (restrictG G (brOf G i v0)) := by
  refine ⟨fun u v huv => ⟨huv.2.1, huv.2.2⟩, ?_, h.2.2.anti (restrictG_le _ _)⟩
  intro u hu v hv
  have hu' := hu
  have hv' := hv
  simp only [brOf, mem_filter, mem_univ, true_and] at hu' hv'
  obtain ⟨pu⟩ := hu'
  obtain ⟨pv⟩ := hv'
  have h1 := restrict_reachable_of_avoid brOf_closed mem_brOf_self pu
  have h2 := restrict_reachable_of_avoid brOf_closed mem_brOf_self pv
  exact h1.symm.trans h2

lemma isTreeOn_compl (h : IsTreeOn A G) (hi : i ∈ A) (hv0 : v0 ∈ A) (hv0i : v0 ≠ i) :
    IsTreeOn (A \ brOf G i v0) (restrictG G (A \ brOf G i v0)) := by
  have hiB : i ∈ A \ brOf G i v0 := by
    refine mem_sdiff.2 ⟨hi, fun h' => ?_⟩
    have := brOf_subset h hv0 hv0i h'
    simp at this
  have key : ∀ {x t : V} (_q : G.Walk x t), t = i → x ∈ A \ brOf G i v0 →
      (restrictG G (A \ brOf G i v0)).Reachable x i := by
    intro x t q
    induction q with
    | nil =>
      intro ht _
      rw [ht]
    | @cons x y t hadj q ih =>
      intro ht hx
      by_cases hxi : x = i
      · rw [hxi]
      by_cases hyi : y = i
      · have hadj' : G.Adj x i := hyi ▸ hadj
        exact (show (restrictG G (A \ brOf G i v0)).Adj x i from ⟨hadj', hx, hiB⟩).reachable
      have hyA : y ∈ A := (h.1 _ _ hadj).2
      have hyB : y ∉ brOf G i v0 := by
        intro hyB
        apply (mem_sdiff.1 hx).2
        exact brOf_closed y x hyB (show (avoidG G i).Adj y x from ⟨hadj.symm, hyi, hxi⟩)
      have hy : y ∈ A \ brOf G i v0 := mem_sdiff.2 ⟨hyA, hyB⟩
      exact (show (restrictG G (A \ brOf G i v0)).Adj x y from ⟨hadj, hx, hy⟩).reachable.trans
        (ih ht hy)
  have key' : ∀ x, x ∈ A \ brOf G i v0 → (restrictG G (A \ brOf G i v0)).Reachable x i := by
    intro x hx
    obtain ⟨p⟩ := h.2.1 x (mem_sdiff.1 hx).1 i hi
    exact key p rfl hx
  refine ⟨fun u v huv => ⟨huv.2.1, huv.2.2⟩, fun u hu v hv => (key' u hu).trans (key' v hv).symm,
    h.2.2.anti (restrictG_le _ _)⟩

lemma decomp_eq (h : IsTreeOn A G) (hv0 : v0 ∈ A) (hv0i : v0 ≠ i) {c : V} (hc : c ∈ brOf G i v0)
    (hic : G.Adj i c) :
    G = restrictG G (brOf G i v0) ⊔ restrictG G (A \ brOf G i v0) ⊔ edge i c := by
  ext u v
  simp only [sup_adj, edge_adj]
  constructor
  · intro huv
    have huA := (h.1 _ _ huv).1
    have hvA := (h.1 _ _ huv).2
    by_cases hu : u ∈ brOf G i v0 <;> by_cases hv : v ∈ brOf G i v0
    · exact Or.inl (Or.inl ⟨huv, hu, hv⟩)
    ·
      have hvi : v = i := by
        by_contra hvi
        have hui : u ≠ i := (mem_erase.1 (brOf_subset h hv0 hv0i hu)).1
        exact hv (brOf_closed u v hu (show (avoidG G i).Adj u v from ⟨huv, hui, hvi⟩))
      subst hvi
      have := root_unique h hu hc huv.symm hic
      subst this
      exact Or.inr ⟨Or.inr ⟨rfl, rfl⟩, G.ne_of_adj huv⟩
    · have hui : u = i := by
        by_contra hui
        have hvi : v ≠ i := (mem_erase.1 (brOf_subset h hv0 hv0i hv)).1
        exact hu (brOf_closed v u hv (show (avoidG G i).Adj v u from ⟨huv.symm, hvi, hui⟩))
      subst hui
      have := root_unique h hv hc huv hic
      subst this
      exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, G.ne_of_adj huv⟩
    · exact Or.inl (Or.inr ⟨huv, mem_sdiff.2 ⟨huA, hu⟩, mem_sdiff.2 ⟨hvA, hv⟩⟩)
  · rintro ((h1 | h1) | ⟨h1 | h1, -⟩)
    · exact h1.1
    · exact h1.1
    · rw [h1.1, h1.2]; exact hic
    · rw [h1.1, h1.2]; exact hic.symm

lemma edgeFinset_decomp (h : IsTreeOn A G) (hi : i ∈ A) (hv0 : v0 ∈ A) (hv0i : v0 ≠ i) {c : V}
    (hc : c ∈ brOf G i v0) (hic : G.Adj i c) :
    G.edgeFinset = insert s(i, c) ((restrictG G (brOf G i v0)).edgeFinset ∪
      (restrictG G (A \ brOf G i v0)).edgeFinset) ∧
    s(i, c) ∉ (restrictG G (brOf G i v0)).edgeFinset ∪ (restrictG G (A \ brOf G i v0)).edgeFinset ∧
    Disjoint (restrictG G (brOf G i v0)).edgeFinset (restrictG G (A \ brOf G i v0)).edgeFinset := by
  have hiB : i ∉ brOf G i v0 := fun h' => by
    have := brOf_subset h hv0 hv0i h'
    simp at this
  have hci : i ≠ c := G.ne_of_adj hic
  refine ⟨?_, ?_, ?_⟩
  · ext e
    induction e using Sym2.ind with
    | h u v =>
      have hG := congrArg (fun H : SimpleGraph V => H.Adj u v) (decomp_eq h hv0 hv0i hc hic)
      simp only [mem_edgeFinset, mem_edgeSet, mem_insert, mem_union]
      rw [hG]
      simp only [sup_adj, edge_adj, Sym2.eq_iff]
      constructor
      · rintro ((h1 | h1) | ⟨h1, -⟩)
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr h1)
        · rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl (Or.inl ⟨rfl, rfl⟩)
          · exact Or.inl (Or.inr ⟨rfl, rfl⟩)
      · rintro (h1 | h1 | h1)
        · refine Or.inr ⟨?_, ?_⟩
          · rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact Or.inl ⟨rfl, rfl⟩
            · exact Or.inr ⟨rfl, rfl⟩
          · rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hci
            · exact hci.symm
        · exact Or.inl (Or.inl h1)
        · exact Or.inl (Or.inr h1)
  · simp only [mem_union, mem_edgeFinset, mem_edgeSet, not_or]
    exact ⟨fun h1 => hiB h1.2.1, fun h1 => (mem_sdiff.1 h1.2.2).2 hc⟩
  · rw [Finset.disjoint_left]
    intro e he1 he2
    induction e using Sym2.ind with
    | h u v =>
      simp only [mem_edgeFinset, mem_edgeSet] at he1 he2
      exact (mem_sdiff.1 he2.2.1).2 he1.2.1

lemma weight_decomp (κ : Sym2 V → ℝ) (h : IsTreeOn A G) (hi : i ∈ A) (hv0 : v0 ∈ A) (hv0i : v0 ≠ i)
    {c : V} (hc : c ∈ brOf G i v0) (hic : G.Adj i c) :
    ∏ e ∈ G.edgeFinset, κ e = κ s(i, c) * (∏ e ∈ (restrictG G (brOf G i v0)).edgeFinset, κ e) *
      ∏ e ∈ (restrictG G (A \ brOf G i v0)).edgeFinset, κ e := by
  obtain ⟨h1, h2, h3⟩ := edgeFinset_decomp h hi hv0 hv0i hc hic
  rw [h1, prod_insert h2, prod_union h3, mul_assoc]

end Split

lemma tps_nonneg (κ : Sym2 V → ℝ) (hκ : ∀ e, 0 ≤ κ e) (A : Finset V) : 0 ≤ tps κ A :=
  sum_nonneg fun _ _ => prod_nonneg fun e _ => hκ e

lemma tps_singleton (κ : Sym2 V → ℝ) (i : V) : tps κ {i} = 1 := by
  unfold tps
  have : univ.filter (IsTreeOn ({i} : Finset V)) = {⊥} := by
    ext G
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨eq_bot_of_isTreeOn_singleton, fun h => h ▸ isTreeOn_singleton i⟩
  rw [this, sum_singleton]
  apply prod_eq_one
  intro e he
  simp only [SimpleGraph.edgeFinset, Set.mem_toFinset] at he
  simp at he

theorem tps_le_split (κ : Sym2 V → ℝ) (hκ : ∀ e, 0 ≤ κ e) {A : Finset V} {i v0 : V} (hi : i ∈ A)
    (hv0 : v0 ∈ A) (hv0i : v0 ≠ i) :
    tps κ A ≤ ∑ B0 ∈ (A.erase i).powerset.filter (fun B0 => v0 ∈ B0),
      ∑ c ∈ B0, κ s(i, c) * tps κ B0 * tps κ (A \ B0) := by
  classical
  set Y := ((A.erase i).powerset.filter (fun B0 => v0 ∈ B0)).sigma
    (fun B0 => B0 ×ˢ ((univ.filter (IsTreeOn B0)) ×ˢ (univ.filter (IsTreeOn (A \ B0))))) with hY
  set root : SimpleGraph V → V := fun G =>
    if hG : ∃ c ∈ brOf G i v0, G.Adj i c then hG.choose else i with hroot
  set φ : SimpleGraph V → (_ : Finset V) × (V × SimpleGraph V × SimpleGraph V) := fun G =>
    ⟨brOf G i v0, (root G, restrictG G (brOf G i v0), restrictG G (A \ brOf G i v0))⟩ with hφ
  set H : (_ : Finset V) × (V × SimpleGraph V × SimpleGraph V) → ℝ := fun y =>
    κ s(i, y.2.1) * (∏ e ∈ y.2.2.1.edgeFinset, κ e) * ∏ e ∈ y.2.2.2.edgeFinset, κ e with hH
  have hroot_spec : ∀ G, IsTreeOn A G → root G ∈ brOf G i v0 ∧ G.Adj i (root G) := by
    intro G hG
    have hex := exists_root hG hi hv0 hv0i
    simp only [hroot, dif_pos hex]
    exact hex.choose_spec
  have hw : ∀ G ∈ univ.filter (IsTreeOn A), ∏ e ∈ G.edgeFinset, κ e = H (φ G) := by
    intro G hG
    simp only [mem_filter, mem_univ, true_and] at hG
    obtain ⟨hr1, hr2⟩ := hroot_spec G hG
    rw [weight_decomp κ hG hi hv0 hv0i hr1 hr2]
  have hinj : Set.InjOn φ (univ.filter (IsTreeOn A) : Set (SimpleGraph V)) := by
    intro G hG G' hG' heq
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hG hG'
    simp only [hφ, Sigma.mk.injEq] at heq
    obtain ⟨hb, hrest⟩ := heq
    have hrest' := eq_of_heq hrest
    simp only [Prod.mk.injEq] at hrest'
    obtain ⟨hr, h1, h2⟩ := hrest'
    obtain ⟨hr1, hr2⟩ := hroot_spec G hG
    obtain ⟨hr1', hr2'⟩ := hroot_spec G' hG'
    rw [decomp_eq hG hv0 hv0i hr1 hr2, decomp_eq hG' hv0 hv0i hr1' hr2', h1, h2, hr]
  have hmaps : ∀ G ∈ univ.filter (IsTreeOn A), φ G ∈ Y := by
    intro G hG
    simp only [mem_filter, mem_univ, true_and] at hG
    obtain ⟨hr1, -⟩ := hroot_spec G hG
    simp only [hY, hφ, mem_sigma, mem_filter, mem_powerset, mem_product, mem_univ, true_and]
    exact ⟨⟨brOf_subset hG hv0 hv0i, mem_brOf_self⟩, hr1, isTreeOn_brOf hG hv0 hv0i,
      isTreeOn_compl hG hi hv0 hv0i⟩
  have hH0 : ∀ y, 0 ≤ H y := fun y => mul_nonneg (mul_nonneg (hκ _)
    (prod_nonneg fun e _ => hκ e)) (prod_nonneg fun e _ => hκ e)
  calc tps κ A = ∑ G ∈ univ.filter (IsTreeOn A), H (φ G) := sum_congr rfl hw
    _ = ∑ y ∈ (univ.filter (IsTreeOn A)).image φ, H y := (sum_image hinj).symm
    _ ≤ ∑ y ∈ Y, H y := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro y hy
          rw [mem_image] at hy
          obtain ⟨G, hG, rfl⟩ := hy
          exact hmaps G hG
        · intro y _ _
          exact hH0 y
    _ = _ := by
        rw [hY, sum_sigma]
        apply sum_congr rfl
        intro B0 _
        rw [sum_product]
        apply sum_congr rfl
        intro c _
        rw [sum_product]
        simp only [hH, tps, mul_sum, sum_mul]
        rw [sum_comm]

theorem rtp_split (κ : V → V → ℝ) (M : ℕ) {A : Finset V} {i v0 : V} (hi : i ∈ A) (hv0 : v0 ∈ A.erase i) :
    rtp κ (M + 1) A i = ∑ B0 ∈ (A.erase i).powerset.filter (fun B0 => v0 ∈ B0),
      (∑ c ∈ B0, κ i c * rtp κ M B0 c) * rtp κ (M + 1) (A \ B0) i := by
  set φ : Finset V → ℝ := fun B => ∑ c ∈ B, κ i c * rtp κ M B c with hφ
  have hcore := sum_core (A.erase i) (fun D QQ => if v0 ∈ D then φ D * ∏ B ∈ QQ, φ B else 0)
  have hR : ∑ PP ∈ setParts (A.erase i), ∑ D ∈ PP,
      (if v0 ∈ D then φ D * ∏ B ∈ PP.erase D, φ B else 0) = rtp κ (M + 1) A i := by
    simp only [rtp, if_pos hi]
    apply sum_congr rfl
    intro PP hPP
    rw [mem_setParts] at hPP
    have : ∀ D ∈ PP, (if v0 ∈ D then φ D * ∏ B ∈ PP.erase D, φ B else 0) =
        (if v0 ∈ D then ∏ B ∈ PP, φ B else 0) := by
      intro D hD
      by_cases hvD : v0 ∈ D
      · simp only [if_pos hvD]
        exact mul_prod_erase PP φ hD
      · simp only [if_neg hvD]
    rw [sum_congr rfl this, ← sum_filter, sum_const, hPP.card_filter_mem hv0, one_smul]
  rw [← hR, ← hcore]
  have e1 : ∀ D ∈ (A.erase i).powerset.filter (fun D => D.Nonempty),
      ∑ QQ ∈ setParts ((A.erase i) \ D), (if v0 ∈ D then φ D * ∏ B ∈ QQ, φ B else 0) =
      if v0 ∈ D then φ D * rtp κ (M + 1) (A \ D) i else 0 := by
    intro D hD
    simp only [mem_filter, mem_powerset] at hD
    have hiD : i ∈ A \ D := mem_sdiff.2 ⟨hi, fun h' => by simpa using hD.1 h'⟩
    by_cases hvD : v0 ∈ D
    · simp only [if_pos hvD, rtp, if_pos hiD, mul_sum]
      rw [show (A.erase i) \ D = (A \ D).erase i by ext x; simp only [mem_sdiff, mem_erase]; tauto]
    · simp only [if_neg hvD, sum_const_zero]
  rw [sum_congr rfl e1, ← sum_filter, filter_filter]
  apply sum_congr _ (fun _ _ => rfl)
  ext D
  simp only [mem_filter, mem_powerset]
  constructor
  · rintro ⟨hD, -, h⟩
    exact ⟨hD, h⟩
  · rintro ⟨hD, h⟩
    exact ⟨hD, ⟨v0, h⟩, h⟩

theorem tps_le_rtp (κ : Sym2 V → ℝ) (hκ : ∀ e, 0 ≤ κ e) (N : ℕ) :
    ∀ (A : Finset V) (i : V), i ∈ A → A.card ≤ N + 1 → tps κ A ≤ rtp (fun a b => κ s(a, b)) N A i := by
  induction N with
  | zero =>
    intro A i hi hA
    have : A = {i} := by
      rw [eq_singleton_iff_unique_mem]
      exact ⟨hi, fun x hx => card_le_one.1 (by omega) x hx i hi⟩
    subst this
    rw [tps_singleton]
    simp [rtp]
  | succ M ih =>
    intro A
    refine Finset.strongInduction (p := fun A => ∀ i, i ∈ A → A.card ≤ M + 1 + 1 →
      tps κ A ≤ rtp (fun a b => κ s(a, b)) (M + 1) A i) (fun A ihA => ?_) A
    intro i hi hA
    by_cases hAi : A = {i}
    · subst hAi
      rw [tps_singleton]
      simp [rtp, setParts_empty]
    obtain ⟨v0, hv0A, hv0i⟩ : ∃ v0 ∈ A, v0 ≠ i := by
      by_contra hc
      simp only [not_exists, not_and, not_not] at hc
      exact hAi (eq_singleton_iff_unique_mem.2 ⟨hi, hc⟩)
    refine (tps_le_split κ hκ hi hv0A hv0i).trans ?_
    rw [rtp_split (fun a b => κ s(a, b)) M hi (mem_erase.2 ⟨hv0i, hv0A⟩)]
    apply sum_le_sum
    intro B0 hB0
    simp only [mem_filter, mem_powerset] at hB0
    have hB0card : B0.card ≤ M + 1 := by
      have := card_le_card hB0.1
      rw [card_erase_of_mem hi] at this
      omega
    have hsub : A \ B0 ⊂ A := sdiff_ssubset (hB0.1.trans (erase_subset i A)) ⟨v0, hB0.2⟩
    have hiA : i ∈ A \ B0 := mem_sdiff.2 ⟨hi, fun h' => by simpa using hB0.1 h'⟩
    have hle2 := ihA (A \ B0) hsub i hiA ((card_le_card hsub.subset).trans hA)
    rw [sum_mul]
    apply sum_le_sum
    intro c hc
    have hle1 := ih B0 c hc hB0card
    calc κ s(i, c) * tps κ B0 * tps κ (A \ B0)
        ≤ κ s(i, c) * rtp (fun a b => κ s(a, b)) M B0 c *
            rtp (fun a b => κ s(a, b)) (M + 1) (A \ B0) i := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hle1 (hκ _)) hle2 (tps_nonneg κ hκ _)
          exact mul_nonneg (hκ _) (rtp_nonneg _ (fun a b => hκ _) M _ _)
      _ = _ := rfl

end TreeConv

end

end PolymerGas
