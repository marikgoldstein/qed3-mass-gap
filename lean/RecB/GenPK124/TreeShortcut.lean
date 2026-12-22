import ShipBase.B3
import NewLean.Lib.PolymerGasTrees

open Finset SimpleGraph PolymerGas

namespace RecB.GenPK124.TS

open scoped Classical

variable {N : Type*} [Fintype N] [DecidableEq N]

section Aux

variable {V : Type*} [Fintype V]

noncomputable def T (ρ : V → V → ℝ) (Γ : SimpleGraph V) : ℝ :=
  ∑ x, ∑ y, if Γ.Adj x y then ρ x y else 0

lemma T_nonneg (ρ : V → V → ℝ) (hρ0 : ∀ x y, 0 ≤ ρ x y) (Γ : SimpleGraph V) : 0 ≤ T ρ Γ := by
  unfold T
  refine sum_nonneg fun x _ => sum_nonneg fun y _ => ?_
  by_cases h : Γ.Adj x y
  · rw [ite_eq_left h]; exact hρ0 x y
  · rw [ite_eq_right h]

lemma T_bot (ρ : V → V → ℝ) : T ρ (⊥ : SimpleGraph V) = 0 := by
  unfold T
  refine sum_eq_zero fun x _ => sum_eq_zero fun y _ => ?_
  rw [ite_eq_right]
  simp

lemma T_sup_le (ρ : V → V → ℝ) (hρ0 : ∀ x y, 0 ≤ ρ x y) (H1 H2 : SimpleGraph V) :
    T ρ (H1 ⊔ H2) ≤ T ρ H1 + T ρ H2 := by
  unfold T
  rw [← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  have h0 := hρ0 x y
  by_cases h1 : H1.Adj x y <;> by_cases h2 : H2.Adj x y <;> simp [sup_adj, h1, h2, h0]

lemma T_sup_eq (ρ : V → V → ℝ) (H1 H2 : SimpleGraph V) (hd : ∀ x y, H1.Adj x y → ¬ H2.Adj x y) :
    T ρ (H1 ⊔ H2) = T ρ H1 + T ρ H2 := by
  unfold T
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  by_cases h1 : H1.Adj x y <;> by_cases h2 : H2.Adj x y
  · exact absurd h2 (hd x y h1)
  all_goals simp [sup_adj, h1, h2]

lemma sum_pair_ite (p q : V) (r : ℝ) : (∑ x : V, ∑ y : V, if x = p ∧ y = q then r else 0) = r := by
  rw [sum_eq_single p, sum_eq_single q]
  · simp
  · intro y _ hy; simp [hy]
  · intro h; exact absurd (mem_univ _) h
  · intro x _ hx
    refine sum_eq_zero fun y _ => ?_
    simp [hx]
  · intro h; exact absurd (mem_univ _) h

lemma T_edge (ρ : V → V → ℝ) {a b : V} (hab : a ≠ b) : T ρ (edge a b) = ρ a b + ρ b a := by
  have key : T ρ (edge a b) = ∑ x : V, ∑ y : V,
      ((if x = a ∧ y = b then ρ a b else 0) + (if x = b ∧ y = a then ρ b a else 0)) := by
    unfold T
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    by_cases h1 : x = a ∧ y = b
    · obtain ⟨rfl, rfl⟩ := h1
      have hadj : (edge x y).Adj x y := by
        rw [edge_adj]; exact ⟨Or.inl ⟨rfl, rfl⟩, hab⟩
      rw [ite_eq_left hadj, ite_eq_left ⟨rfl, rfl⟩, ite_eq_right (fun h => hab h.1), add_zero]
    · by_cases h2 : x = b ∧ y = a
      · obtain ⟨rfl, rfl⟩ := h2
        have hadj : (edge y x).Adj x y := by
          rw [edge_adj]; exact ⟨Or.inr ⟨rfl, rfl⟩, hab.symm⟩
        rw [ite_eq_left hadj, ite_eq_right h1, ite_eq_left ⟨rfl, rfl⟩, zero_add]
      · have hadj : ¬ (edge a b).Adj x y := by
          rw [edge_adj]
          rintro ⟨h | h, -⟩
          · exact h1 h
          · exact h2 h
        rw [ite_eq_right hadj, ite_eq_right h1, ite_eq_right h2, add_zero]
  rw [key]
  simp only [sum_add_distrib]
  rw [sum_pair_ite, sum_pair_ite]

lemma T_join_le (ρ : V → V → ℝ) (hρ0 : ∀ x y, 0 ≤ ρ x y) (Γ₁ Γ₂ : SimpleGraph V) {a b : V}
    (hab : a ≠ b) : T ρ (Γ₁ ⊔ Γ₂ ⊔ edge a b) ≤ T ρ Γ₁ + T ρ Γ₂ + (ρ a b + ρ b a) := by
  have h1 := T_sup_le ρ hρ0 (Γ₁ ⊔ Γ₂) (edge a b)
  have h2 := T_sup_le ρ hρ0 Γ₁ Γ₂
  rw [T_edge ρ hab] at h1
  linarith

lemma sumA_eq_T (ρ : V → V → ℝ) {A : Finset V} {Γ : SimpleGraph V}
    (h : ∀ x y, Γ.Adj x y → x ∈ A ∧ y ∈ A) :
    (∑ x ∈ A, ∑ y ∈ A, if Γ.Adj x y then ρ x y else 0) = T ρ Γ := by
  unfold T
  calc (∑ x ∈ A, ∑ y ∈ A, if Γ.Adj x y then ρ x y else 0)
      = ∑ x ∈ A, ∑ y, if Γ.Adj x y then ρ x y else 0 := by
        refine sum_congr rfl fun x _ => ?_
        apply sum_subset (subset_univ A)
        intro y _ hy
        rw [ite_eq_right]
        exact fun hxy => hy (h x y hxy).2
    _ = ∑ x, ∑ y, if Γ.Adj x y then ρ x y else 0 := by
        apply sum_subset (subset_univ A)
        intro x _ hx
        refine sum_eq_zero fun y _ => ?_
        rw [ite_eq_right]
        exact fun hxy => hx (h x y hxy).1

lemma T_split (ρ : V → V → ℝ) {A : Finset V} {G : SimpleGraph V} {i v0 c : V} (h : IsTreeOn A G)
    (hv0 : v0 ∈ A) (hv0i : v0 ≠ i) (hc : c ∈ brOf G i v0) (hic : G.Adj i c) :
    T ρ G = T ρ (restrictG G (brOf G i v0)) + T ρ (restrictG G (A \ brOf G i v0)) +
      (ρ i c + ρ c i) := by
  have hiB : i ∉ brOf G i v0 := fun h' => by
    have := brOf_subset h hv0 hv0i h'
    simp at this
  have hne : i ≠ c := G.ne_of_adj hic
  calc T ρ G = T ρ (restrictG G (brOf G i v0) ⊔ restrictG G (A \ brOf G i v0) ⊔ edge i c) :=
        congrArg (T ρ) (decomp_eq h hv0 hv0i hc hic)
    _ = T ρ (restrictG G (brOf G i v0) ⊔ restrictG G (A \ brOf G i v0)) + T ρ (edge i c) := by
        apply T_sup_eq
        intro x y hxy he
        rw [edge_adj] at he
        rw [sup_adj] at hxy
        rcases hxy with hxy | hxy
        · rcases he.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hiB (h1 ▸ hxy.2.1)
          · exact hiB (h2 ▸ hxy.2.2)
        · rcases he.1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact (mem_sdiff.1 hxy.2.2).2 (h2 ▸ hc)
          · exact (mem_sdiff.1 hxy.2.1).2 (h1 ▸ hc)
    _ = _ := by
        rw [T_sup_eq, T_edge ρ hne]
        intro x y h1 h2
        exact (mem_sdiff.1 h2.2.1).2 h1.2.1

lemma tree_split (ρ : V → V → ℝ) {A : Finset V} {G : SimpleGraph V} (hG : IsTreeOn A G) {i : V}
    (hi : i ∈ A) (hAi : A ≠ {i}) :
    ∃ (B0 : Finset V) (c : V) (G1 G2 : SimpleGraph V), B0 ⊂ A ∧ A \ B0 ⊂ A ∧ B0 ⊆ A ∧ i ∈ A \ B0 ∧
      c ∈ B0 ∧ IsTreeOn B0 G1 ∧ IsTreeOn (A \ B0) G2 ∧
      T ρ G = T ρ G1 + T ρ G2 + (ρ i c + ρ c i) := by
  obtain ⟨v0, hv0A, hv0i⟩ : ∃ v0 ∈ A, v0 ≠ i := by
    by_contra hc
    simp only [not_exists, not_and, not_not] at hc
    exact hAi (eq_singleton_iff_unique_mem.2 ⟨hi, hc⟩)
  obtain ⟨c, hcB, hic⟩ := exists_root hG hi hv0A hv0i
  have hB0sub : brOf G i v0 ⊆ A.erase i := brOf_subset hG hv0A hv0i
  have hB0A : brOf G i v0 ⊆ A := hB0sub.trans (erase_subset i A)
  have hiB : i ∉ brOf G i v0 := fun h' => by simpa using hB0sub h'
  exact ⟨brOf G i v0, c, restrictG G (brOf G i v0), restrictG G (A \ brOf G i v0),
    ⟨hB0A, fun h => hiB (h hi)⟩, sdiff_ssubset hB0A ⟨v0, mem_brOf_self⟩, hB0A,
    mem_sdiff.2 ⟨hi, hiB⟩, hcB, isTreeOn_brOf hG hv0A hv0i, isTreeOn_compl hG hi hv0A hv0i,
    T_split ρ hG hv0A hv0i hcB hic⟩

def GoodOn (R : Finset V) (Γ : SimpleGraph V) : Prop :=
  (∀ x y, Γ.Adj x y → x ∈ R ∧ y ∈ R) ∧ (∀ x ∈ R, ∀ y ∈ R, Γ.Reachable x y)

omit [Fintype V] in
lemma goodOn_join {R1 R2 : Finset V} {Γ₁ Γ₂ : SimpleGraph V} (h1 : GoodOn R1 Γ₁)
    (h2 : GoodOn R2 Γ₂) {a b : V} (ha : a ∈ R1) (hb : b ∈ R2) (hab : a ≠ b) :
    GoodOn (R1 ∪ R2) (Γ₁ ⊔ Γ₂ ⊔ edge a b) := by
  have hle1 : Γ₁ ≤ Γ₁ ⊔ Γ₂ ⊔ edge a b := le_sup_left.trans le_sup_left
  have hle2 : Γ₂ ≤ Γ₁ ⊔ Γ₂ ⊔ edge a b := le_sup_right.trans le_sup_left
  have hadj : (Γ₁ ⊔ Γ₂ ⊔ edge a b).Adj a b := by
    rw [sup_adj, edge_adj]; exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, hab⟩
  have hra : ∀ x ∈ R1 ∪ R2, (Γ₁ ⊔ Γ₂ ⊔ edge a b).Reachable x a := by
    intro x hx
    rcases mem_union.1 hx with hx | hx
    · exact (h1.2 x hx a ha).mono hle1
    · exact ((h2.2 x hx b hb).mono hle2).trans hadj.reachable.symm
  refine ⟨?_, fun x hx y hy => (hra x hx).trans (hra y hy).symm⟩
  intro x y hxy
  rw [sup_adj, sup_adj, edge_adj] at hxy
  rcases hxy with (h | h) | ⟨h | h, -⟩
  · exact ⟨mem_union_left _ (h1.1 x y h).1, mem_union_left _ (h1.1 x y h).2⟩
  · exact ⟨mem_union_right _ (h2.1 x y h).1, mem_union_right _ (h2.1 x y h).2⟩
  · rw [h.1, h.2]; exact ⟨mem_union_left _ ha, mem_union_right _ hb⟩
  · rw [h.1, h.2]; exact ⟨mem_union_right _ hb, mem_union_left _ ha⟩

theorem rooted (isReg : V → Prop) [DecidablePred isReg] (ρ : V → V → ℝ)
    (hρ0 : ∀ x y, 0 ≤ ρ x y) (hρs : ∀ x y, ρ x y = ρ y x)
    (hρtri : ∀ x y z, ¬ isReg y → ρ x z ≤ ρ x y + ρ y z) :
    ∀ (A : Finset V) (G : SimpleGraph V), IsTreeOn A G → ∀ i ∈ A, (A.filter isReg).Nonempty →
      (isReg i → ∃ Γ, GoodOn (A.filter isReg) Γ ∧ T ρ Γ ≤ 2 * T ρ G) ∧
      (¬ isReg i → ∃ Γ, GoodOn (A.filter isReg) Γ ∧ ∃ f ∈ A.filter isReg, ∃ l ∈ A.filter isReg,
        T ρ Γ + 2 * ρ i f + 2 * ρ i l ≤ 2 * T ρ G) := by
  intro A
  refine Finset.strongInduction (p := fun A => ∀ (G : SimpleGraph V), IsTreeOn A G → ∀ i ∈ A,
    (A.filter isReg).Nonempty →
      (isReg i → ∃ Γ, GoodOn (A.filter isReg) Γ ∧ T ρ Γ ≤ 2 * T ρ G) ∧
      (¬ isReg i → ∃ Γ, GoodOn (A.filter isReg) Γ ∧ ∃ f ∈ A.filter isReg, ∃ l ∈ A.filter isReg,
        T ρ Γ + 2 * ρ i f + 2 * ρ i l ≤ 2 * T ρ G)) (fun A ih => ?_) A
  intro G hG i hi hR
  by_cases hAi : A = {i}
  · subst hAi
    have hreg : isReg i := by
      obtain ⟨x, hx⟩ := hR
      rw [mem_filter, mem_singleton] at hx
      exact hx.1 ▸ hx.2
    refine ⟨fun _ => ⟨⊥, ⟨?_, ?_⟩, ?_⟩, fun h => absurd hreg h⟩
    · intro x y hxy
      exact absurd hxy (by simp)
    · intro x hx y hy
      rw [mem_filter, mem_singleton] at hx hy
      rw [hx.1, hy.1]
    · rw [T_bot]
      have := T_nonneg ρ hρ0 G
      linarith
  obtain ⟨B0, c, G1, G2, hss1, hss2, hB0A, hi2, hcB, hT1, hT2, hTG⟩ := tree_split ρ hG hi hAi
  have hsym := hρs i c
  have hρic := hρ0 i c
  have hRA : A.filter isReg = B0.filter isReg ∪ (A \ B0).filter isReg := by
    rw [← filter_union, union_sdiff_of_subset hB0A]
  have hin1 : ∀ a ∈ B0.filter isReg, a ∈ A.filter isReg := fun a ha => by
    rw [hRA]; exact mem_union_left _ ha
  have hin2 : ∀ a ∈ (A \ B0).filter isReg, a ∈ A.filter isReg := fun a ha => by
    rw [hRA]; exact mem_union_right _ ha
  have ih1 := ih B0 hss1 G1 hT1 c hcB
  have ih2 := ih (A \ B0) hss2 G2 hT2 i hi2
  have hn1 := T_nonneg ρ hρ0 G1
  have hn2 := T_nonneg ρ hρ0 G2
  have hRA1 : (A \ B0).filter isReg = ∅ → A.filter isReg = B0.filter isReg := by
    intro h; rw [hRA, h, union_empty]
  have hRA2 : B0.filter isReg = ∅ → A.filter isReg = (A \ B0).filter isReg := by
    intro h; rw [hRA, h, empty_union]
  have hdisj : ∀ a ∈ B0.filter isReg, ∀ b ∈ (A \ B0).filter isReg, a ≠ b := by
    intro a ha b hb hab
    subst hab
    exact (mem_sdiff.1 (mem_filter.1 hb).1).2 (mem_filter.1 ha).1
  constructor
  · intro hreg
    have hi1 : i ∈ (A \ B0).filter isReg := mem_filter.2 ⟨hi2, hreg⟩
    obtain ⟨Γ₂, hg2, hb2⟩ := (ih2 ⟨i, hi1⟩).1 hreg
    by_cases hR1 : (B0.filter isReg).Nonempty
    · by_cases hcreg : isReg c
      ·
        obtain ⟨Γ₁, hg1, hb1⟩ := (ih1 hR1).1 hcreg
        have hc1 : c ∈ B0.filter isReg := mem_filter.2 ⟨hcB, hcreg⟩
        have hne := hdisj c hc1 i hi1
        refine ⟨Γ₁ ⊔ Γ₂ ⊔ edge c i, by rw [hRA]; exact goodOn_join hg1 hg2 hc1 hi1 hne, ?_⟩
        have := T_join_le ρ hρ0 Γ₁ Γ₂ hne
        linarith
      ·
        obtain ⟨Γ₁, hg1, f, hf, l, hl, hb1⟩ := (ih1 hR1).2 hcreg
        have hne := hdisj f hf i hi1
        refine ⟨Γ₁ ⊔ Γ₂ ⊔ edge f i, by rw [hRA]; exact goodOn_join hg1 hg2 hf hi1 hne, ?_⟩
        have := T_join_le ρ hρ0 Γ₁ Γ₂ hne
        have t1 := hρtri f c i hcreg
        have s1 := hρs f c
        have s2 := hρs f i
        have p1 := hρ0 c l
        linarith
    ·
      rw [not_nonempty_iff_eq_empty] at hR1
      refine ⟨Γ₂, by rw [hRA2 hR1]; exact hg2, ?_⟩
      linarith
  · intro hnreg
    by_cases hR1 : (B0.filter isReg).Nonempty
    · by_cases hR2 : ((A \ B0).filter isReg).Nonempty
      · obtain ⟨Γ₂, hg2, f₂, hf₂, l₂, hl₂, hb2⟩ := (ih2 hR2).2 hnreg
        by_cases hcreg : isReg c
        ·
          obtain ⟨Γ₁, hg1, hb1⟩ := (ih1 hR1).1 hcreg
          have hc1 : c ∈ B0.filter isReg := mem_filter.2 ⟨hcB, hcreg⟩
          have hne := hdisj c hc1 f₂ hf₂
          refine ⟨Γ₁ ⊔ Γ₂ ⊔ edge c f₂, by rw [hRA]; exact goodOn_join hg1 hg2 hc1 hf₂ hne,
            c, hin1 c hc1, l₂, hin2 l₂ hl₂, ?_⟩
          have := T_join_le ρ hρ0 Γ₁ Γ₂ hne
          have t1 := hρtri c i f₂ hnreg
          have s1 := hρs f₂ c
          linarith
        ·
          obtain ⟨Γ₁, hg1, f₁, hf₁, l₁, hl₁, hb1⟩ := (ih1 hR1).2 hcreg
          have hne := hdisj l₁ hl₁ f₂ hf₂
          refine ⟨Γ₁ ⊔ Γ₂ ⊔ edge l₁ f₂, by rw [hRA]; exact goodOn_join hg1 hg2 hl₁ hf₂ hne,
            f₁, hin1 f₁ hf₁, l₂, hin2 l₂ hl₂, ?_⟩
          have := T_join_le ρ hρ0 Γ₁ Γ₂ hne
          have t1 := hρtri l₁ c f₂ hcreg
          have t2 := hρtri c i f₂ hnreg
          have t3 := hρtri i c f₁ hcreg
          have s1 := hρs f₂ l₁
          have s2 := hρs l₁ c
          linarith
      · rw [not_nonempty_iff_eq_empty] at hR2
        by_cases hcreg : isReg c
        ·
          obtain ⟨Γ₁, hg1, hb1⟩ := (ih1 hR1).1 hcreg
          have hc1 : c ∈ B0.filter isReg := mem_filter.2 ⟨hcB, hcreg⟩
          refine ⟨Γ₁, by rw [hRA1 hR2]; exact hg1, c, hin1 c hc1, c, hin1 c hc1, ?_⟩
          linarith
        ·
          obtain ⟨Γ₁, hg1, f₁, hf₁, l₁, hl₁, hb1⟩ := (ih1 hR1).2 hcreg
          refine ⟨Γ₁, by rw [hRA1 hR2]; exact hg1, f₁, hin1 f₁ hf₁, l₁, hin1 l₁ hl₁, ?_⟩
          have t1 := hρtri i c f₁ hcreg
          have t2 := hρtri i c l₁ hcreg
          linarith
    ·
      rw [not_nonempty_iff_eq_empty] at hR1
      have hR2 : ((A \ B0).filter isReg).Nonempty := by rw [← hRA2 hR1]; exact hR
      obtain ⟨Γ₂, hg2, f₂, hf₂, l₂, hl₂, hb2⟩ := (ih2 hR2).2 hnreg
      refine ⟨Γ₂, by rw [hRA2 hR1]; exact hg2, f₂, hin2 f₂ hf₂, l₂, hin2 l₂ hl₂, ?_⟩
      linarith

theorem tree_T_count : ∀ (A : Finset V) (G : SimpleGraph V), IsTreeOn A G → A.Nonempty →
    T (fun _ _ => (1 : ℝ)) G + 2 ≤ 2 * A.card := by
  intro A
  refine Finset.strongInduction (p := fun A => ∀ (G : SimpleGraph V), IsTreeOn A G → A.Nonempty →
    T (fun _ _ => (1 : ℝ)) G + 2 ≤ 2 * A.card) (fun A ih => ?_) A
  intro G hG hA
  obtain ⟨i, hi⟩ := hA
  by_cases hAi : A = {i}
  · subst hAi
    rw [eq_bot_of_isTreeOn_singleton hG, T_bot]
    simp
  obtain ⟨B0, c, G1, G2, hss1, hss2, hB0A, hi2, hcB, hT1, hT2, hTG⟩ :=
    tree_split (fun _ _ => (1 : ℝ)) hG hi hAi
  have h1 := ih B0 hss1 G1 hT1 ⟨c, hcB⟩
  have h2 := ih (A \ B0) hss2 G2 hT2 ⟨i, hi2⟩
  have hcard : (A.card : ℝ) = (A \ B0).card + B0.card := by
    have := card_sdiff_add_card_eq_card hB0A
    exact_mod_cast this.symm
  rw [hTG, hcard]
  linarith

end Aux

theorem tree_shortcut (isReg : N → Prop) [DecidablePred isReg] (ρ : N → N → ℝ)
    (hρ0 : ∀ x y, 0 ≤ ρ x y) (hρs : ∀ x y, ρ x y = ρ y x)
    (hρtri : ∀ x y z, ¬ isReg y → ρ x z ≤ ρ x y + ρ y z)
    {A : Finset N} {G : SimpleGraph N} (hG : IsTreeOn A G) (hR : (A.filter isReg).Nonempty) :
    ∃ Γ : SimpleGraph N, (∀ x y, Γ.Adj x y → x ∈ A.filter isReg ∧ y ∈ A.filter isReg) ∧
      (∀ x ∈ A.filter isReg, ∀ y ∈ A.filter isReg, Γ.Reachable x y) ∧
      (∑ x ∈ A, ∑ y ∈ A, if Γ.Adj x y then ρ x y else 0) ≤
        2 * ∑ x ∈ A, ∑ y ∈ A, if G.Adj x y then ρ x y else 0 := by
  obtain ⟨r, hr⟩ := hR
  have hr' := mem_filter.1 hr
  obtain ⟨Γ, hg, hb⟩ := (rooted isReg ρ hρ0 hρs hρtri A G hG r hr'.1 ⟨r, hr⟩).1 hr'.2
  refine ⟨Γ, hg.1, hg.2, ?_⟩
  have hΓA : ∀ x y, Γ.Adj x y → x ∈ A ∧ y ∈ A := fun x y hxy =>
    ⟨(mem_filter.1 (hg.1 x y hxy).1).1, (mem_filter.1 (hg.1 x y hxy).2).1⟩
  rw [sumA_eq_T ρ hΓA, sumA_eq_T ρ hG.1]
  exact hb

theorem tree_adj_count {A : Finset N} {G : SimpleGraph N} (hG : IsTreeOn A G) (hA : A.Nonempty) :
    (∑ x ∈ A, ∑ y ∈ A, if G.Adj x y then (1 : ℝ) else 0) + 2 ≤ 2 * A.card := by
  rw [sumA_eq_T (fun _ _ => (1 : ℝ)) hG.1]
  exact tree_T_count A G hG hA

end RecB.GenPK124.TS
