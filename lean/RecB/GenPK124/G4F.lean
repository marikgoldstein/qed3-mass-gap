import ShipBase.B2
import RecB.GenPK124.G4C4
import RecB.GenPK124.TreeShortcut

set_option autoImplicit false

noncomputable section

open MeasureTheory Finset PolymerGas

open scoped Classical

namespace RecB.GenPK124.G4F

theorem two_mul_sum_lt {m : ℕ} (g : Fin m → Fin m → ℝ) (hs : ∀ a b, g a b = g b a) (h0 : ∀ a, g a a = 0) :
    2 * ∑ a, ∑ b, (if a < b then g a b else 0) = ∑ a, ∑ b, g a b := by
  have hsplit : ∀ a b, g a b = (if a < b then g a b else 0) + (if b < a then g a b else 0) := by
    intro a b
    rcases lt_trichotomy a b with h | h | h
    · rw [if_pos h, if_neg (not_lt.2 h.le), add_zero]
    · subst h; rw [if_neg (lt_irrefl a), add_zero, h0]
    · rw [if_neg (not_lt.2 h.le), if_pos h, zero_add]
  have hswap : ∑ a, ∑ b, (if b < a then g a b else 0) = ∑ a, ∑ b, (if a < b then g a b else 0) := by
    rw [sum_comm]
    apply sum_congr rfl; intro a _
    apply sum_congr rfl; intro b _
    rw [hs]
  calc 2 * ∑ a, ∑ b, (if a < b then g a b else 0)
      = ∑ a, ∑ b, (if a < b then g a b else 0) + ∑ a, ∑ b, (if b < a then g a b else 0) := by
        rw [hswap]; ring
    _ = ∑ a, ∑ b, g a b := by
        rw [← sum_add_distrib]
        apply sum_congr rfl; intro a _
        rw [← sum_add_distrib]
        apply sum_congr rfl; intro b _
        rw [← hsplit]

section Shortcut

variable {N : Type} [Fintype N] [DecidableEq N]

def edgeG (E : Finset (N × N)) : SimpleGraph N where
  Adj x y := x ≠ y ∧ ((x, y) ∈ E ∨ (y, x) ∈ E)
  symm := ⟨fun x y h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun x h => h.1 rfl⟩

theorem edgeG_sum_le (E : Finset (N × N)) (ρ : N → N → ℝ) (hρ0 : ∀ x y, 0 ≤ ρ x y)
    (hρs : ∀ x y, ρ x y = ρ y x) :
    ∑ x, ∑ y, (if (edgeG E).Adj x y then ρ x y else 0) ≤ 2 * ∑ e ∈ E, ρ e.1 e.2 := by
  have h1 : ∀ x y, (if (edgeG E).Adj x y then ρ x y else 0) ≤
      (if (x, y) ∈ E then ρ x y else 0) + (if (y, x) ∈ E then ρ y x else 0) := by
    intro x y
    by_cases hA : (edgeG E).Adj x y
    · rw [if_pos hA]
      rcases hA.2 with h | h
      · rw [if_pos h]
        have : 0 ≤ (if (y, x) ∈ E then ρ y x else 0) := by split_ifs; exact hρ0 y x; exact le_refl 0
        linarith
      · rw [if_pos h, hρs y x]
        have : 0 ≤ (if (x, y) ∈ E then ρ x y else 0) := by split_ifs; exact hρ0 x y; exact le_refl 0
        linarith
    · rw [if_neg hA]
      have h1 : 0 ≤ (if (x, y) ∈ E then ρ x y else 0) := by split_ifs; exact hρ0 x y; exact le_refl 0
      have h2 : 0 ≤ (if (y, x) ∈ E then ρ y x else 0) := by split_ifs; exact hρ0 y x; exact le_refl 0
      linarith
  have hE : ∑ x, ∑ y, (if (x, y) ∈ E then ρ x y else 0) = ∑ e ∈ E, ρ e.1 e.2 := by
    rw [← Fintype.sum_prod_type' (f := fun x y => if (x, y) ∈ E then ρ x y else 0)]
    rw [← sum_filter]
    congr 1
    ext e; simp
  have hE' : ∑ x, ∑ y, (if (y, x) ∈ E then ρ y x else 0) = ∑ e ∈ E, ρ e.1 e.2 := by
    rw [sum_comm]; exact hE
  calc ∑ x, ∑ y, (if (edgeG E).Adj x y then ρ x y else 0)
      ≤ ∑ x, ∑ y, ((if (x, y) ∈ E then ρ x y else 0) + (if (y, x) ∈ E then ρ y x else 0)) :=
        sum_le_sum fun x _ => sum_le_sum fun y _ => h1 x y
    _ = 2 * ∑ e ∈ E, ρ e.1 e.2 := by
        simp only [sum_add_distrib]; rw [hE, hE']; ring

theorem shortcut_tree {n : ℕ} (hn : 1 ≤ n) (reg : Fin n → N) (hreg : Function.Injective reg)
    (ρ : N → N → ℝ) (hρ0 : ∀ x y, 0 ≤ ρ x y) (hρs : ∀ x y, ρ x y = ρ y x)
    (hρt : ∀ x y z, (∀ i, y ≠ reg i) → ρ x z ≤ ρ x y + ρ y z)
    (E : Finset (N × N))
    (hconn : ∀ i i', Relation.ReflTransGen (fun x y => (x, y) ∈ E ∨ (y, x) ∈ E) (reg i) (reg i')) :
    ∃ T0 : SimpleGraph (Fin n), T0.IsTree ∧
      ∑ a, ∑ b, (if a < b ∧ T0.Adj a b then ρ (reg a) (reg b) else 0) ≤ 2 * ∑ e ∈ E, ρ e.1 e.2 := by
  set H := edgeG E with hH
  set r := reg ⟨0, hn⟩ with hr
  set A := univ.filter (fun x => H.Reachable r x) with hA
  have hRA : ∀ i, reg i ∈ A := by
    intro i
    simp only [hA, mem_filter, mem_univ, true_and]
    rw [SimpleGraph.reachable_iff_reflTransGen]
    have key : ∀ y, Relation.ReflTransGen (fun x y => (x, y) ∈ E ∨ (y, x) ∈ E) r y →
        Relation.ReflTransGen H.Adj r y := by
      intro y hy
      induction hy with
      | refl => exact Relation.ReflTransGen.refl
      | @tail b c _ hbc ih =>
        by_cases hb : b = c
        · rw [← hb]; exact ih
        · exact ih.tail ⟨hb, hbc⟩
    exact key (reg i) (hconn ⟨0, hn⟩ i)

  let HA : SimpleGraph N :=
    { Adj := fun x y => H.Adj x y ∧ x ∈ A ∧ y ∈ A
      symm := ⟨fun x y h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
      loopless := ⟨fun x h => h.1.1 rfl⟩ }
  have hHA : ∀ x ∈ A, HA.Reachable r x := by
    intro x hx
    simp only [hA, mem_filter, mem_univ, true_and] at hx
    rw [SimpleGraph.reachable_iff_reflTransGen] at hx ⊢
    induction hx with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b c hb hbc ih =>
      have hbA : b ∈ A := by
        simp only [hA, mem_filter, mem_univ, true_and]
        exact (SimpleGraph.reachable_iff_reflTransGen _ _).2 hb
      have hcA : c ∈ A := by
        simp only [hA, mem_filter, mem_univ, true_and]
        exact (SimpleGraph.reachable_iff_reflTransGen _ _).2 (hb.tail hbc)
      exact ih.tail ⟨hbc, hbA, hcA⟩
  obtain ⟨F, hFle, hFac, hFreach⟩ := HA.exists_isAcyclic_reachable_eq_le
  have hFT : IsTreeOn A F := by
    refine ⟨fun u v h => ⟨(hFle h).2.1, (hFle h).2.2⟩, fun u hu v hv => ?_, hFac⟩
    rw [hFreach]
    exact (hHA u hu).symm.trans (hHA v hv)
  set isReg : N → Prop := fun x => ∃ i, x = reg i with hisReg
  have hR : (A.filter isReg).Nonempty := ⟨r, mem_filter.2 ⟨hRA _, ⟨⟨0, hn⟩, rfl⟩⟩⟩
  have hρt' : ∀ x y z, ¬ isReg y → ρ x z ≤ ρ x y + ρ y z := by
    intro x y z hy
    apply hρt
    intro i h
    exact hy ⟨i, h⟩
  obtain ⟨Γ, hΓ1, hΓ2, hΓ3⟩ := RecB.GenPK124.TS.tree_shortcut isReg ρ hρ0 hρs hρt' hFT hR

  set Γ' := Γ.comap reg with hΓ'
  have hΓreg : ∀ x y, Γ.Adj x y → (∃ i, x = reg i) ∧ (∃ i, y = reg i) := fun x y h =>
    ⟨(mem_filter.1 (hΓ1 x y h).1).2, (mem_filter.1 (hΓ1 x y h).2).2⟩
  have hconn' : Γ'.Connected := by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    refine SimpleGraph.Connected.mk (fun a b => ?_)
    have h := hΓ2 (reg a) (mem_filter.2 ⟨hRA a, ⟨a, rfl⟩⟩) (reg b) (mem_filter.2 ⟨hRA b, ⟨b, rfl⟩⟩)
    rw [SimpleGraph.reachable_iff_reflTransGen] at h
    have key : ∀ y, Relation.ReflTransGen Γ.Adj (reg a) y → ∀ c, y = reg c → Γ'.Reachable a c := by
      intro y hy
      induction hy with
      | refl =>
        intro c hc
        rw [hreg hc]
      | @tail y1 y2 _ h12 ih =>
        intro c hc
        obtain ⟨⟨c1, hc1⟩, -⟩ := hΓreg y1 y2 h12
        have h1 := ih c1 hc1
        have hadj : Γ'.Adj c1 c := by
          show Γ.Adj (reg c1) (reg c)
          rw [← hc1, ← hc]; exact h12
        exact h1.trans hadj.reachable
    exact key (reg b) h b rfl
  obtain ⟨T0, hT0le, hT0⟩ := hconn'.exists_isTree_le
  refine ⟨T0, hT0, ?_⟩

  set g : Fin n → Fin n → ℝ := fun a b => if T0.Adj a b then ρ (reg a) (reg b) else 0 with hg
  have hgs : ∀ a b, g a b = g b a := by
    intro a b; simp only [hg]
    by_cases h : T0.Adj a b
    · rw [if_pos h, if_pos h.symm, hρs]
    · rw [if_neg h, if_neg (fun h' => h h'.symm)]
  have hg0 : ∀ a, g a a = 0 := fun a => by simp only [hg]; rw [if_neg (SimpleGraph.irrefl _)]
  have hlt : ∑ a, ∑ b, (if a < b ∧ T0.Adj a b then ρ (reg a) (reg b) else 0) =
      ∑ a, ∑ b, (if a < b then g a b else 0) := by
    apply sum_congr rfl; intro a _
    apply sum_congr rfl; intro b _
    simp only [hg]
    by_cases h1 : a < b
    · by_cases h2 : T0.Adj a b
      · rw [if_pos ⟨h1, h2⟩, if_pos h1, if_pos h2]
      · rw [if_neg (fun h => h2 h.2), if_pos h1, if_neg h2]
    · rw [if_neg (fun h => h1 h.1), if_neg h1]
  have hfull := two_mul_sum_lt g hgs hg0

  have hgΓ : ∑ a, ∑ b, g a b ≤ ∑ x ∈ A, ∑ y ∈ A, (if Γ.Adj x y then ρ x y else 0) := by
    have hle : ∀ a b, g a b ≤ (if Γ.Adj (reg a) (reg b) then ρ (reg a) (reg b) else 0) := by
      intro a b; simp only [hg]
      by_cases h : T0.Adj a b
      · rw [if_pos h, if_pos (show Γ.Adj (reg a) (reg b) from hT0le h)]
      · rw [if_neg h]; split_ifs
        · exact hρ0 _ _
        · exact le_refl 0
    have hnn : ∀ x y, 0 ≤ (if Γ.Adj x y then ρ x y else 0) := fun x y => by
      split_ifs
      · exact hρ0 x y
      · exact le_refl 0
    calc ∑ a, ∑ b, g a b ≤ ∑ a, ∑ b, (if Γ.Adj (reg a) (reg b) then ρ (reg a) (reg b) else 0) :=
          sum_le_sum fun a _ => sum_le_sum fun b _ => hle a b
      _ = ∑ x ∈ univ.map ⟨reg, hreg⟩, ∑ y ∈ univ.map ⟨reg, hreg⟩, (if Γ.Adj x y then ρ x y else 0) := by
          rw [sum_map]
          apply sum_congr rfl; intro a _
          rw [sum_map]
          rfl
      _ ≤ ∑ x ∈ A, ∑ y ∈ A, (if Γ.Adj x y then ρ x y else 0) := by
          have hsub : univ.map ⟨reg, hreg⟩ ⊆ A := by
            intro x hx
            obtain ⟨i, -, rfl⟩ := mem_map.1 hx
            exact hRA i
          refine le_trans (sum_le_sum fun x _ => sum_le_sum_of_subset_of_nonneg hsub
            (fun y _ _ => hnn x y)) ?_
          exact sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => sum_nonneg fun y _ => hnn x y)

  have hFH : ∑ x ∈ A, ∑ y ∈ A, (if F.Adj x y then ρ x y else 0) ≤
      ∑ x, ∑ y, (if H.Adj x y then ρ x y else 0) := by
    have hnn : ∀ x y, 0 ≤ (if H.Adj x y then ρ x y else 0) := fun x y => by
      split_ifs
      · exact hρ0 x y
      · exact le_refl 0
    have hle : ∀ x y, (if F.Adj x y then ρ x y else 0) ≤ (if H.Adj x y then ρ x y else 0) := by
      intro x y
      by_cases h : F.Adj x y
      · rw [if_pos h, if_pos (hFle h).1]
      · rw [if_neg h]; exact hnn x y
    calc ∑ x ∈ A, ∑ y ∈ A, (if F.Adj x y then ρ x y else 0)
        ≤ ∑ x ∈ A, ∑ y ∈ A, (if H.Adj x y then ρ x y else 0) :=
          sum_le_sum fun x _ => sum_le_sum fun y _ => hle x y
      _ ≤ ∑ x, ∑ y, (if H.Adj x y then ρ x y else 0) := by
          refine le_trans (sum_le_sum fun x _ => sum_le_sum_of_subset_of_nonneg (subset_univ A)
            (fun y _ _ => hnn x y)) ?_
          exact sum_le_sum_of_subset_of_nonneg (subset_univ A) (fun x _ _ => sum_nonneg fun y _ => hnn x y)
  have hHE := edgeG_sum_le E ρ hρ0 hρs
  rw [hlt]
  linarith

end Shortcut

section Model

open RecB.GenPK80.GTiIface RecB.GenPK124.G4D RecB.GenPK124.G4C

variable {V : Type} [Fintype V] [DecidableEq V] {n : ℕ} (Fr : GasFrame V n)

def nS : Fin n ⊕ V → Finset V
  | Sum.inl i => Fr.Vr i
  | Sum.inr x => {x}

def nρ (p q : Fin n ⊕ V) : ℝ := (setDist Fr.d (nS Fr p) (nS Fr q) : ℝ)

theorem setDist_le_of_mem {A B : Finset V} {u w : V} (hu : u ∈ A) (hw : w ∈ B) :
    setDist Fr.d A B ≤ Fr.d u w := by
  have hp : (u, w) ∈ A ×ˢ B := mem_product.2 ⟨hu, hw⟩
  have hne : (A ×ˢ B).Nonempty := ⟨_, hp⟩
  unfold setDist
  rw [dif_pos hne]
  exact Finset.inf'_le (fun p : V × V => Fr.d p.1 p.2) hp

theorem nρ_nonneg (p q : Fin n ⊕ V) : 0 ≤ nρ Fr p q := Nat.cast_nonneg _

end Model

section SumUtil

theorem sum_union_le' {α : Type*} [DecidableEq α] (s t : Finset α) (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) :
    ∑ a ∈ s ∪ t, f a ≤ ∑ a ∈ s, f a + ∑ a ∈ t, f a := by
  rw [← sum_union_inter]
  have := sum_nonneg (fun a (_ : a ∈ s ∩ t) => hf a)
  linarith

theorem sum_biUnion_le' {ι α : Type*} [DecidableEq α] (s : Finset ι) (t : ι → Finset α) (f : α → ℝ)
    (hf : ∀ a, 0 ≤ f a) : ∑ a ∈ s.biUnion t, f a ≤ ∑ i ∈ s, ∑ a ∈ t i, f a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [biUnion_insert, sum_insert hi]
    exact le_trans (sum_union_le' _ _ f hf) (by linarith)

theorem sum_image_le' {ι α : Type*} [DecidableEq α] (s : Finset ι) (g : ι → α) (f : α → ℝ)
    (hf : ∀ a, 0 ≤ f a) : ∑ a ∈ s.image g, f a ≤ ∑ i ∈ s, f (g i) :=
  sum_image_le_of_nonneg (fun a _ => hf a)

end SumUtil

section Final

open RecB.GenPK80.GTiIface RecB.GenPK124.G4D RecB.GenPK124.G4C

variable {V : Type} [Fintype V] [DecidableEq V] {n : ℕ} (Fr : GasFrame V n)

theorem treeTerm_exp {m : ℕ} (c : ℝ) (f : Fin m → Fin m → ℝ) (T : SimpleGraph (Fin m)) :
    treeTerm (fun a b => Real.exp (c * f a b)) T =
      Real.exp (c * ∑ a, ∑ b, if a < b ∧ T.Adj a b then f a b else 0) := by
  unfold treeTerm
  have h1 : ∀ a b : Fin m, (if a < b ∧ T.Adj a b then Real.exp (c * f a b) else 1) =
      Real.exp (if a < b ∧ T.Adj a b then c * f a b else 0) := by
    intro a b
    split_ifs <;> simp
  simp_rw [h1, ← Real.exp_sum]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs <;> simp

end Final

end RecB.GenPK124.G4F

end
