import ShipBase.B3
import NewLean.Lib.PolymerGasBasic
import NewLean.Lib.PolymerGasGraph

open Finset SimpleGraph

namespace PolymerGas

namespace PolymerSystem

open scoped Classical

set_option linter.unusedSectionVars false

set_option linter.style.longLine false

noncomputable section

variable {P : Type*} [Fintype P] (S : PolymerSystem P)

def incGraph {ι : Type*} (X : ι → P) : SimpleGraph ι where
  Adj i j := i ≠ j ∧ S.inc (X i) (X j)
  symm := ⟨fun _ _ h => ⟨h.1.symm, S.inc_symm _ _ h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def ursell {n : ℕ} (X : Fin n → P) : ℝ :=
  (connSum (S.incGraph X) : ℝ) / (n.factorial : ℝ)

def clusterTerm (z : P → ℂ) (n : ℕ) : ℂ :=
  ∑ X : Fin n → P, (S.ursell X : ℂ) * ∏ i, z (X i)

def clusterSum (z : P → ℂ) : ℂ := ∑' n, S.clusterTerm z n

def Zpoly (z : P → ℂ) : Polynomial ℂ :=
  ∑ A ∈ univ.filter S.Compatible, Polynomial.C (∏ X ∈ A, z X) * Polynomial.X ^ A.card

def Ksum (z : P → ℂ) (ι : Type) [Fintype ι] [DecidableEq ι] : ℂ :=
  ∑ U : ι → P, (connSum (S.incGraph U) : ℂ) * ∏ i, z (U i)

def Wsum (z : P → ℂ) (ι : Type) [Fintype ι] [DecidableEq ι] : ℂ :=
  ∑ U : ι → P, ((∑ G ∈ univ.filter (· ≤ S.incGraph U), (-1 : ℤ) ^ ecard G : ℤ) : ℂ) *
    ∏ i, z (U i)

variable {S}

lemma incGraph_adj {ι : Type*} (X : ι → P) (i j : ι) :
    (S.incGraph X).Adj i j ↔ i ≠ j ∧ S.inc (X i) (X j) := Iff.rfl

lemma induce_incGraph {ι : Type*} (X : ι → P) (s : Set ι) :
    (S.incGraph X).induce s = S.incGraph (fun i : s => X i) := by
  ext a b
  simp only [comap_adj, Function.Embedding.subtype_apply, incGraph_adj, ne_eq, Subtype.ext_iff]

def incGraphIso {ι κ : Type*} (X : ι → P) (e : κ ≃ ι) : S.incGraph (X ∘ e) ≃g S.incGraph X where
  toEquiv := e
  map_rel_iff' := by
    intro a b
    simp only [incGraph_adj, Function.comp_apply, ne_eq, Equiv.coe_toEmbedding, e.injective.eq_iff]

lemma sum_le_neg_one_pow_iso {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {H : SimpleGraph V}
    {H' : SimpleGraph W} (φ : H ≃g H') :
    ∑ G ∈ univ.filter (· ≤ H), (-1 : ℤ) ^ ecard G =
      ∑ G ∈ univ.filter (· ≤ H'), (-1 : ℤ) ^ ecard G := by
  rw [sum_neg_one_pow_ecard, sum_neg_one_pow_ecard]
  have : H = ⊥ ↔ H' = ⊥ := by
    constructor
    · rintro rfl
      ext a b
      simp only [bot_adj, iff_false]
      intro h
      have := φ.symm.map_adj_iff.mpr h
      simpa using this
    · rintro rfl
      ext a b
      simp only [bot_adj, iff_false]
      intro h
      have := φ.map_adj_iff.mpr h
      simpa using this
  by_cases h : H = ⊥
  · rw [if_pos h, if_pos (this.1 h)]
  · rw [if_neg h, if_neg (fun h' => h (this.2 h'))]

lemma Ksum_equiv (z : P → ℂ) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (e : κ ≃ ι) :
    S.Ksum z ι = S.Ksum z κ := by
  unfold Ksum
  symm
  apply Fintype.sum_equiv (e.arrowCongr (Equiv.refl P))
  intro U
  have hU : (e.arrowCongr (Equiv.refl P)) U = U ∘ e.symm := rfl
  rw [hU, connSum_iso (incGraphIso U e.symm)]
  congr 1
  exact (Equiv.prod_comp e.symm (fun k => z (U k))).symm

lemma Wsum_equiv (z : P → ℂ) {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (e : κ ≃ ι) :
    S.Wsum z ι = S.Wsum z κ := by
  unfold Wsum
  symm
  apply Fintype.sum_equiv (e.arrowCongr (Equiv.refl P))
  intro U
  have hU : (e.arrowCongr (Equiv.refl P)) U = U ∘ e.symm := rfl
  rw [hU, sum_le_neg_one_pow_iso (incGraphIso U e.symm)]
  congr 1
  exact (Equiv.prod_comp e.symm (fun k => z (U k))).symm

def piSplit {ι : Type*} (s : Set ι) : (ι → P) ≃ ((s → P) × (↥sᶜ → P)) where
  toFun U := (fun i => U i, fun i => U i)
  invFun p i := if h : i ∈ s then p.1 ⟨i, h⟩ else p.2 ⟨i, h⟩
  left_inv U := by
    funext i
    by_cases h : i ∈ s <;> simp [h]
  right_inv p := by
    refine Prod.ext ?_ ?_
    · funext i
      simp [i.2]
    · funext i
      have : (i : ι) ∉ s := i.2
      simp [this]

lemma sum_pi_split {ι : Type} [Fintype ι] [DecidableEq ι] (s : Set ι) [Fintype ↥s] [Fintype ↥sᶜ] (F : (s → P) → ℂ) (G : (↥sᶜ → P) → ℂ) :
    ∑ U : ι → P, F (fun i => U i) * G (fun i => U i) = (∑ V, F V) * (∑ W, G W) := by
  rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (piSplit s) _ _ (fun U => rfl)

lemma prod_split {ι : Type} [Fintype ι] (s : Set ι) [Fintype ↥s] [Fintype ↥sᶜ] (f : ι → ℂ) :
    ∏ i, f i = (∏ i : s, f i) * ∏ i : ↥sᶜ, f i := by
  convert (Fintype.prod_subtype_mul_prod_subtype (fun i => i ∈ s) f).symm using 2 <;>
    exact Finset.prod_congr (by ext; simp) (fun _ _ => rfl)

theorem Wsum_decomp (z : P → ℂ) {ι : Type} [Fintype ι] [DecidableEq ι] (i0 : ι) :
    S.Wsum z ι = ∑ B ∈ univ.filter (fun B : Finset ι => i0 ∈ B),
      S.Ksum z ↥(B : Set ι) * S.Wsum z ↥((B : Set ι)ᶜ) := by
  have key : ∀ U : ι → P,
      ((∑ G ∈ univ.filter (· ≤ S.incGraph U), (-1 : ℤ) ^ ecard G : ℤ) : ℂ) * ∏ i, z (U i) =
      ∑ B ∈ univ.filter (fun B : Finset ι => i0 ∈ B),
        ((connSum (S.incGraph (fun i : (B : Set ι) => U i)) : ℂ) * ∏ i : (B : Set ι), z (U i)) *
        (((∑ G ∈ univ.filter (· ≤ S.incGraph (fun i : ↥((B : Set ι)ᶜ) => U i)),
            (-1 : ℤ) ^ ecard G : ℤ) : ℂ) * ∏ i : ↥((B : Set ι)ᶜ), z (U i)) := by
    intro U
    rw [sum_le_decomp _ i0, Int.cast_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro B _
    rw [prod_split (B : Set ι), induce_incGraph, induce_incGraph, Int.cast_mul]
    ring
  unfold Wsum
  rw [Finset.sum_congr rfl (fun U _ => key U), Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro B _
  unfold Ksum
  convert (sum_pi_split (B : Set ι) (fun V => (connSum (S.incGraph V) : ℂ) * ∏ i, z (V i))
    (fun W => ((∑ G ∈ univ.filter (· ≤ S.incGraph W), (-1 : ℤ) ^ ecard G : ℤ) : ℂ) *
      ∏ i, z (W i)))

lemma incGraph_eq_bot_iff {ι : Type*} (Y : ι → P) :
    S.incGraph Y = ⊥ ↔ ∀ i j, i ≠ j → ¬ S.inc (Y i) (Y j) := by
  constructor
  · intro h i j hij hinc
    have : (S.incGraph Y).Adj i j := ⟨hij, hinc⟩
    rw [h] at this
    exact this
  · intro h
    ext i j
    simp only [bot_adj, iff_false]
    exact fun hadj => h i j hadj.1 hadj.2

lemma injective_of_incGraph_eq_bot {ι : Type*} {Y : ι → P} (h : S.incGraph Y = ⊥) :
    Function.Injective Y := by
  intro a b hab
  by_contra hne
  exact (S.incGraph_eq_bot_iff Y).1 h a b hne (hab ▸ S.inc_refl _)

lemma injective_of_image_eq {M : ℕ} {Y : Fin M → P} {A : Finset P} (hY : univ.image Y = A)
    (hA : A.card = M) : Function.Injective Y := by
  have h1 : (univ.image Y).card = (univ : Finset (Fin M)).card := by
    rw [hY, hA, card_univ, Fintype.card_fin]
  have := Finset.card_image_iff.1 h1
  intro a b hab
  exact this (mem_coe.2 (mem_univ a)) (mem_coe.2 (mem_univ b)) hab

lemma card_fiber_image (M : ℕ) (A : Finset P) (hA : A.card = M) :
    (univ.filter (fun Y : Fin M → P => univ.image Y = A)).card = M.factorial := by
  have hcardA : Fintype.card A = M := by simp [hA]
  have e : Fin M ≃ A := (Fintype.equivFinOfCardEq hcardA).symm
  rw [show M.factorial = Fintype.card (Fin M ≃ A) by rw [Fintype.card_equiv e, Fintype.card_fin],
    ← Finset.card_univ]
  symm
  apply Finset.card_bij (fun σ _ => fun k => (σ k : P))
  · intro σ _
    simp only [mem_filter, mem_univ, true_and]
    ext X
    simp only [mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨k, rfl⟩
      exact (σ k).2
    · intro hX
      exact ⟨σ.symm ⟨X, hX⟩, by simp⟩
  · intro σ₁ _ σ₂ _ h
    ext k
    exact congrFun h k
  · intro Y hY
    simp only [mem_filter, mem_univ, true_and] at hY
    have hmem : ∀ k, Y k ∈ A := fun k => hY ▸ mem_image_of_mem Y (mem_univ k)
    have hinj := injective_of_image_eq hY hA
    let f : Fin M → A := fun k => ⟨Y k, hmem k⟩
    have hf : Function.Bijective f := by
      rw [Fintype.bijective_iff_injective_and_card]
      exact ⟨fun a b hab => hinj (congrArg Subtype.val hab), by simp [hA]⟩
    exact ⟨Equiv.ofBijective f hf, mem_univ _, rfl⟩

lemma coeff_Zpoly (z : P → ℂ) (M : ℕ) :
    (S.Zpoly z).coeff M =
      ∑ A ∈ univ.filter (fun A => S.Compatible A ∧ A.card = M), ∏ X ∈ A, z X := by
  unfold Zpoly
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [← Finset.sum_filter, Finset.filter_filter]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext A
  simp [eq_comm]

lemma Wsum_fin (z : P → ℂ) (M : ℕ) :
    S.Wsum z (Fin M) = (M.factorial : ℂ) * (S.Zpoly z).coeff M := by
  rw [coeff_Zpoly, Finset.mul_sum]
  have h0 : S.Wsum z (Fin M) =
      ∑ Y ∈ univ.filter (fun Y : Fin M → P => S.incGraph Y = ⊥), ∏ i, z (Y i) := by
    unfold Wsum
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro Y _
    rw [sum_neg_one_pow_ecard]
    split_ifs <;> simp_all
  rw [h0, ← Finset.sum_fiberwise_of_maps_to (g := fun Y : Fin M → P => univ.image Y)
      (t := univ.filter (fun A => S.Compatible A ∧ A.card = M))]
  · apply Finset.sum_congr rfl
    intro A hA
    simp only [mem_filter, mem_univ, true_and] at hA
    have hfib : (univ.filter (fun Y : Fin M → P => S.incGraph Y = ⊥)).filter
        (fun Y => univ.image Y = A) = univ.filter (fun Y : Fin M → P => univ.image Y = A) := by
      ext Y
      simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
      intro hY
      have hinj := injective_of_image_eq hY hA.2
      rw [incGraph_eq_bot_iff]
      intro i j hij
      apply hA.1 (Y i) (hY ▸ mem_image_of_mem Y (mem_univ i)) (Y j)
        (hY ▸ mem_image_of_mem Y (mem_univ j))
      exact fun h => hij (hinj h)
    rw [hfib, Finset.sum_congr rfl (g := fun _ => ∏ X ∈ A, z X)]
    · rw [sum_const, card_fiber_image M A hA.2, nsmul_eq_mul]
    · intro Y hY
      simp only [mem_filter, mem_univ, true_and] at hY
      rw [← hY, prod_image]
      intro a _ b _ hab
      exact injective_of_image_eq hY hA.2 hab
  · intro Y hY
    simp only [mem_filter, mem_univ, true_and] at hY ⊢
    have hinj := injective_of_incGraph_eq_bot hY
    refine ⟨?_, by rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]⟩
    intro X hX X' hX' hne
    simp only [mem_image, mem_univ, true_and] at hX hX'
    obtain ⟨i, rfl⟩ := hX
    obtain ⟨j, rfl⟩ := hX'
    exact (incGraph_eq_bot_iff Y).1 hY i j (fun h => hne (h ▸ rfl))

lemma connSum_of_isEmpty {V : Type*} [Fintype V] [IsEmpty V] (H : SimpleGraph V) :
    connSum H = 0 := by
  unfold connSum
  apply Finset.sum_eq_zero
  intro G hG
  simp only [mem_filter] at hG
  exact absurd hG.2.2.nonempty (not_nonempty_iff.2 inferInstance)

lemma clusterTerm_zero (z : P → ℂ) : S.clusterTerm z 0 = 0 := by
  unfold clusterTerm ursell
  simp [connSum_of_isEmpty]

lemma Ksum_fin (z : P → ℂ) (n : ℕ) :
    S.Ksum z (Fin n) = (n.factorial : ℂ) * S.clusterTerm z n := by
  unfold Ksum clusterTerm ursell
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro X _
  have : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  push_cast
  field_simp

lemma sum_filter_mem_zero {β : Type*} [AddCommMonoid β] (M : ℕ) (g : ℕ → β) :
    ∑ B ∈ univ.filter (fun B : Finset (Fin (M+1)) => (0 : Fin (M+1)) ∈ B), g B.card =
      ∑ m ∈ range (M+1), M.choose m • g (m+1) := by
  have h1 : ∑ B ∈ univ.filter (fun B : Finset (Fin (M+1)) => (0 : Fin (M+1)) ∈ B), g B.card =
      ∑ B ∈ (univ.erase (0 : Fin (M+1))).powerset, g (B.card + 1) := by
    apply Finset.sum_nbij' (fun B => B.erase 0) (fun B => insert 0 B)
    · intro B _
      simp only [mem_powerset]
      exact erase_subset_erase _ (subset_univ _)
    · intro B _
      simp
    · intro B hB
      simp only [mem_filter, mem_univ, true_and] at hB
      exact insert_erase hB
    · intro B hB
      simp only [mem_powerset] at hB
      apply erase_insert
      intro h
      exact (mem_erase.1 (hB h)).1 rfl
    · intro B hB
      simp only [mem_filter, mem_univ, true_and] at hB
      rw [card_erase_add_one hB]
  rw [h1, sum_powerset_apply_card (fun k => g (k+1))]
  simp [card_erase_of_mem]

lemma Wsum_succ (z : P → ℂ) (M : ℕ) :
    S.Wsum z (Fin (M+1)) = ∑ m ∈ range (M+1),
      (M.choose m : ℂ) * (S.Ksum z (Fin (m+1)) * S.Wsum z (Fin (M - m))) := by
  rw [Wsum_decomp z (0 : Fin (M+1))]
  have hrel : ∀ B : Finset (Fin (M+1)),
      S.Ksum z ↥(B : Set (Fin (M+1))) * S.Wsum z ↥((B : Set (Fin (M+1)))ᶜ) =
        S.Ksum z (Fin B.card) * S.Wsum z (Fin (M + 1 - B.card)) := by
    intro B
    congr 1
    · exact Ksum_equiv z (Fintype.equivFinOfCardEq (by simp)).symm
    · exact Wsum_equiv z (Fintype.equivFinOfCardEq (by rw [Fintype.card_compl_set]; simp)).symm
  rw [Finset.sum_congr rfl (fun B _ => hrel B),
    sum_filter_mem_zero M (fun k => S.Ksum z (Fin k) * S.Wsum z (Fin (M + 1 - k)))]
  apply sum_congr rfl
  intro m hm
  rw [nsmul_eq_mul, show M + 1 - (m + 1) = M - m by omega]

theorem mayer_recursion (z : P → ℂ) (N : ℕ) (hN : 1 ≤ N) :
    (N : ℂ) * (S.Zpoly z).coeff N =
      ∑ n ∈ Finset.Icc 1 N, (n : ℂ) * S.clusterTerm z n * (S.Zpoly z).coeff (N - n) := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  have hW := Wsum_succ (S := S) z M
  rw [Wsum_fin] at hW
  simp_rw [Ksum_fin, Wsum_fin] at hW
  have hreindex : ∑ n ∈ Finset.Icc 1 (M+1), (n : ℂ) * S.clusterTerm z n * (S.Zpoly z).coeff (M + 1 - n) =
      ∑ m ∈ range (M+1), ((m + 1 : ℕ) : ℂ) * S.clusterTerm z (m+1) * (S.Zpoly z).coeff (M - m) := by
    symm
    apply Finset.sum_nbij' (fun m => m + 1) (fun n => n - 1)
    · intro m hm; simp only [mem_range] at hm; simp only [mem_Icc]; omega
    · intro n hn; simp only [mem_Icc] at hn; simp only [mem_range]; omega
    · intro m _; show m + 1 - 1 = m; omega
    · intro n hn; simp only [mem_Icc] at hn; show n - 1 + 1 = n; omega
    · intro m _
      show _ = ((m + 1 : ℕ) : ℂ) * S.clusterTerm z (m + 1) * (S.Zpoly z).coeff (M + 1 - (m + 1))
      rw [show M + 1 - (m + 1) = M - m by omega]
  rw [hreindex]
  have hM : (M.factorial : ℂ) ≠ 0 := by exact_mod_cast M.factorial_ne_zero
  apply mul_left_cancel₀ hM
  rw [Finset.mul_sum]
  have hL : (M.factorial : ℂ) * (((M + 1 : ℕ) : ℂ) * (S.Zpoly z).coeff (M + 1)) =
      ((M+1).factorial : ℂ) * (S.Zpoly z).coeff (M + 1) := by
    rw [Nat.factorial_succ]; push_cast; ring
  rw [hL, hW]
  apply sum_congr rfl
  intro m hm
  simp only [mem_range] at hm
  have hc : ((M.choose m : ℕ) : ℂ) * (m.factorial : ℂ) * ((M - m).factorial : ℂ) = (M.factorial : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ M)
  rw [← hc, Nat.factorial_succ]
  push_cast
  ring

lemma coeff_Zpoly_zero (z : P → ℂ) : (S.Zpoly z).coeff 0 = 1 := by
  rw [coeff_Zpoly]
  have : univ.filter (fun A : Finset P => S.Compatible A ∧ A.card = 0) = {∅} := by
    ext A
    simp only [mem_filter, mem_univ, true_and, card_eq_zero, mem_singleton]
    constructor
    · exact fun h => h.2
    · rintro rfl; exact ⟨compatible_empty, rfl⟩
  rw [this, sum_singleton, prod_empty]

lemma eval_Zpoly (z : P → ℂ) (t : ℂ) : (S.Zpoly z).eval t = S.Z (fun X => t * z X) := by
  unfold Zpoly Z
  rw [Polynomial.eval_finset_sum]
  apply sum_congr rfl
  intro A _
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    prod_mul_distrib, prod_const, mul_comm]

end

end PolymerSystem

end PolymerGas
