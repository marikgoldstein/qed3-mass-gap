import PaperTrunc

/-!
# Proof of `TruncLinear` and `TruncBound`

* The labels of all the sets are `Lab W = Σ i, W i`; `own` is the set of a label. For numbers `t` attached to the pairs, `Mr own C t` is the covariance whose
  entries between different sets are multiplied with the number of the pair. `Dat` collects what is used of it: the row sums of the part between the sets are
  at most `κ c₁` as long as `|t e| ≤ ρ e = 3/2 + 2 R e`, `R e = κ₂ exp((ν/2) m e)`.
* `fam` is the family of functions of the pair variables: smooth (`fam_smooth`), local (`fam_reads`), factorising (`fam_fac`). `cum_le` is the forest formula of the
  library, reduced to a bound of the mixed derivatives.
* `qz` is the complex Gaussian, `qz_le` its pointwise bound by `2^|I|` times the Gaussian of covariance `(1 + η) D`, `cauchy` the estimate of the mixed derivatives.
* `gE_prod`, `mass_all`: the mass of a product is the product of the masses. `mkDat`, `choice`: the geometry and the choice of the numbers.
* `cumML`: the truncated expectation as a multilinear map of the functions.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.deprecated false

open Finset MeasureTheory Matrix
open scoped BigOperators Classical

namespace PaperLean
namespace TrP

noncomputable section

variable {L : Type} [Fintype L]

theorem setParts_unique {ι : Type} {I : Finset ι} {PP : Finset (Finset ι)} (h : PP ∈ PolymerGas.setParts I) {i : ι} (hi : i ∈ I) :
    ∃ P ∈ PP, i ∈ P ∧ ∀ Q ∈ PP, Q ≠ P → i ∉ Q := by
  have h' := PolymerGas.mem_setParts.1 h
  obtain ⟨P, hP, hiP⟩ := h'.exists_mem hi
  exact ⟨P, hP, hiP, fun Q hQ hne hiQ => Finset.disjoint_left.1 (h'.2.1 Q hQ P hP hne) hiQ hiP⟩

theorem pdens_integrable (C : Matrix L L ℝ) (hC : C.PosDef) : Integrable (PRF1P.pdens C) := by
  have h := PRF1P.pdens_integral_P1AS5 C hC
  by_contra hn
  rw [integral_undef hn] at h
  exact zero_ne_one h

theorem pdens_cont (C : Matrix L L ℝ) : Continuous (PRF1P.pdens C) := by
  unfold PRF1P.pdens
  fun_prop

/-- the bounded measurable functions -/
def BM (L : Type) [Fintype L] : Submodule ℂ ((L → ℝ) → ℂ) where
  carrier := {f | Measurable f ∧ ∃ B : ℝ, ∀ x, ‖f x‖ ≤ B}
  add_mem' := by
    rintro f g ⟨hf, Bf, hBf⟩ ⟨hg, Bg, hBg⟩
    exact ⟨hf.add hg, Bf + Bg, fun x => (norm_add_le _ _).trans (add_le_add (hBf x) (hBg x))⟩
  zero_mem' := ⟨measurable_const, 0, fun x => by simp⟩
  smul_mem' := by
    rintro c f ⟨hf, Bf, hBf⟩
    exact ⟨hf.const_smul c, ‖c‖ * Bf, fun x => by
      simp only [Pi.smul_apply, norm_smul]
      exact mul_le_mul_of_nonneg_left (hBf x) (norm_nonneg _)⟩

theorem bm_prod {n : ℕ} (φ : Fin n → (L → ℝ) → ℂ) (h : ∀ i, φ i ∈ BM L) (B : Finset (Fin n)) :
    (fun y => ∏ i ∈ B, φ i y) ∈ BM L := by
  choose hm K hK using h
  refine ⟨Finset.measurable_prod _ fun i _ => hm i, ∏ i ∈ B, K i, fun x => ?_⟩
  rw [norm_prod]
  gcongr with i _
  exact hK i x

theorem gE_integrable (C : Matrix L L ℝ) (hC : C.PosDef) (F : (L → ℝ) → ℂ) (hF : F ∈ BM L) :
    Integrable fun y : L → ℝ => (PRF1P.pdens C y : ℂ) * F y := by
  obtain ⟨hm, K, hK⟩ := hF
  exact (pdens_integrable C hC).ofReal.mul_bdd (c := K) hm.aestronglyMeasurable (Filter.Eventually.of_forall hK)

theorem gE_add (C : Matrix L L ℝ) (hC : C.PosDef) (F G : (L → ℝ) → ℂ) (hF : F ∈ BM L) (hG : G ∈ BM L) :
    gE C (fun y => F y + G y) = gE C F + gE C G := by
  unfold gE
  rw [← integral_add (gE_integrable C hC F hF) (gE_integrable C hC G hG)]
  simp only [mul_add]

theorem gE_smul (C : Matrix L L ℝ) (c : ℂ) (F : (L → ℝ) → ℂ) : gE C (fun y => c * F y) = c * gE C F := by
  unfold gE
  rw [← integral_const_mul]
  congr 1
  funext y
  ring

/-- the product over a set that contains `i`, with the function `i` replaced -/
theorem prod_upd {n : ℕ} (φ : Fin n → BM L) (i : Fin n) (a : BM L) (P : Finset (Fin n)) (hi : i ∈ P) (y : L → ℝ) :
    ∏ j ∈ P, (Function.update φ i a j).1 y = a.1 y * ∏ j ∈ P.erase i, (φ j).1 y := by
  rw [← Finset.mul_prod_erase P _ hi, Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

theorem prod_upd_not {n : ℕ} (φ : Fin n → BM L) (i : Fin n) (a : BM L) (P : Finset (Fin n)) (hi : i ∉ P) :
    (fun y : L → ℝ => ∏ j ∈ P, (Function.update φ i a j).1 y) = fun y => ∏ j ∈ P, (φ j).1 y := by
  funext y
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (fun h => hi (by rw [← h]; exact hj))]

/-- the term of one partition -/
def pt (C : Matrix L L ℝ) {n : ℕ} (PP : Finset (Finset (Fin n))) (φ : Fin n → BM L) : ℂ :=
  ∏ P ∈ PP, gE C fun y => ∏ j ∈ P, (φ j).1 y

theorem pt_upd (C : Matrix L L ℝ) {n : ℕ} (PP : Finset (Finset (Fin n))) (P : Finset (Fin n)) (i : Fin n) (hP : P ∈ PP) (hi : i ∈ P)
    (ho : ∀ Q ∈ PP, Q ≠ P → i ∉ Q) (φ : Fin n → BM L) (a : BM L) :
    pt C PP (Function.update φ i a) =
      gE C (fun y => a.1 y * ∏ j ∈ P.erase i, (φ j).1 y) * ∏ Q ∈ PP.erase P, gE C fun y => ∏ j ∈ Q, (φ j).1 y := by
  unfold pt
  rw [← Finset.mul_prod_erase PP _ hP]
  congr 1
  · congr 1
    funext y
    exact prod_upd φ i a P hi y
  · refine Finset.prod_congr rfl fun Q hQ => ?_
    rw [prod_upd_not φ i a Q (ho Q (Finset.mem_of_mem_erase hQ) (Finset.ne_of_mem_erase hQ))]

/-- the cumulant as a multilinear map -/
def cumML (C : Matrix L L ℝ) (hC : C.PosDef) (n : ℕ) : MultilinearMap ℂ (fun _ : Fin n => BM L) ℂ where
  toFun φ := PolymerGas.cumOf (fun B : Finset (Fin n) => gE C fun y => ∏ i ∈ B, (φ i).1 y) univ
  map_update_add' := by
    intro inst φ i a b
    obtain rfl : inst = instDecidableEqFin n := Subsingleton.elim _ _
    unfold PolymerGas.cumOf
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun PP hPP => ?_
    obtain ⟨P, hP, hi, ho⟩ := setParts_unique hPP (Finset.mem_univ i)
    rw [← mul_add]
    congr 1
    have h := fun c => pt_upd C PP P i hP hi ho φ c
    unfold pt at h
    rw [h (a + b), h a, h b, ← add_mul]
    congr 1
    have hr : (fun y => ∏ j ∈ P.erase i, (φ j).1 y) ∈ BM L := bm_prod _ (fun j => (φ j).2) _
    have hm : ∀ c : BM L, (fun y => c.1 y * ∏ j ∈ P.erase i, (φ j).1 y) ∈ BM L := by
      intro c
      obtain ⟨m1, B1, h1⟩ := c.2
      obtain ⟨m2, B2, h2⟩ := hr
      refine ⟨m1.mul m2, B1 * B2, fun x => ?_⟩
      rw [norm_mul]
      exact mul_le_mul (h1 x) (h2 x) (norm_nonneg _) ((norm_nonneg _).trans (h1 x))
    rw [← gE_add C hC _ _ (hm a) (hm b)]
    congr 1
    funext y
    rw [← add_mul]
    rfl
  map_update_smul' := by
    intro inst φ i c a
    obtain rfl : inst = instDecidableEqFin n := Subsingleton.elim _ _
    unfold PolymerGas.cumOf
    rw [smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun PP hPP => ?_
    obtain ⟨P, hP, hi, ho⟩ := setParts_unique hPP (Finset.mem_univ i)
    have h := fun c => pt_upd C PP P i hP hi ho φ c
    unfold pt at h
    rw [h (c • a), h a]
    have h1 : gE C (fun y => (c • a).1 y * ∏ j ∈ P.erase i, (φ j).1 y) = c * gE C (fun y => a.1 y * ∏ j ∈ P.erase i, (φ j).1 y) := by
      rw [← gE_smul]
      congr 1
      funext y
      show c * a.1 y * _ = _
      ring
    rw [h1]
    ring

end

end TrP

theorem truncLinear : TruncLinear := by
  intro L _ C hC n _ S _ φ hφ
  have h := (TrP.cumML C hC n).map_sum (fun i s => (⟨φ i s, hφ i s⟩ : TrP.BM L))
  have h1 : ∀ i, (∑ s, (⟨φ i s, hφ i s⟩ : TrP.BM L)).1 = fun y => ∑ s, φ i s y := by
    intro i
    rw [Submodule.coe_sum]
    funext y
    rw [Finset.sum_apply]
  have h2 : (TrP.cumML C hC n) (fun i => ∑ s, (⟨φ i s, hφ i s⟩ : TrP.BM L)) =
      PolymerGas.cumOf (fun B : Finset (Fin n) => gE C fun y => ∏ i ∈ B, ∑ s, φ i s y) univ := by
    show PolymerGas.cumOf (fun B : Finset (Fin n) => gE C fun y => ∏ i ∈ B, (∑ s, (⟨φ i s, hφ i s⟩ : TrP.BM L)).1 y) univ = _
    simp only [h1]
  rw [← h2, h]
  rfl

end PaperLean

namespace PaperLean
namespace TrP

noncomputable section

open PRF1P.BKAR (Pair)

/-- the unordered pair `{i, j}` -/
def pr {n : ℕ} (i j : Fin n) (h : i ≠ j) : Pair n := ⟨{i, j}, Finset.card_pair h⟩

theorem pr_symm {n : ℕ} (i j : Fin n) (h : i ≠ j) : pr i j h = pr j i h.symm := Subtype.ext (Finset.pair_comm i j)

theorem pair_lt {n : ℕ} (e : Pair n) : ∃ a b : Fin n, ∃ h : a < b, e = pr a b h.ne := by
  obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.1 e.2
  rcases lt_or_gt_of_ne hab with h | h
  · exact ⟨a, b, h, Subtype.ext he⟩
  · exact ⟨b, a, h, Subtype.ext (by rw [he]; exact Finset.pair_comm a b)⟩

theorem pr_inj {n : ℕ} {a b c d : Fin n} (h : a < b) (h' : c < d) (e : pr a b h.ne = pr c d h'.ne) : a = c ∧ b = d := by
  have e' : ({a, b} : Finset (Fin n)) = {c, d} := congrArg Subtype.val e
  have h1 : a ∈ ({c, d} : Finset (Fin n)) := by rw [← e']; simp
  have h2 : b ∈ ({c, d} : Finset (Fin n)) := by rw [← e']; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
  · exact absurd h (lt_irrefl _)
  · exact ⟨rfl, rfl⟩
  · exact absurd (h.trans h') (lt_irrefl _)
  · exact absurd h (lt_irrefl _)

/-- the graph of a set of pairs -/
def gr {n : ℕ} (F : Finset (Pair n)) : SimpleGraph (Fin n) where
  Adj a b := ∃ h : a ≠ b, pr a b h ∈ F
  symm := ⟨by
    rintro a b ⟨h, he⟩
    exact ⟨h.symm, by rw [← pr_symm]; exact he⟩⟩
  loopless := ⟨by
    rintro a ⟨h, _⟩
    exact h rfl⟩

theorem gr_tree {n : ℕ} (hn : 1 ≤ n) (F : Finset (Pair n)) (hF : F ∈ PRF1P.BKAR.treInP1AS3 n univ) : (gr F).IsTree := by
  have h := Finset.mem_filter.mp hF
  have hFor : PRF1P.BKAR.IsForest F := (Finset.mem_filter.mp h.1).2
  have hjoin : ∀ x y : Fin n, PRF1P.BKAR.conn F x y := fun x y => h.2.2 x (Finset.mem_univ _) y (Finset.mem_univ _)
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hcon : (gr F).Connected := by
    refine SimpleGraph.Connected.mk fun x y => ?_
    have hxy := hjoin x y
    induction hxy with
    | refl => exact SimpleGraph.Reachable.refl _
    | @tail b c _ hst ih =>
      obtain ⟨e, he, hbc⟩ := hst
      by_cases hne : b = c
      · rw [← hne]; exact ih
      · refine ih.trans (SimpleGraph.Adj.reachable ⟨hne, ?_⟩)
        have : e = pr b c hne := Subtype.ext hbc
        rw [← this]; exact he
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨hcon, le_antisymm ?_ hcon.card_vert_le_card_edgeSet_add_one⟩
  have hup : F.card + 1 ≤ n := by
    rcases F.eq_empty_or_nonempty with hFe | hFne
    · rw [hFe]; simpa using hn
    · have h1 := hFor F (Finset.Subset.refl F) hFne
      have h2 : (F.biUnion (fun e => e.1)).card ≤ n := (Finset.card_le_univ _).trans (by simp)
      omega
  have hle : Nat.card (gr F).edgeSet ≤ F.card := by
    choose a b hab he using fun e : Pair n => pair_lt e
    have hsub : (gr F).edgeSet ⊆ ((F.image fun e => s(a e, b e) : Finset (Sym2 (Fin n))) : Set (Sym2 (Fin n))) := by
      intro q
      induction q using Sym2.ind with
      | _ x y =>
        rintro ⟨hxy, hm⟩
        rw [Finset.mem_coe, Finset.mem_image]
        refine ⟨_, hm, ?_⟩
        have h3 : ({x, y} : Finset (Fin n)) = {a (pr x y hxy), b (pr x y hxy)} := congrArg Subtype.val (he (pr x y hxy))
        have hx : a (pr x y hxy) ∈ ({x, y} : Finset (Fin n)) := by rw [h3]; simp
        have hy : b (pr x y hxy) ∈ ({x, y} : Finset (Fin n)) := by rw [h3]; simp
        have hne := (hab (pr x y hxy)).ne
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rw [Sym2.eq_iff]
        rcases hx with hx | hx <;> rcases hy with hy | hy
        · exact absurd (hx.trans hy.symm) hne
        · exact Or.inl ⟨hx, hy⟩
        · exact Or.inr ⟨hx, hy⟩
        · exact absurd (hx.trans hy.symm) hne
    calc Nat.card (gr F).edgeSet ≤ Nat.card ((F.image fun e => s(a e, b e) : Finset (Sym2 (Fin n))) : Set (Sym2 (Fin n))) :=
          Nat.card_mono (Finset.finite_toSet _) hsub
      _ = (F.image fun e => s(a e, b e)).card := by simp
      _ ≤ F.card := Finset.card_image_le
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at hle ⊢
  omega

theorem gr_inj {n : ℕ} : Function.Injective (gr (n := n)) := by
  have key : ∀ F F' : Finset (Pair n), gr F = gr F' → F ⊆ F' := by
    intro F F' h e he
    obtain ⟨a, b, hab, rfl⟩ := pair_lt e
    have h1 : (gr F).Adj a b := ⟨hab.ne, he⟩
    rw [h] at h1
    exact h1.2
  exact fun F F' h => Finset.Subset.antisymm (key F F' h) (key F' F h.symm)

theorem gr_prod {n : ℕ} (w : Fin n → Fin n → ℝ) (wP : Pair n → ℝ) (hwP : ∀ i j (h : i < j), wP (pr i j h.ne) = w i j) (F : Finset (Pair n)) :
    ∏ e ∈ F, wP e = ∏ a, ∏ b, if a < b ∧ (gr F).Adj a b then w a b else 1 := by
  rw [← Fintype.prod_prod_type' (f := fun a b => if a < b ∧ (gr F).Adj a b then w a b else 1), ← Finset.prod_filter]
  symm
  refine Finset.prod_bij (fun p hp => pr p.1 p.2 (Finset.mem_filter.1 hp).2.1.ne) ?_ ?_ ?_ ?_
  · intro p hp
    exact (Finset.mem_filter.1 hp).2.2.2
  · intro p hp q hq he
    obtain ⟨h1, h2⟩ := pr_inj (Finset.mem_filter.1 hp).2.1 (Finset.mem_filter.1 hq).2.1 he
    exact Prod.ext h1 h2
  · intro e he
    obtain ⟨a, b, hab, rfl⟩ := pair_lt e
    exact ⟨(a, b), Finset.mem_filter.2 ⟨Finset.mem_univ _, hab, hab.ne, he⟩, rfl⟩
  · intro p hp
    exact (hwP _ _ (Finset.mem_filter.1 hp).2.1).symm

theorem trees_le {n : ℕ} (hn : 1 ≤ n) (w : Fin n → Fin n → ℝ) (hw : ∀ i j, 0 ≤ w i j) (wP : Pair n → ℝ)
    (hwP : ∀ i j (h : i < j), wP (pr i j h.ne) = w i j) :
    ∑ F ∈ PRF1P.BKAR.treInP1AS3 n univ, ∏ e ∈ F, wP e ≤ RecB.GenP1663.BprimeT.treeSum w := by
  unfold RecB.GenP1663.BprimeT.treeSum
  calc ∑ F ∈ PRF1P.BKAR.treInP1AS3 n univ, ∏ e ∈ F, wP e
      = ∑ T ∈ (PRF1P.BKAR.treInP1AS3 n univ).image gr, ∏ a, ∏ b, (if a < b ∧ T.Adj a b then w a b else 1) := by
        rw [Finset.sum_image fun x _ y _ h => gr_inj h]
        exact Finset.sum_congr rfl fun F _ => gr_prod w wP hwP F
    _ ≤ _ := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
        · intro T hT
          obtain ⟨F, hF, rfl⟩ := Finset.mem_image.1 hT
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, gr_tree hn F hF⟩
        · intro T _ _
          refine Finset.prod_nonneg fun a _ => Finset.prod_nonneg fun b _ => ?_
          split_ifs
          · exact hw a b
          · exact zero_le_one

/-- **the forest formula, reduced to a bound of the mixed derivatives in the cube `[0,1]^pairs`** -/
theorem cum_le {n : ℕ} (hn : 1 ≤ n) (f : Finset (Fin n) → (Pair n → ℝ) → ℂ) (m : Finset (Fin n) → ℂ) (hm0 : m ∅ = 1)
    (hm : ∀ B : Finset (Fin n), B.Nonempty → m B = f B 1) (hsm : ∀ B, ContDiffOn ℝ n (f B) (PRF1P.BKAR.boxP1AS3 n))
    (hr : ∀ B, PRF1P.BKAR.readsP1AS3 B (f B))
    (hfac : ∀ B A : Finset (Fin n), A ⊆ B → A.Nonempty → (B \ A).Nonempty → ∀ y ∈ PRF1P.BKAR.boxP1AS3 n,
      (∀ e : Pair n, (e.1 ∩ A).Nonempty → (e.1 \ A).Nonempty → y e = 0) → f B y = f A y * f (B \ A) y)
    (w : Fin n → Fin n → ℝ) (hw : ∀ i j, 0 ≤ w i j) (wP : Pair n → ℝ) (hwP : ∀ i j (h : i < j), wP (pr i j h.ne) = w i j) (M : ℝ) (hM : 0 ≤ M)
    (hd : ∀ (l : List (Pair n)), l.Nodup → ∀ x : Pair n → ℝ, (∀ e, 0 ≤ x e ∧ x e ≤ 1) →
      ‖l.foldr PRF1P.DataA.pdR_P1AS2 (f univ) x‖ ≤ (l.map wP).prod * M) :
    ‖PolymerGas.cumOf m univ‖ ≤ M * RecB.GenP1663.BprimeT.treeSum w := by
  obtain ⟨hbo, hbK, hx01, hcard⟩ := PRF1P.BKAR.boxFactsP1AS3 n
  rw [PRF1P.BKAR.cumTreesP1AS3 PRF1P.bkar_input hn f m hm0 hm hsm hr hfac]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans (Finset.sum_le_sum (g := fun F => M * ∏ e ∈ F, wP e) fun F hF => ?_) ?_
  · have hFf : F ∈ PRF1P.BKAR.forests n := (Finset.mem_filter.1 hF).1
    unfold PRF1P.BKAR.forestTerm
    have hv : (volume (Set.Icc (0 : F → ℝ) 1)).toReal = 1 := by
      rw [Real.volume_Icc_pi]
      simp
    have hvt : volume (Set.Icc (0 : F → ℝ) 1) < ⊤ := by
      rw [Real.volume_Icc_pi]
      simp
    refine (norm_setIntegral_le_of_norm_le_const (C := M * ∏ e ∈ F, wP e) hvt ?_).trans (by
      rw [Measure.real, hv, mul_one])
    intro s hs
    have hx := hx01 F s fun i => ⟨hs.1 i, hs.2 i⟩
    have hxb : PRF1P.BKAR.Xint F s ∈ PRF1P.BKAR.boxP1AS3 n := by
      intro e _
      have := hx e
      constructor <;> linarith [this.1, this.2]
    rw [PRF1P.BKAR.chainIterP1AS3 (f univ) (PRF1P.BKAR.boxP1AS3 n) hbo n (hsm univ) F (hcard F hFf) F.toList (Finset.nodup_toList F)
      (Finset.toList_toFinset F) _ hxb]
    have h := hd F.toList (Finset.nodup_toList F) _ hx
    rw [Finset.prod_map_toList, mul_comm] at h
    exact h
  · rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (trees_le hn w hw wP hwP) hM

end

end TrP
end PaperLean

namespace PaperLean
namespace TrP

noncomputable section

variable {I J : Type} [Fintype I] [Fintype J]

theorem pdens_inst (i1 i2 : DecidableEq I) (S : Matrix I I ℝ) (y : I → ℝ) : @PRF1P.pdens I _ i1 S y = @PRF1P.pdens I _ i2 S y := by
  rw [Subsingleton.elim i1 i2]

theorem pdens_reindex (e : J ≃ I) (S : Matrix I I ℝ) (x : I → ℝ) :
    PRF1P.pdens (S.submatrix e e) (fun j => x (e j)) = PRF1P.pdens S x := by
  unfold PRF1P.pdens
  rw [Matrix.det_submatrix_equiv_self, Matrix.inv_submatrix_equiv, Fintype.card_congr e]
  congr 3
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← e.sum_comp]

theorem gE_reindex (e : J ≃ I) (S : Matrix I I ℝ) (g : (J → ℝ) → ℂ) :
    gE S (fun x => g fun j => x (e j)) = gE (S.submatrix e e) g := by
  unfold gE
  have hp := volume_measurePreserving_piCongrLeft (fun _ : I => ℝ) e
  rw [← hp.integral_comp']
  congr 1
  funext x
  have h : (fun j => (MeasurableEquiv.piCongrLeft (fun _ : I => ℝ) e) x (e j)) = x := by
    funext j
    exact MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : I => ℝ) e x j
  dsimp only
  rw [← pdens_reindex e, h]

theorem gE_marg_sub (V : Finset I) (S : Matrix I I ℝ) (hS : S.PosDef) (g : (V → ℝ) → ℂ) (hg : g ∈ BM V) :
    gE S (fun x => g fun v : V => x v) = gE (S.submatrix (Subtype.val : V → I) (Subtype.val : V → I)) g := by
  let R : Finset I := univ \ V
  let e0 : V ⊕ R → I := Sum.elim Subtype.val Subtype.val
  have he0 : Function.Bijective e0 := by
    constructor
    · rintro (a | a) (b | b) h
      · exact congrArg Sum.inl (Subtype.ext h)
      · exact absurd (by have : a.1 = b.1 := h; rw [← this]; exact a.2) (Finset.mem_sdiff.1 b.2).2
      · exact absurd (by have : a.1 = b.1 := h; rw [this]; exact b.2) (Finset.mem_sdiff.1 a.2).2
      · exact congrArg Sum.inr (Subtype.ext h)
    · intro u
      by_cases h : u ∈ V
      · exact ⟨Sum.inl ⟨u, h⟩, rfl⟩
      · exact ⟨Sum.inr ⟨u, Finset.mem_sdiff.2 ⟨Finset.mem_univ u, h⟩⟩, rfl⟩
  let e : V ⊕ R ≃ I := Equiv.ofBijective e0 he0
  have hp := (volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : V ⊕ R => ℝ)).trans (volume_measurePreserving_piCongrLeft (fun _ : I => ℝ) e)
  set E := (MeasurableEquiv.sumPiEquivProdPi (fun _ : V ⊕ R => ℝ)).symm.trans (MeasurableEquiv.piCongrLeft (fun _ : I => ℝ) e) with hE
  have hl : ∀ (p : (V → ℝ) × (R → ℝ)) (v : V), E p v.1 = p.1 v := by
    intro p v
    exact MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : I => ℝ) e _ (Sum.inl v)
  have hr : ∀ (p : (V → ℝ) × (R → ℝ)) (v : R), E p v.1 = p.2 v := by
    intro p v
    exact MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : I => ℝ) e _ (Sum.inr v)
  have hj : ∀ p : (V → ℝ) × (R → ℝ), E p = fun u => if h : u ∈ V then p.1 ⟨u, h⟩ else p.2 ⟨u, Finset.mem_sdiff.2 ⟨Finset.mem_univ u, h⟩⟩ := by
    intro p
    funext u
    split_ifs with h
    · exact hl p ⟨u, h⟩
    · exact hr p ⟨u, Finset.mem_sdiff.2 ⟨Finset.mem_univ u, h⟩⟩
  have hF : (fun x : I → ℝ => g fun v : V => x v) ∈ BM I := by
    obtain ⟨hm, K, hK⟩ := hg
    refine ⟨hm.comp (by fun_prop), K, fun x => hK _⟩
  unfold gE
  rw [← hp.integral_comp']
  have hint := (hp.integrable_comp_emb E.measurableEmbedding).2 (gE_integrable S hS _ hF)
  rw [Measure.volume_eq_prod] at hint ⊢
  refine (integral_prod _ hint).trans ?_
  congr 1
  funext y
  show ∫ z : R → ℝ, (PRF1P.pdens S (E (y, z)) : ℂ) * g (fun v : V => E (y, z) v) = _
  have h1 : ∀ z : R → ℝ, (fun v : V => E (y, z) v) = y := fun z => funext fun v => hl (y, z) v
  simp only [h1]
  rw [integral_mul_const, integral_complex_ofReal]
  congr 2
  refine Eq.trans ?_ ((PRF1P.pdens_marg_P1AS5 S hS V y).trans (pdens_inst _ _ _ _))
  congr 1
  funext z
  rw [hj (y, z)]

theorem gE_marg (ψ : J → I) (hψ : Function.Injective ψ) (S : Matrix I I ℝ) (hS : S.PosDef) (g : (J → ℝ) → ℂ) (hg : g ∈ BM J) :
    gE S (fun x => g fun j => x (ψ j)) = gE (S.submatrix ψ ψ) g := by
  let V : Finset I := univ.image ψ
  let e : J ≃ V := Equiv.ofBijective (fun j => ⟨ψ j, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩) (by
    constructor
    · intro a b h
      exact hψ (congrArg Subtype.val h)
    · rintro ⟨v, hv⟩
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hv
      exact ⟨j, rfl⟩)
  have h := gE_marg_sub V S hS (fun w => g fun j => w (e j)) (by
    obtain ⟨hm, K, hK⟩ := hg
    exact ⟨hm.comp (by fun_prop), K, fun x => hK _⟩)
  have h2 := gE_reindex e (S.submatrix (Subtype.val : V → I) (Subtype.val : V → I)) g
  exact h.trans h2

/-- the expectation depends only on the covariance of the labels that the function reads -/
theorem gE_congr (ψ : J → I) (hψ : Function.Injective ψ) (S S' : Matrix I I ℝ) (hS : S.PosDef) (hS' : S'.PosDef) (g : (J → ℝ) → ℂ) (hg : g ∈ BM J)
    (h : ∀ a b, S (ψ a) (ψ b) = S' (ψ a) (ψ b)) : gE S (fun x => g fun j => x (ψ j)) = gE S' (fun x => g fun j => x (ψ j)) := by
  rw [gE_marg ψ hψ S hS g hg, gE_marg ψ hψ S' hS' g hg]
  congr 1
  ext a b
  exact h a b

/-- independence of two blocks -/
theorem gE_indep (p : I → Prop) (S : Matrix I I ℝ) (hS : S.PosDef) (h1 : ∀ u v, p u → ¬ p v → S u v = 0) (h2 : ∀ u v, ¬ p u → p v → S u v = 0)
    (g : ({u // p u} → ℝ) → ℂ) (hg : g ∈ BM {u // p u}) (h : ({u // ¬ p u} → ℝ) → ℂ) (hh : h ∈ BM {u // ¬ p u}) :
    gE S (fun x => (g fun u => x u) * h fun u => x u) = gE S (fun x => g fun u => x u) * gE S (fun x => h fun u => x u) := by
  rw [gE_marg (Subtype.val : {u // p u} → I) Subtype.val_injective S hS g hg, gE_marg (Subtype.val : {u // ¬ p u} → I) Subtype.val_injective S hS h hh]
  unfold gE
  refine PRF1P.DataA.splitIntegralP1AS3H (Equiv.sumCompl p) _ _ _ fun x => ?_
  have hd := @PRF1P.DataA.blockDensityP1AS3H _ _ _ _ _ _ (fun a b => Classical.propDecidable (a = b)) (fun a b => Classical.propDecidable (a = b))
    (fun a b => Classical.propDecidable (a = b)) (Equiv.sumCompl p) S (S.submatrix (Subtype.val : {u // p u} → I) Subtype.val)
    (S.submatrix (Subtype.val : {u // ¬ p u} → I) Subtype.val) (hS.submatrix Subtype.val_injective) (hS.submatrix Subtype.val_injective)
    (fun _ _ => rfl) (fun i j => h1 _ _ i.2 j.2) (fun i j => h2 _ _ i.2 j.2) (fun _ _ => rfl) x
  rw [hd]
  simp only [Equiv.sumCompl_apply_inl, Equiv.sumCompl_apply_inr]
  push_cast
  ring

theorem gE_one (S : Matrix I I ℝ) (hS : S.PosDef) : gE S (fun _ => 1) = 1 := by
  unfold gE
  simp only [mul_one]
  rw [integral_complex_ofReal, PRF1P.pdens_integral_P1AS5 S hS]
  simp

end

end TrP
end PaperLean

namespace PaperLean
namespace TrP

noncomputable section

open PRF1P.BKAR (Pair)

variable {n : ℕ} {I : Type} [Fintype I]

/-- 1 on the diagonal, the pair variable off the diagonal -/
def cf {E : Type} [One E] (z : Pair n → E) (i j : Fin n) : E := if h : i ≠ j then z (pr i j h) else 1

/-- 0 on the diagonal, the pair variable off the diagonal -/
def co {E : Type} [Zero E] (z : Pair n → E) (i j : Fin n) : E := if h : i ≠ j then z (pr i j h) else 0

/-- the interpolated covariance -/
def Mr (own : I → Fin n) (C : Matrix I I ℝ) (t : Pair n → ℝ) : Matrix I I ℝ := fun u v => cf t (own u) (own v) * C u v

def Mo (own : I → Fin n) (C : Matrix I I ℝ) (t : Pair n → ℝ) : Matrix I I ℝ := fun u v => co t (own u) (own v) * C u v

def Mz (own : I → Fin n) (C : Matrix I I ℝ) (z : Pair n → ℂ) : Matrix I I ℂ := fun u v => cf z (own u) (own v) * (C u v : ℂ)

theorem co_symm {E : Type} [Zero E] (z : Pair n → E) (i j : Fin n) : co z i j = co z j i := by
  unfold co
  by_cases h : i = j
  · simp [h]
  · rw [dif_pos h, dif_pos (Ne.symm h), pr_symm]

theorem cf_symm {E : Type} [One E] (z : Pair n → E) (i j : Fin n) : cf z i j = cf z j i := by
  unfold cf
  by_cases h : i = j
  · simp [h]
  · rw [dif_pos h, dif_pos (Ne.symm h), pr_symm]

/-- the hypotheses on the data: `κ c` bounds the row sums of the part off the blocks -/
structure Dat (own : I → Fin n) (C : Matrix I I ℝ) (ρ : Pair n → ℝ) (κ c c₂ : ℝ) : Prop where
  sym : ∀ u v, C u v = C v u
  κ0 : 0 < κ
  κ1 : κ ≤ 1 / 2
  c0 : 0 < c
  row : ∀ u, ∑ v, |co ρ (own u) (own v)| * |C u v| ≤ κ * c
  floor : ∀ y : I → ℝ, c * (y ⬝ᵥ y) ≤ y ⬝ᵥ (Mr own C 0 *ᵥ y)
  ceil : ∀ y : I → ℝ, y ⬝ᵥ (Mr own C 0 *ᵥ y) ≤ c₂ * (y ⬝ᵥ y)

variable {own : I → Fin n} {C : Matrix I I ℝ} {ρ : Pair n → ℝ} {κ c c₂ : ℝ}

theorem Mr_eq (t : Pair n → ℝ) : Mr own C t = Mr own C 0 + Mo own C t := by
  ext u v
  simp only [Mr, Mo, Matrix.add_apply, cf, co]
  split_ifs <;> simp

theorem Mr_symm (hD : Dat own C ρ κ c c₂) (t : Pair n → ℝ) : (Mr own C t).IsSymm := by
  ext u v
  simp only [Matrix.transpose_apply, Mr]
  rw [cf_symm, hD.sym]

theorem Mo_symm (hD : Dat own C ρ κ c c₂) (t : Pair n → ℝ) : (Mo own C t).IsSymm := by
  ext u v
  simp only [Matrix.transpose_apply, Mo]
  rw [co_symm, hD.sym]

theorem Mo_row (hD : Dat own C ρ κ c c₂) (t : Pair n → ℝ) (ht : ∀ e, |t e| ≤ ρ e) (u : I) : ∑ v, |Mo own C t u v| ≤ κ * c := by
  refine le_trans (Finset.sum_le_sum fun v _ => ?_) (hD.row u)
  rw [Mo, abs_mul]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  unfold co
  split_ifs with h
  · exact (ht _).trans (le_abs_self _)
  · exact le_rfl

theorem isHerm {S : Matrix I I ℝ} (h : S.IsSymm) : S.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr h

theorem Mo_quad (hD : Dat own C ρ κ c c₂) (t : Pair n → ℝ) (ht : ∀ e, |t e| ≤ ρ e) (y : I → ℝ) :
    |y ⬝ᵥ (Mo own C t *ᵥ y)| ≤ κ * c * (y ⬝ᵥ y) :=
  PRF1P.DataA.schurP1AS3H _ _ (isHerm (Mo_symm hD t)) (Mo_row hD t ht) y

theorem yy (y : I → ℝ) : 0 ≤ y ⬝ᵥ y := Finset.sum_nonneg fun i _ => mul_self_nonneg (y i)

theorem Mr_two (hD : Dat own C ρ κ c c₂) (t : Pair n → ℝ) (ht : ∀ e, |t e| ≤ ρ e) (y : I → ℝ) :
    (1 - κ) * (y ⬝ᵥ (Mr own C 0 *ᵥ y)) ≤ y ⬝ᵥ (Mr own C t *ᵥ y) ∧ y ⬝ᵥ (Mr own C t *ᵥ y) ≤ (1 + κ) * (y ⬝ᵥ (Mr own C 0 *ᵥ y)) := by
  have h := abs_le.1 (Mo_quad hD t ht y)
  have h2 : κ * c * (y ⬝ᵥ y) ≤ κ * (y ⬝ᵥ (Mr own C 0 *ᵥ y)) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hD.floor y) hD.κ0.le
  rw [Mr_eq t, Matrix.add_mulVec, dotProduct_add]
  constructor <;> linarith [h.1, h.2]

theorem Mr_floor (hD : Dat own C ρ κ c c₂) (t : Pair n → ℝ) (ht : ∀ e, |t e| ≤ ρ e) (y : I → ℝ) :
    c / 2 * (y ⬝ᵥ y) ≤ y ⬝ᵥ (Mr own C t *ᵥ y) := by
  have h := (Mr_two hD t ht y).1
  have h1 := hD.floor y
  have h2 : 1 / 2 * (y ⬝ᵥ (Mr own C 0 *ᵥ y)) ≤ (1 - κ) * (y ⬝ᵥ (Mr own C 0 *ᵥ y)) :=
    mul_le_mul_of_nonneg_right (by linarith [hD.κ1]) ((mul_nonneg hD.c0.le (yy y)).trans h1)
  linarith

theorem pd_of_floor {S : Matrix I I ℝ} (hs : S.IsSymm) {a : ℝ} (ha : 0 < a) (h : ∀ y : I → ℝ, a * (y ⬝ᵥ y) ≤ y ⬝ᵥ (S *ᵥ y)) : S.PosDef := by
  refine PRF1P.DataA.makePdP1AS3H S (isHerm hs) fun y hy => lt_of_lt_of_le (mul_pos ha ?_) (h y)
  exact lt_of_le_of_ne (yy y) fun h0 => hy (dotProduct_self_eq_zero.1 h0.symm)

theorem Mr_pd (hD : Dat own C ρ κ c c₂) (t : Pair n → ℝ) (ht : ∀ e, |t e| ≤ ρ e) : (Mr own C t).PosDef :=
  pd_of_floor (Mr_symm hD t) (half_pos hD.c0) (Mr_floor hD t ht)

theorem smul_one_pd {a : ℝ} (ha : 0 < a) : (a • (1 : Matrix I I ℝ)).PosDef := Matrix.PosDef.one.smul ha

theorem smul_one_inv {a : ℝ} (ha : 0 < a) (y : I → ℝ) : y ⬝ᵥ ((a • (1 : Matrix I I ℝ))⁻¹ *ᵥ y) = a⁻¹ * (y ⬝ᵥ y) := by
  have h : (a • (1 : Matrix I I ℝ))⁻¹ = a⁻¹ • (1 : Matrix I I ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
  rw [h, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]

/-- `|B y|² ≤ r² |y|²` for a symmetric matrix with row sums `≤ r` -/
theorem sq_norm_le {B : Matrix I I ℝ} (hB : B.IsSymm) {r : ℝ} (hr : ∀ u, ∑ v, |B u v| ≤ r) (h0 : 0 ≤ r) (y : I → ℝ) :
    (B *ᵥ y) ⬝ᵥ (B *ᵥ y) ≤ r ^ 2 * (y ⬝ᵥ y) := by
  have h1 : (B *ᵥ y) ⬝ᵥ (B *ᵥ y) = y ⬝ᵥ ((B * B) *ᵥ y) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec y B, ← Matrix.mulVec_transpose, hB.eq]
  rw [h1]
  refine (le_abs_self _).trans (PRF1P.DataA.schurP1AS3H (B * B) (r ^ 2) (isHerm ?_) ?_ y)
  · show (B * B)ᵀ = B * B
    rw [Matrix.transpose_mul, hB.eq]
  · intro u
    calc ∑ v, |(B * B) u v| ≤ ∑ v, ∑ w, |B u w| * |B w v| := by
          refine Finset.sum_le_sum fun v _ => ?_
          rw [Matrix.mul_apply]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
          exact Finset.sum_congr rfl fun w _ => abs_mul _ _
      _ = ∑ w, |B u w| * ∑ v, |B w v| := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun w _ => (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ w, |B u w| * r := Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hr w) (abs_nonneg _)
      _ = (∑ w, |B u w|) * r := (Finset.sum_mul _ _ _).symm
      _ ≤ r ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right (hr u) h0

/-- the real covariance of the modulus of the complex Gaussian -/
theorem G_le (hD : Dat own C ρ κ c c₂) (t t' : Pair n → ℝ) (ht : ∀ e, |t e| ≤ ρ e) (ht' : ∀ e, |t' e| ≤ ρ e) (y : I → ℝ) :
    y ⬝ᵥ (Mr own C t *ᵥ y) ≤ y ⬝ᵥ ((Mr own C t + Mo own C t' * (Mr own C t)⁻¹ * Mo own C t') *ᵥ y) ∧
    y ⬝ᵥ ((Mr own C t + Mo own C t' * (Mr own C t)⁻¹ * Mo own C t') *ᵥ y) ≤ (1 + 2 * κ) * (y ⬝ᵥ (Mr own C 0 *ᵥ y)) := by
  set A := Mr own C t with hA
  set B := Mo own C t' with hB
  have hBs : B.IsSymm := Mo_symm hD t'
  have hpd : A.PosDef := Mr_pd hD t ht
  have h1 : y ⬝ᵥ ((B * A⁻¹ * B) *ᵥ y) = (B *ᵥ y) ⬝ᵥ (A⁻¹ *ᵥ (B *ᵥ y)) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec y B, ← Matrix.mulVec_transpose, hBs.eq]
  have h2 : 0 ≤ (B *ᵥ y) ⬝ᵥ (A⁻¹ *ᵥ (B *ᵥ y)) := by
    have := hpd.inv.posSemidef.dotProduct_mulVec_nonneg (B *ᵥ y)
    simpa only [star_trivial] using this
  have h3 : (B *ᵥ y) ⬝ᵥ (A⁻¹ *ᵥ (B *ᵥ y)) ≤ (c / 2)⁻¹ * ((B *ᵥ y) ⬝ᵥ (B *ᵥ y)) := by
    rw [← smul_one_inv (half_pos hD.c0)]
    refine PRF1P.DataA.inv_le_P1AS2 _ A (smul_one_pd (half_pos hD.c0)) hpd (fun x => ?_) _
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    exact Mr_floor hD t ht x
  have hkc : 0 ≤ κ * c := mul_nonneg hD.κ0.le hD.c0.le
  have h4 := sq_norm_le hBs (Mo_row hD t' ht') hkc y
  have h5 : (c / 2)⁻¹ * ((B *ᵥ y) ⬝ᵥ (B *ᵥ y)) ≤ κ * (y ⬝ᵥ (Mr own C 0 *ᵥ y)) := by
    have hc := hD.c0
    calc (c / 2)⁻¹ * ((B *ᵥ y) ⬝ᵥ (B *ᵥ y)) ≤ (c / 2)⁻¹ * ((κ * c) ^ 2 * (y ⬝ᵥ y)) :=
          mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = 2 * κ * (κ * (c * (y ⬝ᵥ y))) := by field_simp
      _ ≤ 1 * (κ * (c * (y ⬝ᵥ y))) :=
          mul_le_mul_of_nonneg_right (by linarith [hD.κ1]) (mul_nonneg hD.κ0.le (mul_nonneg hc.le (yy y)))
      _ ≤ κ * (y ⬝ᵥ (Mr own C 0 *ᵥ y)) := by
          rw [one_mul]
          exact mul_le_mul_of_nonneg_left (hD.floor y) hD.κ0.le
  have h6 := (Mr_two hD t ht y).2
  rw [Matrix.add_mulVec, dotProduct_add, h1]
  constructor <;> linarith

theorem det_mono {G H : Matrix I I ℝ} (hG : G.PosDef) (hH : H.PosDef) (h : ∀ y : I → ℝ, y ⬝ᵥ (G *ᵥ y) ≤ y ⬝ᵥ (H *ᵥ y)) : G.det ≤ H.det := by
  by_contra hn
  push Not at hn
  have h1 : ∀ y : I → ℝ, Real.exp (-(1 / 2) * (y ⬝ᵥ (G⁻¹ *ᵥ y))) ≤ Real.exp (-(1 / 2) * (y ⬝ᵥ (H⁻¹ *ᵥ y))) := by
    intro y
    have := PRF1P.DataA.inv_le_P1AS2 G H hG hH h y
    exact Real.exp_le_exp.2 (by linarith)
  have hd : G.det ^ (-(1 : ℝ) / 2) < H.det ^ (-(1 : ℝ) / 2) := Real.rpow_lt_rpow_of_neg hH.det_pos hn (by norm_num)
  have hiG := PRF1P.pdens_integral_P1AS5 G hG
  have hiH := PRF1P.pdens_integral_P1AS5 H hH
  have key : ∀ S : Matrix I I ℝ, S.PosDef → (∫ y : I → ℝ, Real.exp (-(1 / 2) * (y ⬝ᵥ (S⁻¹ *ᵥ y)))) ≠ 0 ∧
      Integrable fun y : I → ℝ => Real.exp (-(1 / 2) * (y ⬝ᵥ (S⁻¹ *ᵥ y))) := by
    intro S hS
    have h1 := PRF1P.pdens_integral_P1AS5 S hS
    unfold PRF1P.pdens at h1
    rw [integral_const_mul] at h1
    have h2 := right_ne_zero_of_mul (h1.trans_ne one_ne_zero)
    exact ⟨h2, by_contra fun hc => h2 (integral_undef hc)⟩
  have hpi : (0 : ℝ) < (2 * Real.pi) ^ (-(Fintype.card I : ℝ) / 2) := by positivity
  unfold PRF1P.pdens at hiG hiH
  rw [integral_const_mul] at hiG hiH
  have h2 := integral_mono (key G hG).2 (key H hH).2 h1
  have h3 : 0 < ∫ y : I → ℝ, Real.exp (-(1 / 2) * (y ⬝ᵥ (G⁻¹ *ᵥ y))) :=
    lt_of_le_of_ne (integral_nonneg fun y => (Real.exp_pos _).le) (key G hG).1.symm
  have h4 := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hd hpi) h3
  have h5 := mul_le_mul_of_nonneg_left h2 (mul_nonneg hpi.le (Real.rpow_nonneg hH.det_pos.le (-(1 : ℝ) / 2)))
  linarith

end

end TrP
end PaperLean

namespace PaperLean
namespace TrP

noncomputable section

open PRF1P.BKAR (Pair)

variable {n : ℕ} {I : Type} [Fintype I]
variable {own : I → Fin n} {C : Matrix I I ℝ} {ρ : Pair n → ℝ} {κ c c₂ : ℝ}

theorem Mz_eq (z : Pair n → ℂ) : Mz own C z = (Mr own C fun e => (z e).re).map (fun r : ℝ => (r : ℂ)) +
    Complex.I • (Mo own C fun e => (z e).im).map (fun r : ℝ => (r : ℂ)) := by
  ext u v
  simp only [Mz, Mr, Mo, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, cf, co, smul_eq_mul]
  split_ifs with h
  · push_cast
    rw [← Complex.re_add_im (z (pr (own u) (own v) h))]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self,
      add_zero, Complex.add_im, Complex.mul_im, zero_add]
    ring
  · simp

theorem re_im_le {z : Pair n → ℂ} (hz : ∀ e, ‖z e‖ ≤ ρ e) : (∀ e, |(z e).re| ≤ ρ e) ∧ ∀ e, |(z e).im| ≤ ρ e :=
  ⟨fun e => (Complex.abs_re_le_norm _).trans (hz e), fun e => (Complex.abs_im_le_norm _).trans (hz e)⟩

theorem ρ_nonneg {z : Pair n → ℂ} (hz : ∀ e, ‖z e‖ ≤ ρ e) (e : Pair n) : |(0 : Pair n → ℝ) e| ≤ ρ e := by
  simp only [Pi.zero_apply, abs_zero]
  exact (norm_nonneg _).trans (hz e)

theorem det_low (hD : Dat own C ρ κ c c₂) (z : Pair n → ℂ) (hz : ∀ e, ‖z e‖ ≤ ρ e) :
    0 < (1 / 2 : ℝ) ^ Fintype.card I * (Mr own C 0).det ∧ (1 / 2 : ℝ) ^ Fintype.card I * (Mr own C 0).det ≤ ‖(Mz own C z).det‖ := by
  obtain ⟨h1, h2⟩ := re_im_le hz
  have hpd0 := Mr_pd hD 0 (ρ_nonneg hz)
  have hA := Mr_pd hD _ h1
  obtain ⟨hG, _, _, hd⟩ := PRF1P.DataA.cplx_sym_P1AS2 _ _ hA (Mo_symm hD fun e => (z e).im)
  rw [← Mz_eq] at hd
  have h3 := det_mono hA hG fun y => (G_le hD _ _ h1 h2 y).1
  have h4 : (1 / 2 : ℝ) ^ Fintype.card I * (Mr own C 0).det ≤ (Mr own C fun e => (z e).re).det := by
    rw [← Matrix.det_smul]
    refine det_mono (hpd0.smul (by norm_num)) hA fun y => ?_
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    refine le_trans (mul_le_mul_of_nonneg_right (by linarith [hD.κ1]) ?_) (Mr_two hD _ h1 y).1
    exact (mul_nonneg hD.c0.le (yy y)).trans (hD.floor y)
  refine ⟨mul_pos (by positivity) hpd0.det_pos, h4.trans ?_⟩
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [hd, sq]
  exact mul_le_mul_of_nonneg_left h3 hA.det_pos.le

theorem exp_low (hD : Dat own C ρ κ c c₂) {η : ℝ} (hη : 2 * κ ≤ η) (z : Pair n → ℂ) (hz : ∀ e, ‖z e‖ ≤ ρ e) (x : I → ℝ) :
    x ⬝ᵥ (((1 + η) • Mr own C 0)⁻¹ *ᵥ x) ≤ ((fun i => ((x i : ℝ) : ℂ)) ⬝ᵥ ((Mz own C z)⁻¹ *ᵥ (fun i => ((x i : ℝ) : ℂ)))).re := by
  obtain ⟨h1, h2⟩ := re_im_le hz
  have hpd0 := Mr_pd hD 0 (ρ_nonneg hz)
  have hA := Mr_pd hD _ h1
  obtain ⟨hG, _, he, _⟩ := PRF1P.DataA.cplx_sym_P1AS2 _ _ hA (Mo_symm hD fun e => (z e).im)
  rw [Mz_eq, he x]
  have hη0 : 0 < 1 + η := by linarith [hD.κ0]
  refine PRF1P.DataA.inv_le_P1AS2 _ _ hG (hpd0.smul hη0) (fun y => ?_) x
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  refine (G_le hD _ _ h1 h2 y).2.trans (mul_le_mul_of_nonneg_right (by linarith) ?_)
  exact (mul_nonneg hD.c0.le (yy y)).trans (hD.floor y)

theorem Mz_real (t : Pair n → ℝ) : Mz own C (fun e => ((t e : ℝ) : ℂ)) = (Mr own C t).map (fun r : ℝ => (r : ℂ)) := by
  ext u v
  simp only [Mz, Mr, Matrix.map_apply, cf]
  split_ifs <;> push_cast <;> ring

theorem det_map (S : Matrix I I ℝ) : (S.map (fun r : ℝ => (r : ℂ))).det = ((S.det : ℝ) : ℂ) :=
  (RingHom.map_det Complex.ofRealHom S).symm

theorem inv_map (S : Matrix I I ℝ) (hS : S.PosDef) : (S.map (fun r : ℝ => (r : ℂ)))⁻¹ = (S⁻¹).map (fun r : ℝ => (r : ℂ)) := by
  refine Matrix.inv_eq_right_inv ?_
  have h : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S (isUnit_iff_ne_zero.mpr hS.det_pos.ne')
  have h1 := congrArg (Complex.ofRealHom.mapMatrix (m := I)) h
  rw [map_mul, map_one] at h1
  exact h1

/-- the closed region -/
def Kc (ρ : Pair n → ℝ) : Set (Pair n → ℂ) := {z | ∀ e, ‖z e‖ ≤ ρ e}

/-- the open region -/
def Ko (ρ : Pair n → ℝ) : Set (Pair n → ℂ) := {z | ∀ e, ‖z e‖ < ρ e}

theorem Ko_open : IsOpen (Ko ρ) := by
  have : Ko ρ = ⋂ e, {z | ‖z e‖ < ρ e} := by ext z; simp [Ko]
  rw [this]
  exact isOpen_iInter_of_finite fun e => isOpen_lt (by fun_prop) continuous_const

theorem Ko_sub : Ko ρ ⊆ Kc ρ := fun _ hz e => (hz e).le

theorem Kc_pi : Kc ρ = Set.pi Set.univ fun e => Metric.closedBall (0 : ℂ) (ρ e) := by
  ext z
  simp [Kc, Set.mem_pi]

theorem Mz_cont : Continuous fun z : Pair n → ℂ => Mz own C z := by
  refine continuous_matrix fun u v => ?_
  unfold Mz cf
  by_cases h : own u = own v
  · simp [h]
    exact continuous_const
  · simp only [ne_eq, h, not_false_eq_true, dite_true]
    fun_prop

theorem Mz_ana (z : Pair n → ℂ) (u v : I) : AnalyticAt ℂ (fun w => Mz own C w u v) z := by
  unfold Mz cf
  by_cases h : own u = own v
  · simp only [ne_eq, h, not_true_eq_false, dite_false]
    exact analyticAt_const
  · simp only [ne_eq, h, not_false_eq_true, dite_true]
    exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Pair n => ℂ) _).analyticAt z).fun_mul analyticAt_const

theorem det_ana {F : (Pair n → ℂ) → Matrix I I ℂ} {z : Pair n → ℂ} (hF : ∀ i j, AnalyticAt ℂ (fun w => F w i j) z) :
    AnalyticAt ℂ (fun w => (F w).det) z := by
  simp only [Matrix.det_apply']
  refine Finset.analyticAt_fun_sum _ fun σ _ => ?_
  exact analyticAt_const.fun_mul (Finset.analyticAt_fun_prod _ fun i _ => hF _ _)

/-- the square root of the determinant -/
theorem root (hD : Dat own C ρ κ c c₂) (hρ : ∀ e, 0 ≤ ρ e) :
    ∃ R : (Pair n → ℂ) → ℂ, AnalyticOnNhd ℂ R (Ko ρ) ∧ (∀ z ∈ Kc ρ, R z ^ 2 = (Mz own C z).det) ∧
      ∀ t : Pair n → ℝ, (∀ e, |t e| ≤ ρ e) → 0 < (R fun e => ((t e : ℝ) : ℂ)).re ∧ (R fun e => ((t e : ℝ) : ℂ)).im = 0 := by
  have hne : ∀ z ∈ Kc ρ, (Mz own C z).det ≠ 0 := by
    intro z hz h0
    obtain ⟨h1, h2⟩ := det_low hD z hz
    rw [h0, norm_zero] at h2
    linarith
  have hreal : ∀ t : Pair n → ℝ, (∀ e, |t e| ≤ ρ e) →
      0 < ((Mz own C fun e => ((t e : ℝ) : ℂ)).det).re ∧ ((Mz own C fun e => ((t e : ℝ) : ℂ)).det).im = 0 := by
    intro t ht
    rw [Mz_real, det_map]
    exact ⟨(Mr_pd hD t ht).det_pos, Complex.ofReal_im _⟩
  have h0 : (0 : Pair n → ℂ) = fun e => (((0 : Pair n → ℝ) e : ℝ) : ℂ) := by funext e; simp
  have h0' : ∀ e, |(0 : Pair n → ℝ) e| ≤ ρ e := fun e => by simpa using hρ e
  obtain ⟨R, hRc, hR2, hRp⟩ := PRF1P.DataA.cont_root_P1AS2 (Kc ρ) (by
      rw [Kc_pi]; exact isCompact_univ_pi fun e => isCompact_closedBall _ _) (by
      rw [Kc_pi]; exact convex_pi fun e _ => convex_closedBall _ _) 0 (fun e => by simpa using hρ e) (fun z => (Mz own C z).det)
    (Mz_cont.matrix_det).continuousOn hne (by
      have := hreal 0 h0'
      rw [← h0] at this
      exact this)
  refine ⟨R, ?_, hR2, ?_⟩
  · refine PRF1P.DataA.sqrt_analytic_P1AS2 (Ko ρ) Ko_open (fun z => (Mz own C z).det) R ?_ (fun z hz => hne z (Ko_sub hz)) (hRc.mono Ko_sub)
      fun z hz => hR2 z (Ko_sub hz)
    intro z _
    exact det_ana fun i j => Mz_ana z i j
  · intro t ht
    refine hRp _ (fun e => ?_) fun s hs => ?_
    · rw [Complex.norm_real]; exact ht e
    · have h1 : (0 : Pair n → ℂ) + s • ((fun e => ((t e : ℝ) : ℂ)) - 0) = fun e => (((s * t e : ℝ)) : ℂ) := by
        funext e
        simp
      rw [h1]
      refine hreal (fun e => s * t e) fun e => ?_
      rw [abs_mul, abs_of_nonneg hs.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hs.2).trans (ht e)

end

end TrP
end PaperLean

namespace PaperLean
namespace TrP

noncomputable section

open PRF1P.BKAR (Pair)

variable {n : ℕ} {I : Type} [Fintype I]
variable {own : I → Fin n} {C : Matrix I I ℝ} {ρ : Pair n → ℝ} {κ c c₂ : ℝ}

/-- the complex Gaussian integrand -/
def qz (own : I → Fin n) (C : Matrix I I ℝ) (R : (Pair n → ℂ) → ℂ) (F : (I → ℝ) → ℂ) (z : Pair n → ℂ) (x : I → ℝ) : ℂ :=
  (((2 * Real.pi) ^ (-(Fintype.card I : ℝ) / 2) : ℝ) : ℂ) * (R z)⁻¹ *
    Complex.exp (-(1 / 2) * ((fun i => ((x i : ℝ) : ℂ)) ⬝ᵥ ((Mz own C z)⁻¹ *ᵥ (fun i => ((x i : ℝ) : ℂ))))) * F x

theorem qz_ana (hD : Dat own C ρ κ c c₂) (R : (Pair n → ℂ) → ℂ) (hRa : AnalyticOnNhd ℂ R (Ko ρ)) (hR2 : ∀ z ∈ Kc ρ, R z ^ 2 = (Mz own C z).det)
    (F : (I → ℝ) → ℂ) (x : I → ℝ) : AnalyticOnNhd ℂ (fun z => qz own C R F z x) (Ko ρ) := by
  intro z hz
  have hd0 : (Mz own C z).det ≠ 0 := by
    intro h0
    obtain ⟨h1, h2⟩ := det_low hD z (Ko_sub hz)
    rw [h0, norm_zero] at h2
    linarith
  have hR : R z ≠ 0 := by
    intro h0
    have := hR2 z (Ko_sub hz)
    rw [h0] at this
    exact hd0 (by rw [← this]; simp)
  have hA := fun i j => Mz_ana (own := own) (C := C) z i j
  have hI (i j : I) : AnalyticAt ℂ (fun w => (Mz own C w)⁻¹ i j) z := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, Matrix.adjugate_apply]
    refine ((det_ana (F := Mz own C) hA).fun_inv hd0).fun_mul ?_
    refine det_ana fun k l => ?_
    simp only [Matrix.updateRow_apply]
    by_cases hk : k = j
    · simp only [if_pos hk]
      exact analyticAt_const
    · simp only [if_neg hk]
      exact hA k l
  let y : I → ℂ := fun i => (x i : ℂ)
  have hQ : AnalyticAt ℂ (fun w => -(1 / 2 : ℂ) * (y ⬝ᵥ ((Mz own C w)⁻¹ *ᵥ y))) z := by
    simp only [Matrix.mulVec, dotProduct]
    refine analyticAt_const.fun_mul (Finset.analyticAt_fun_sum _ fun i _ => ?_)
    refine analyticAt_const.fun_mul (Finset.analyticAt_fun_sum _ fun j _ => ?_)
    exact (hI i j).fun_mul analyticAt_const
  unfold qz
  refine AnalyticAt.fun_mul ?_ analyticAt_const
  refine (analyticAt_const.fun_mul ((hRa z hz).fun_inv hR)).fun_mul ?_
  simp only [Complex.exp_eq_exp_ℂ]
  exact (NormedSpace.exp_analytic (𝕂 := ℂ) _).comp hQ

theorem qz_meas (R : (Pair n → ℂ) → ℂ) (F : (I → ℝ) → ℂ) (hF : Measurable F) (z : Pair n → ℂ) :
    AEStronglyMeasurable (qz own C R F z) volume := by
  apply Measurable.aestronglyMeasurable
  unfold qz
  refine Measurable.mul (Measurable.mul measurable_const ?_) hF
  apply Continuous.measurable
  simp only [Matrix.mulVec, dotProduct]
  fun_prop

/-- **the pointwise bound of the complex Gaussian** by the Gaussian with covariance `(1 + η) D` -/
theorem qz_le (hD : Dat own C ρ κ c c₂) {η : ℝ} (hη : 2 * κ ≤ η) (hη1 : η ≤ 1) (R : (Pair n → ℂ) → ℂ) (hR2 : ∀ z ∈ Kc ρ, R z ^ 2 = (Mz own C z).det)
    (F : (I → ℝ) → ℂ) (z : Pair n → ℂ) (hz : z ∈ Kc ρ) (x : I → ℝ) :
    ‖qz own C R F z x‖ ≤ 2 ^ Fintype.card I * (PRF1P.pdens ((1 + η) • Mr own C 0) x * ‖F x‖) := by
  obtain ⟨hN, hN2⟩ := det_low hD z hz
  have hx := exp_low hD hη z hz x
  have hpd0 := Mr_pd hD 0 (ρ_nonneg hz)
  have hη0 : 0 < 1 + η := by linarith [hD.κ0]
  set d0 := (Mr own C 0).det with hd0
  have hd0p : 0 < d0 := hpd0.det_pos
  set k := Fintype.card I with hk
  have hpi : (0 : ℝ) < (2 * Real.pi) ^ (-(k : ℝ) / 2) := by positivity
  have hRn : ‖R z‖ ^ 2 = ‖(Mz own C z).det‖ := by rw [← norm_pow, hR2 z hz]
  have h1 : ‖R z‖⁻¹ ≤ 2 ^ k * ((1 + η) ^ k * d0) ^ (-(1 : ℝ) / 2) := by
    have hb : (0 : ℝ) < (1 + η) ^ k * d0 := by positivity
    have e1 : 2 ^ k * ((1 + η) ^ k * d0) ^ (-(1 : ℝ) / 2) = (Real.sqrt ((1 / 4) ^ k * ((1 + η) ^ k * d0)))⁻¹ := by
      rw [neg_div, Real.rpow_neg hb.le, ← Real.sqrt_eq_rpow, Real.sqrt_mul (x := (1 / 4 : ℝ) ^ k) (by positivity), mul_inv]
      congr 1
      have : ((1 / 4 : ℝ)) ^ k = ((1 / 2) ^ k) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [this, Real.sqrt_sq (by positivity), ← inv_pow]
      norm_num
    rw [e1]
    refine inv_anti₀ (Real.sqrt_pos.2 (by positivity)) ?_
    refine Real.sqrt_le_iff.2 ⟨norm_nonneg _, ?_⟩
    rw [hRn]
    refine le_trans ?_ hN2
    rw [← mul_assoc, ← mul_pow]
    refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) _) hd0p.le
  have h2 : ‖Complex.exp (-(1 / 2) * ((fun i => ((x i : ℝ) : ℂ)) ⬝ᵥ ((Mz own C z)⁻¹ *ᵥ (fun i => ((x i : ℝ) : ℂ)))))‖ ≤
      Real.exp (-(1 / 2) * (x ⬝ᵥ (((1 + η) • Mr own C 0)⁻¹ *ᵥ x))) := by
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.2 ?_
    have : (-(1 / 2) : ℂ) = ((-(1 / 2) : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.re_ofReal_mul]
    linarith
  unfold qz PRF1P.pdens
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hpi.le, norm_inv, Matrix.det_smul]
  have h3 : (2 * Real.pi) ^ (-(k : ℝ) / 2) * ‖R z‖⁻¹ ≤ (2 * Real.pi) ^ (-(k : ℝ) / 2) * (2 ^ k * ((1 + η) ^ k * d0) ^ (-(1 : ℝ) / 2)) :=
    mul_le_mul_of_nonneg_left h1 hpi.le
  have h4 := mul_le_mul h3 h2 (norm_nonneg _) ((mul_nonneg hpi.le (inv_nonneg.2 (norm_nonneg _))).trans h3)
  refine (mul_le_mul_of_nonneg_right h4 (norm_nonneg (F x))).trans (le_of_eq ?_)
  ring

theorem qz_real (hD : Dat own C ρ κ c c₂) (R : (Pair n → ℂ) → ℂ) (hR2 : ∀ z ∈ Kc ρ, R z ^ 2 = (Mz own C z).det)
    (hRp : ∀ t : Pair n → ℝ, (∀ e, |t e| ≤ ρ e) → 0 < (R fun e => ((t e : ℝ) : ℂ)).re ∧ (R fun e => ((t e : ℝ) : ℂ)).im = 0)
    (F : (I → ℝ) → ℂ) (t : Pair n → ℝ) (ht : ∀ e, |t e| ≤ ρ e) (x : I → ℝ) :
    qz own C R F (fun e => ((t e : ℝ) : ℂ)) x = (PRF1P.pdens (Mr own C t) x : ℂ) * F x := by
  have hpd := Mr_pd hD t ht
  obtain ⟨h1, h2⟩ := hRp t ht
  have h3 := hR2 (fun e => ((t e : ℝ) : ℂ)) (fun e => by rw [Complex.norm_real]; exact ht e)
  set r := R fun e => ((t e : ℝ) : ℂ) with hr
  have hr' : r = ((r.re : ℝ) : ℂ) := Complex.ext rfl (by rw [h2, Complex.ofReal_im])
  have h4 : r.re = Real.sqrt (Mr own C t).det := by
    rw [Mz_real, det_map, hr'] at h3
    have h5 : r.re ^ 2 = (Mr own C t).det := by exact_mod_cast h3
    rw [← h5, Real.sqrt_sq h1.le]
  have h6 : r⁻¹ = (((Mr own C t).det ^ (-(1 : ℝ) / 2) : ℝ) : ℂ) := by
    rw [hr', h4, neg_div, Real.rpow_neg hpd.det_pos.le, ← Real.sqrt_eq_rpow, Complex.ofReal_inv]
  unfold qz PRF1P.pdens
  rw [← hr, h6, Mz_real, inv_map _ hpd]
  have h7 : (-(1 / 2) * ((fun i => ((x i : ℝ) : ℂ)) ⬝ᵥ (((Mr own C t)⁻¹.map fun r : ℝ => (r : ℂ)) *ᵥ fun i => ((x i : ℝ) : ℂ)))) =
      ((-(1 / 2) * (x ⬝ᵥ ((Mr own C t)⁻¹ *ᵥ x)) : ℝ) : ℂ) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
    push_cast
    ring
  rw [h7]
  push_cast
  ring

/-- **Cauchy's estimate** for the mixed derivatives in the pair variables at a point of the cube -/
theorem cauchy (hD : Dat own C ρ κ c c₂) {η : ℝ} (hη : 2 * κ ≤ η) (hη1 : η ≤ 1) (r : Pair n → ℝ) (hr : ∀ e, 0 < r e) (hρ : ∀ e, 1 + 2 * r e ≤ ρ e)
    (F : (I → ℝ) → ℂ) (hF : F ∈ BM I) (l : List (Pair n)) (hl : l.Nodup) (x0 : Pair n → ℝ) (hx0 : ∀ e, 0 ≤ x0 e ∧ x0 e ≤ 1) :
    ‖l.foldr PRF1P.DataA.pdR_P1AS2 (fun t => gE (Mr own C t) F) x0‖ ≤
      (l.map fun e => (r e)⁻¹).prod * (2 ^ Fintype.card I * ∫ x : I → ℝ, PRF1P.pdens ((1 + η) • Mr own C 0) x * ‖F x‖) := by
  have hρ0 : ∀ e, 0 ≤ ρ e := fun e => by linarith [hr e, hρ e]
  obtain ⟨R, hRa, hR2, hRp⟩ := root hD hρ0
  obtain ⟨hFm, KF, hKF⟩ := hF
  have hpd0 : (Mr own C 0).PosDef := Mr_pd hD 0 fun e => by simpa using hρ0 e
  have hη0 : 0 < 1 + η := by linarith [hD.κ0]
  have hint : Integrable fun x : I → ℝ => PRF1P.pdens ((1 + η) • Mr own C 0) x * ‖F x‖ :=
    (pdens_integrable _ (hpd0.smul hη0)).mul_bdd (c := KF) hFm.norm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by rw [norm_norm]; exact hKF x)
  let Zc : (Pair n → ℂ) → ℂ := fun z => ∫ x, qz own C R F z x
  have hdiff := PRF1P.DataA.diff_integral_P1AS2 (volume : Measure (I → ℝ)) (Ko ρ) Ko_open (qz own C R F) (qz_ana hD R hRa hR2 F) (qz_meas R F hFm)
    _ (hint.const_mul (2 ^ Fintype.card I)) (fun z hz x => qz_le hD hη hη1 R hR2 F z (Ko_sub hz) x)
  have hbd : ∀ z ∈ Kc ρ, ‖Zc z‖ ≤ 2 ^ Fintype.card I * ∫ x : I → ℝ, PRF1P.pdens ((1 + η) • Mr own C 0) x * ‖F x‖ := by
    intro z hz
    rw [← integral_const_mul]
    exact norm_integral_le_of_norm_le (hint.const_mul _) (Filter.Eventually.of_forall fun x => qz_le hD hη hη1 R hR2 F z hz x)
  have hball : ∀ (z : Pair n → ℂ), (∀ e, ‖z e - ((x0 e : ℝ) : ℂ)‖ ≤ r e) → z ∈ Ko ρ := by
    intro z hz e
    have h1 : ‖z e‖ ≤ ‖z e - ((x0 e : ℝ) : ℂ)‖ + ‖((x0 e : ℝ) : ℂ)‖ := by
      simpa using norm_add_le (z e - ((x0 e : ℝ) : ℂ)) ((x0 e : ℝ) : ℂ)
    rw [Complex.norm_real, Real.norm_of_nonneg (hx0 e).1] at h1
    linarith [hz e, (hx0 e).2, hr e, hρ e]
  have hall : ∀ (z : Pair n → ℂ), (∀ e ∈ l, ‖z e - ((x0 e : ℝ) : ℂ)‖ ≤ r e) → (∀ e, e ∉ l → z e = ((x0 e : ℝ) : ℂ)) → z ∈ Ko ρ := by
    intro z h1 h2
    refine hball z fun e => ?_
    by_cases he : e ∈ l
    · exact h1 e he
    · rw [h2 e he, sub_self, norm_zero]; exact (hr e).le
  have hnd : ∀ (L₁ L₂ : List (Pair n)) (e : Pair n), l = L₁ ++ e :: L₂ → (e :: L₂).Nodup := by
    intro L₁ L₂ e h
    rw [h] at hl
    exact hl.of_append_right
  have h1 : l.foldr PRF1P.DataA.pdR_P1AS2 (fun t => gE (Mr own C t) F) x0 =
      l.foldr PRF1P.DataA.pdC_P1AS2 Zc (fun e => ((x0 e : ℝ) : ℂ)) := by
    refine PRF1P.DataA.real_complex_P1AS2 l _ Zc x0 r (fun e _ => hr e) ?_ ?_
    · intro σ hσ hσ'
      have hσK : (fun e => ((σ e : ℝ) : ℂ)) ∈ Ko ρ := by
        refine hall _ (fun e he => ?_) fun e he => by rw [hσ' e he]
        rw [← Complex.ofReal_sub, Complex.norm_real]
        exact (hσ e he).le
      have hσ2 : ∀ e, |σ e| ≤ ρ e := fun e => by
        have := (hσK e).le
        rwa [Complex.norm_real] at this
      show gE (Mr own C σ) F = ∫ x, qz own C R F (fun e => ((σ e : ℝ) : ℂ)) x
      unfold gE
      congr 1
      funext x
      exact (qz_real hD R hR2 hRp F σ hσ2 x).symm
    · intro L₁ L₂ e hL σ hσ hσ'
      refine hdiff L₂ e (hnd L₁ L₂ e hL) (fun e' => ((σ e' : ℝ) : ℂ)) ?_
      refine hall _ (fun e he => ?_) fun e he => by rw [hσ' e he]
      rw [← Complex.ofReal_sub, Complex.norm_real]
      exact (hσ e he).le
  rw [h1]
  refine PRF1P.DataA.cauchy_iter_P1AS2 l hl Zc _ r (fun e _ => hr e) _ (fun z hz hz' => hbd z (Ko_sub (hall z hz hz'))) ?_
  intro L₁ L₂ e hL z hz hz'
  have hel : e ∈ l := by rw [hL]; simp
  apply DifferentiableOn.diffContOnCl
  rw [closure_ball _ (ne_of_gt (hr e))]
  intro w hw
  apply DifferentiableAt.differentiableWithinAt
  have hw' : ‖w - ((x0 e : ℝ) : ℂ)‖ ≤ r e := by
    rw [Metric.mem_closedBall, dist_eq_norm] at hw
    exact hw
  have key := hdiff L₂ e (hnd L₁ L₂ e hL) (Function.update z e w) (hall _ (fun e' he' => by
      by_cases hee : e' = e
      · subst hee; rw [Function.update_self]; exact hw'
      · rw [Function.update_of_ne hee]; exact hz e' he') fun e' he' => by
      have hee : e' ≠ e := fun h => he' (h ▸ hel)
      rw [Function.update_of_ne hee]; exact hz' e' he')
  simpa only [Function.update_idem, Function.update_self] using key

end

end TrP
end PaperLean

namespace PaperLean
namespace TrP

noncomputable section

open PRF1P.BKAR (Pair)

variable {n : ℕ} {I : Type} [Fintype I]
variable {own : I → Fin n} {C : Matrix I I ℝ} {ρ : Pair n → ℝ} {κ c c₂ : ℝ}

theorem quad_reindex {J : Type} [Fintype J] (e : J ≃ I) (S : Matrix I I ℝ) (y : J → ℝ) :
    y ⬝ᵥ ((S.submatrix e e) *ᵥ y) = (fun i => y (e.symm i)) ⬝ᵥ (S *ᵥ fun i => y (e.symm i)) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
  rw [← e.sum_comp]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← e.sum_comp]
  simp

/-- the index equivalences of the full set -/
def eU : (univ : Finset I) ≃ I := ⟨Subtype.val, fun i => ⟨i, Finset.mem_univ i⟩, fun _ => rfl, fun _ => rfl⟩

def eE : ((univ \ ∅ : Finset I)) ≃ I := ⟨Subtype.val, fun i => ⟨i, by simp⟩, fun _ => rfl, fun _ => rfl⟩

theorem pexpC_eq (S : Matrix I I ℝ) (F : (I → ℝ) → ℂ) :
    PRF1P.pexpC (univ : Finset I) ∅ (S.submatrix (Subtype.val : ↥(univ : Finset I) → I) Subtype.val) F = gE S F := by
  unfold PRF1P.pexpC gE
  have hp := volume_measurePreserving_piCongrLeft (fun _ : I => ℝ) (eE (I := I))
  rw [← hp.integral_comp']
  congr 1
  funext x
  have h1 : (MeasurableEquiv.piCongrLeft (fun _ : I => ℝ) (eE (I := I))) x = PRF1P.ext (univ \ ∅) x := by
    funext i
    have h2 : i ∈ (univ \ ∅ : Finset I) := by simp
    have h := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : I => ℝ) (eE (I := I)) x ⟨i, h2⟩
    refine h.trans ?_
    simp only [PRF1P.ext, dif_pos h2]
  rw [h1]
  congr 2
  refine (pdens_inst _ _ _ _).trans (pdens_reindex (eU (I := I)) S (PRF1P.ext (univ \ ∅) x))

theorem smooth (hD : Dat own C ρ κ c c₂) (hρ : ∀ e, 3 / 2 ≤ ρ e) (F : (I → ℝ) → ℂ) (hF : F ∈ BM I) (k : ℕ) :
    ContDiffOn ℝ k (fun t : Pair n → ℝ => gE (Mr own C t) F) (PRF1P.BKAR.boxP1AS3 n) := by
  obtain ⟨hFm, KF, hKF⟩ := hF
  have hbox : ∀ t ∈ PRF1P.BKAR.boxP1AS3 n, ∀ e, |t e| ≤ ρ e := by
    intro t ht e
    have h := ht e (Set.mem_univ e)
    exact (abs_le.2 ⟨by linarith [h.1], h.2.le⟩).trans (hρ e)
  set a : ℝ := 2 * (|c₂| + 1) with ha
  have ha0 : 0 < a := by positivity
  have key := PRF1P.gaussSmoothP1AS3 (univ : Finset I) ∅
    (fun t : Pair n → ℝ => (Mr own C t).submatrix (Subtype.val : ↥(univ : Finset I) → I) Subtype.val) (PRF1P.BKAR.boxP1AS3 n)
    (PRF1P.BKAR.boxFactsP1AS3 n).1 (fun i j m => by
      simp only [Matrix.submatrix_apply, Mr, cf]
      split_ifs
      · exact ((contDiff_apply ℝ ℝ _).mul contDiff_const).contDiffOn
      · exact contDiffOn_const)
    (fun t ht => (Mr_pd hD t (hbox t ht)).submatrix Subtype.val_injective) F hFm (fun _ => 0) KF (1 / (2 * a)) (by positivity)
    (fun x => by simpa using hKF x) (fun t ht x => by
      set v : ↥(univ : Finset I) → ℝ := fun u => if h : u.1 ∈ (univ \ ∅ : Finset I) then x ⟨u.1, h⟩ else 0 with hv
      have h1 : ∑ i, x i ^ 2 = v ⬝ᵥ v := by
        unfold dotProduct
        rw [← (eE.trans eU.symm : (univ \ ∅ : Finset I) ≃ (univ : Finset I)).sum_comp]
        refine Finset.sum_congr rfl fun i _ => ?_
        have : v ((eE.trans eU.symm : (univ \ ∅ : Finset I) ≃ (univ : Finset I)) i) = x i := by
          rw [hv]
          exact dif_pos i.2
        rw [this, sq]
      have h2 := PRF1P.DataA.inv_le_P1AS2 ((Mr own C t).submatrix (Subtype.val : ↥(univ : Finset I) → I) Subtype.val) (a • (1 : Matrix (univ : Finset I) (univ : Finset I) ℝ))
        ((Mr_pd hD t (hbox t ht)).submatrix Subtype.val_injective) (Matrix.PosDef.one.smul ha0) (fun y => by
          rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
          have h3 := quad_reindex (eU (I := I)) (Mr own C t) y
          have h4 : y ⬝ᵥ y = (fun i => y (eU.symm i)) ⬝ᵥ fun i => y (eU.symm i) := by
            unfold dotProduct
            rw [← (eU (I := I)).sum_comp]
            simp
          refine le_trans (le_of_eq h3) ?_
          rw [h4]
          refine (Mr_two hD t (hbox t ht) _).2.trans ?_
          have h5 := hD.ceil fun i => y (eU.symm i)
          have h6 := yy fun i => y (eU.symm i)
          have h7 := (mul_nonneg hD.c0.le h6).trans (hD.floor _)
          have h8 : c₂ * ((fun i => y (eU.symm i)) ⬝ᵥ fun i => y (eU.symm i)) ≤ (|c₂| + 1) * ((fun i => y (eU.symm i)) ⬝ᵥ fun i => y (eU.symm i)) :=
            mul_le_mul_of_nonneg_right (by linarith [le_abs_self c₂]) h6
          rw [ha, mul_assoc]
          refine mul_le_mul (by linarith [hD.κ1]) (h5.trans h8) h7 (by norm_num)) v
      have h3 := smul_one_inv ha0 v
      have h4 : a⁻¹ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (((Mr own C t).submatrix (Subtype.val : ↥(univ : Finset I) → I) Subtype.val)⁻¹ *ᵥ v) := by
        rw [← h3]
        convert h2 using 5
        ext i j
        by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
      rw [h1]
      have h5 : -(1 / (2 * a)) * (v ⬝ᵥ v) = -(1 / 2) * (a⁻¹ * (v ⬝ᵥ v)) := by field_simp
      rw [h5]
      linarith) k
  refine key.congr fun t _ => ?_
  exact (pexpC_eq _ _).symm

/-- a function that reads the labels with property `p` only -/
def Rds {E : Type} (p : I → Prop) (F : (I → ℝ) → E) : Prop := ∀ x x' : I → ℝ, (∀ u, p u → x u = x' u) → F x = F x'

theorem rds_fac (p : I → Prop) (F : (I → ℝ) → ℂ) (hr : Rds p F) (hF : F ∈ BM I) : ∃ g ∈ BM {u // p u}, ∀ x, F x = g fun u => x u := by
  refine ⟨fun w => F fun u => if h : p u then w ⟨u, h⟩ else 0, ?_, fun x => hr _ _ fun u hu => by simp [hu]⟩
  obtain ⟨hm, K, hK⟩ := hF
  refine ⟨hm.comp (measurable_pi_iff.2 fun u => ?_), K, fun x => hK _⟩
  by_cases h : p u
  · simp only [h, dite_true]
    exact measurable_pi_apply _
  · simp only [h, dite_false]
    exact measurable_const

theorem gE_indep' (p : I → Prop) (S : Matrix I I ℝ) (hS : S.PosDef) (h1 : ∀ u v, p u → ¬ p v → S u v = 0) (h2 : ∀ u v, ¬ p u → p v → S u v = 0)
    (F G : (I → ℝ) → ℂ) (hF : F ∈ BM I) (hG : G ∈ BM I) (hFr : Rds p F) (hGr : Rds (fun u => ¬ p u) G) :
    gE S (fun x => F x * G x) = gE S F * gE S G := by
  obtain ⟨f, hf, hf'⟩ := rds_fac p F hFr hF
  obtain ⟨g, hg, hg'⟩ := rds_fac _ G hGr hG
  rw [show F = fun x => f fun u => x u from funext hf', show G = fun x => g fun u => x u from funext hg']
  exact gE_indep p S hS h1 h2 f hf g hg

theorem gE_congr' (p : I → Prop) (S S' : Matrix I I ℝ) (hS : S.PosDef) (hS' : S'.PosDef) (h : ∀ u v, p u → p v → S u v = S' u v)
    (F : (I → ℝ) → ℂ) (hF : F ∈ BM I) (hFr : Rds p F) : gE S F = gE S' F := by
  obtain ⟨f, hf, hf'⟩ := rds_fac p F hFr hF
  rw [show F = fun x => f fun u => x u from funext hf']
  exact gE_congr (Subtype.val : {u // p u} → I) Subtype.val_injective S S' hS hS' f hf fun a b => h _ _ a.2 b.2

/-- the pairs inside `B` -/
def mask (B : Finset (Fin n)) (t : Pair n → ℝ) : Pair n → ℝ := fun e => if e.1 ⊆ B then t e else 0

theorem mask_box (B : Finset (Fin n)) (t : Pair n → ℝ) (ht : t ∈ PRF1P.BKAR.boxP1AS3 n) : mask B t ∈ PRF1P.BKAR.boxP1AS3 n := by
  intro e _
  unfold mask
  split_ifs
  · exact ht e (Set.mem_univ e)
  · constructor <;> norm_num

/-- the family of functions of the pair variables -/
def fam (own : I → Fin n) (C : Matrix I I ℝ) (φ : Fin n → (I → ℝ) → ℂ) (B : Finset (Fin n)) (t : Pair n → ℝ) : ℂ :=
  gE (Mr own C (mask B t)) fun x => ∏ i ∈ B, φ i x

theorem fam_univ (φ : Fin n → (I → ℝ) → ℂ) : fam own C φ univ = fun t => gE (Mr own C t) fun x => ∏ i, φ i x := by
  funext t
  unfold fam
  congr 2
  funext e
  simp [mask]

theorem prod_BM (φ : Fin n → (I → ℝ) → ℂ) (h : ∀ i, φ i ∈ BM I) (B : Finset (Fin n)) : (fun x => ∏ i ∈ B, φ i x) ∈ BM I := bm_prod φ h B

theorem prod_rds (φ : Fin n → (I → ℝ) → ℂ) (h : ∀ i, Rds (fun u => own u = i) (φ i)) (B : Finset (Fin n)) (p : I → Prop) (hp : ∀ u, own u ∈ B → p u) :
    Rds p fun x => ∏ i ∈ B, φ i x := by
  intro x x' hx
  exact Finset.prod_congr rfl fun i hi => h i x x' fun u hu => hx u (hp u (by rw [hu]; exact hi))

theorem fam_smooth (hD : Dat own C ρ κ c c₂) (hρ : ∀ e, 3 / 2 ≤ ρ e) (φ : Fin n → (I → ℝ) → ℂ) (h : ∀ i, φ i ∈ BM I) (B : Finset (Fin n)) (k : ℕ) :
    ContDiffOn ℝ k (fam own C φ B) (PRF1P.BKAR.boxP1AS3 n) := by
  have hm : ContDiff ℝ k (mask (n := n) B) := by
    refine contDiff_pi.2 fun e => ?_
    unfold mask
    split_ifs
    · exact contDiff_apply ℝ ℝ e
    · exact contDiff_const
  exact (smooth hD hρ _ (prod_BM φ h B) k).comp hm.contDiffOn fun t ht => mask_box B t ht

theorem fam_reads (φ : Fin n → (I → ℝ) → ℂ) (B : Finset (Fin n)) : PRF1P.BKAR.readsP1AS3 B (fam own C φ B) := by
  intro y y' h
  unfold fam
  congr 2
  funext e
  unfold mask
  split_ifs with he
  · exact h e he
  · rfl

theorem pr_sub {i j : Fin n} (h : i ≠ j) (B : Finset (Fin n)) : (pr i j h).1 ⊆ B ↔ i ∈ B ∧ j ∈ B := by
  show ({i, j} : Finset (Fin n)) ⊆ B ↔ _
  rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]

theorem fam_fac (hD : Dat own C ρ κ c c₂) (hρ : ∀ e, 3 / 2 ≤ ρ e) (φ : Fin n → (I → ℝ) → ℂ) (h : ∀ i, φ i ∈ BM I)
    (hr : ∀ i, Rds (fun u => own u = i) (φ i)) (B A : Finset (Fin n)) (hAB : A ⊆ B) (y : Pair n → ℝ) (hy : y ∈ PRF1P.BKAR.boxP1AS3 n)
    (h0 : ∀ e : Pair n, (e.1 ∩ A).Nonempty → (e.1 \ A).Nonempty → y e = 0) :
    fam own C φ B y = fam own C φ A y * fam own C φ (B \ A) y := by
  have hbox : ∀ t ∈ PRF1P.BKAR.boxP1AS3 n, ∀ e, |t e| ≤ ρ e := by
    intro t ht e
    have h := ht e (Set.mem_univ e)
    exact (abs_le.2 ⟨by linarith [h.1], h.2.le⟩).trans (hρ e)
  have hpd : ∀ B' : Finset (Fin n), (Mr own C (mask B' y)).PosDef := fun B' => Mr_pd hD _ (hbox _ (mask_box B' y hy))
  have hz : ∀ u v, own u ∈ A → own v ∉ A → Mr own C (mask B y) u v = 0 := by
    intro u v hu hv
    have hne : own u ≠ own v := fun he => hv (he ▸ hu)
    unfold Mr cf
    rw [dif_pos hne]
    have h1 : mask B y (pr (own u) (own v) hne) = 0 := by
      unfold mask
      split_ifs
      · refine h0 _ ⟨own u, Finset.mem_inter.2 ⟨?_, hu⟩⟩ ⟨own v, Finset.mem_sdiff.2 ⟨?_, hv⟩⟩
        · show own u ∈ ({own u, own v} : Finset (Fin n)); simp
        · show own v ∈ ({own u, own v} : Finset (Fin n)); simp
      · rfl
    rw [h1, zero_mul]
  have hagr : ∀ B' ⊆ B, ∀ u v, own u ∈ B' → own v ∈ B' → Mr own C (mask B y) u v = Mr own C (mask B' y) u v := by
    intro B' hB' u v hu hv
    unfold Mr cf
    by_cases hne : own u = own v
    · simp [hne]
    · rw [dif_pos hne, dif_pos hne]
      unfold mask
      rw [if_pos ((pr_sub hne B).2 ⟨hB' hu, hB' hv⟩), if_pos ((pr_sub hne B').2 ⟨hu, hv⟩)]
  unfold fam
  have h1 : (fun x : I → ℝ => ∏ i ∈ B, φ i x) = fun x => (∏ i ∈ A, φ i x) * ∏ i ∈ B \ A, φ i x := by
    funext x
    rw [mul_comm, Finset.prod_sdiff hAB]
  rw [h1, gE_indep' (fun u => own u ∈ A) _ (hpd B) hz (fun u v hu hv => by
      rw [show Mr own C (mask B y) u v = Mr own C (mask B y) v u from (congrFun (congrFun (Mr_symm hD (mask B y)) v) u)]
      exact hz v u hv hu) _ _ (prod_BM φ h A) (prod_BM φ h (B \ A)) (prod_rds φ hr A _ fun u hu => hu)
    (prod_rds φ hr (B \ A) _ fun u hu => (Finset.mem_sdiff.1 hu).2)]
  congr 1
  · exact gE_congr' (fun u => own u ∈ A) _ _ (hpd B) (hpd A) (hagr A hAB) _ (prod_BM φ h A) (prod_rds φ hr A _ fun u hu => hu)
  · exact gE_congr' (fun u => own u ∈ B \ A) _ _ (hpd B) (hpd (B \ A)) (hagr (B \ A) Finset.sdiff_subset) _ (prod_BM φ h (B \ A))
      (prod_rds φ hr (B \ A) _ fun u hu => hu)

/-- the expectation of a product under a covariance without entries between the blocks -/
theorem gE_prod (S : Matrix I I ℝ) (hS : S.PosDef) (h0 : ∀ u v, own u ≠ own v → S u v = 0) (φ : Fin n → (I → ℝ) → ℂ) (h : ∀ i, φ i ∈ BM I)
    (hr : ∀ i, Rds (fun u => own u = i) (φ i)) (B : Finset (Fin n)) : gE S (fun x => ∏ i ∈ B, φ i x) = ∏ i ∈ B, gE S (φ i) := by
  induction B using Finset.induction_on with
  | empty => simpa using gE_one S hS
  | insert i B hi ih =>
    rw [Finset.prod_insert hi, ← ih]
    have h1 : (fun x : I → ℝ => ∏ j ∈ insert i B, φ j x) = fun x => φ i x * ∏ j ∈ B, φ j x := by
      funext x
      rw [Finset.prod_insert hi]
    rw [h1]
    refine gE_indep' (fun u => own u = i) S hS (fun u v hu hv => h0 u v fun he => hv (he ▸ hu)) (fun u v hu hv => h0 u v fun he => hu (he ▸ hv))
      _ _ (h i) (prod_BM φ h B) (hr i) (prod_rds φ hr B _ fun u hu he => hi (he ▸ hu))

end

end TrP
end PaperLean

namespace PaperLean
namespace TrP

noncomputable section

open PRF1P.BKAR (Pair)

/-- the sum over shells -/
def Ssh (t : ℝ) : ℝ := ∑' r : ℕ, (2 * (r : ℝ) + 1) ^ 3 * Real.exp (-t * r)

theorem Ssh_summable {t : ℝ} (ht : 0 < t) : Summable fun r : ℕ => (2 * (r : ℝ) + 1) ^ 3 * Real.exp (-t * r) := by
  have h := fun k : ℕ => Real.summable_pow_mul_exp_neg_nat_mul k ht
  refine ((((h 3).mul_left 8).add ((h 2).mul_left 12)).add (((h 1).mul_left 6).add (h 0))).congr fun r => ?_
  ring

theorem Ssh_nonneg (t : ℝ) : 0 ≤ Ssh t := tsum_nonneg fun r => by positivity

theorem shell {Q : Type} [Fintype Q] {d : Q → Q → ℕ} (hQ : Cubes Q d) {t : ℝ} (ht : 0 < t) (q₀ : Q) :
    ∑ q, Real.exp (-t * (d q₀ q : ℝ)) ≤ Ssh t := by
  let N := univ.image (d q₀)
  rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := N) (g := d q₀) fun q _ => Finset.mem_image_of_mem _ (Finset.mem_univ q)]
  refine le_trans (Finset.sum_le_sum fun r _ => ?_) ((Ssh_summable ht).sum_le_tsum N fun r _ => by positivity)
  have h1 : ∑ q ∈ univ.filter (fun q => d q₀ q = r), Real.exp (-t * (d q₀ q : ℝ)) = ((univ.filter fun q => d q₀ q = r).card : ℝ) * Real.exp (-t * r) := by
    rw [← nsmul_eq_mul]
    refine Finset.sum_eq_card_nsmul fun q hq => ?_
    rw [(Finset.mem_filter.1 hq).2]
  rw [h1]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  have h2 : (univ.filter fun q => d q₀ q = r).card ≤ (2 * r + 1) ^ 3 :=
    (Finset.card_le_card (Finset.monotone_filter_right _ fun q _ (hq : d q₀ q = r) => hq.le)).trans (hQ.ball q₀ r)
  exact_mod_cast h2

theorem labels {Q L : Type} [Fintype Q] [Fintype L] {d : Q → Q → ℕ} (hQ : Cubes Q d) {cb : L → Q} {n₀ : ℕ}
    (hn₀ : ∀ q, (univ.filter fun u => cb u = q).card ≤ n₀) {t : ℝ} (ht : 0 < t) (q₀ : Q) :
    ∑ l, Real.exp (-t * (d q₀ (cb l) : ℝ)) ≤ n₀ * Ssh t := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := cb) fun l _ => Finset.mem_univ _]
  refine le_trans (Finset.sum_le_sum (g := fun q => (n₀ : ℝ) * Real.exp (-t * (d q₀ q : ℝ))) fun q _ => ?_) ?_
  · have h1 : ∑ l ∈ univ.filter (fun l => cb l = q), Real.exp (-t * (d q₀ (cb l) : ℝ)) = ((univ.filter fun l => cb l = q).card : ℝ) * Real.exp (-t * (d q₀ q : ℝ)) := by
      rw [← nsmul_eq_mul]
      refine Finset.sum_eq_card_nsmul fun l hl => ?_
      rw [(Finset.mem_filter.1 hl).2]
    rw [h1]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn₀ q) (Real.exp_pos _).le
  · rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (shell hQ ht q₀) (Nat.cast_nonneg _)

variable {n : ℕ} {I : Type} [Fintype I]

/-- the quadratic form of a principal submatrix -/
theorem quad_ext {L : Type} [Fintype L] (C : Matrix L L ℝ) (ψ : I → L) (hψ : Function.Injective ψ) (y : I → ℝ) :
    ∃ y' : L → ℝ, y' ⬝ᵥ y' = y ⬝ᵥ y ∧ y' ⬝ᵥ (C *ᵥ y') = y ⬝ᵥ ((C.submatrix ψ ψ) *ᵥ y) := by
  let y' : L → ℝ := fun l => ∑ u, if ψ u = l then y u else 0
  have h1 : ∀ u, y' (ψ u) = y u := by
    intro u
    show (∑ v, if ψ v = ψ u then y v else 0) = y u
    simp [hψ.eq_iff]
  have h2 : ∀ f : L → ℝ, ∑ l, f l * y' l = ∑ u, f (ψ u) * y u := by
    intro f
    simp only [y', Finset.mul_sum]
    rw [Finset.sum_comm]
    simp
  refine ⟨y', ?_, ?_⟩
  · unfold dotProduct
    rw [h2]
    simp only [h1]
  · unfold dotProduct
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, h2]
    rw [← Finset.sum_congr rfl fun l _ => mul_comm (∑ v, C l (ψ v) * y v) (y' l), h2]
    exact Finset.sum_congr rfl fun u _ => mul_comm _ _

/-- the quadratic form of the block diagonal part -/
theorem quad_blocks (own : I → Fin n) (C : Matrix I I ℝ) (y : I → ℝ) :
    y ⬝ᵥ (Mr own C 0 *ᵥ y) = ∑ i, (fun u => if own u = i then y u else 0) ⬝ᵥ (C *ᵥ fun u => if own u = i then y u else 0) ∧
    y ⬝ᵥ y = ∑ i, (fun u => if own u = i then y u else 0) ⬝ᵥ fun u => if own u = i then y u else 0 := by
  constructor
  · simp only [Matrix.mulVec, dotProduct]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_eq_single (own u) (fun i _ hi => by rw [if_neg (Ne.symm hi), zero_mul]) (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]
    congr 1
    refine Finset.sum_congr rfl fun v _ => ?_
    unfold Mr cf
    by_cases h : own u = own v
    · simp [h]
    · simp [h, Ne.symm h]
  · simp only [dotProduct]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_eq_single (own u) (fun i _ hi => by rw [if_neg (Ne.symm hi), zero_mul]) (fun h => absurd (Finset.mem_univ _) h), if_pos rfl]

theorem mkDat {Q L : Type} [Fintype Q] [Fintype L] {d : Q → Q → ℕ} (hQ : Cubes Q d) {cb : L → Q} {n₀ : ℕ}
    (hn₀ : ∀ q, (univ.filter fun u => cb u = q).card ≤ n₀) {C : Matrix L L ℝ} {c₁ c₂ K ν : ℝ} (hC : CovClass d cb C c₁ c₂ K ν)
    (hc₁ : 0 < c₁) (hK : 0 ≤ K) (hν : 0 < ν) (ψ : I → L) (hψ : Function.Injective ψ) (own : I → Fin n) {κ κ₂ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1 / 2) (hκ₂ : 0 < κ₂)
    (D : ℕ) (mP : Pair n → ℕ) (hm : ∀ u v (h : own u ≠ own v), D ≤ mP (pr _ _ h) ∧ mP (pr _ _ h) ≤ d (cb (ψ u)) (cb (ψ v)))
    (hZ : K * (3 / 2 * Real.exp (-(ν / 2) * D) + 2 * κ₂) * (n₀ * Ssh (ν / 2)) ≤ κ * c₁) :
    Dat own (C.submatrix ψ ψ) (fun e => 3 / 2 + 2 * (κ₂ * Real.exp (ν / 2 * mP e))) κ c₁ c₂ := by
  have hfl : ∀ y : I → ℝ, c₁ * (y ⬝ᵥ y) ≤ y ⬝ᵥ ((C.submatrix ψ ψ) *ᵥ y) := by
    intro y
    obtain ⟨y', h1, h2⟩ := quad_ext C ψ hψ y
    rw [← h1, ← h2]
    exact hC.floor y'
  have hce : ∀ y : I → ℝ, y ⬝ᵥ ((C.submatrix ψ ψ) *ᵥ y) ≤ c₂ * (y ⬝ᵥ y) := by
    intro y
    obtain ⟨y', h1, h2⟩ := quad_ext C ψ hψ y
    rw [← h1, ← h2]
    exact hC.ceil y'
  refine ⟨fun u v => ?_, hκ, hκ1, hc₁, fun u => ?_, fun y => ?_, fun y => ?_⟩
  · exact congrFun (congrFun hC.symm (ψ v)) (ψ u)
  · set a := K * (3 / 2 * Real.exp (-(ν / 2) * D) + 2 * κ₂) with ha
    have ha0 : 0 ≤ a := by positivity
    have hν2 : 0 < ν / 2 := by positivity
    calc _ ≤ ∑ v, a * Real.exp (-(ν / 2) * (d (cb (ψ u)) (cb (ψ v)) : ℝ)) := by
          refine Finset.sum_le_sum fun v _ => ?_
          unfold co
          by_cases h : own u = own v
          · simp only [ne_eq, h, not_true_eq_false, dite_false, abs_zero, zero_mul]
            positivity
          · obtain ⟨h1, h2⟩ := hm u v h
            simp only [ne_eq, h, not_false_eq_true, dite_true, Matrix.submatrix_apply]
            rw [abs_of_nonneg (by positivity)]
            set dd : ℝ := (d (cb (ψ u)) (cb (ψ v)) : ℝ) with hdd
            have h1' : (D : ℝ) ≤ mP (pr _ _ h) := by exact_mod_cast h1
            have h2' : (mP (pr _ _ h) : ℝ) ≤ dd := by rw [hdd]; exact_mod_cast h2
            have h3 := hC.decay (ψ u) (ψ v)
            rw [← hdd] at h3
            set E := Real.exp (-(ν / 2) * dd) with hE
            set X := Real.exp (ν / 2 * (mP (pr _ _ h) : ℝ)) with hX
            have hE0 : 0 < E := Real.exp_pos _
            have hX0 : 0 < X := Real.exp_pos _
            have e1 : Real.exp (-ν * dd) = E * E := by rw [hE, ← Real.exp_add]; congr 1; ring
            have e2 : E ≤ Real.exp (-(ν / 2) * D) := Real.exp_le_exp.2 (by nlinarith)
            have e3 : X * E ≤ 1 := by
              rw [hX, hE, ← Real.exp_add]
              exact Real.exp_le_one_iff.2 (by nlinarith)
            rw [e1] at h3
            calc (3 / 2 + 2 * (κ₂ * X)) * |C (ψ u) (ψ v)| ≤ (3 / 2 + 2 * (κ₂ * X)) * (K * (E * E)) := mul_le_mul_of_nonneg_left h3 (by positivity)
              _ = K * E * (3 / 2 * E + 2 * κ₂ * (X * E)) := by ring
              _ ≤ K * E * (3 / 2 * Real.exp (-(ν / 2) * D) + 2 * κ₂ * 1) := by
                  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
                  · linarith
                  · exact mul_le_mul_of_nonneg_left e3 (by positivity)
              _ = a * E := by rw [ha]; ring
      _ = a * ∑ v, Real.exp (-(ν / 2) * (d (cb (ψ u)) (cb (ψ v)) : ℝ)) := (Finset.mul_sum _ _ _).symm
      _ ≤ a * (n₀ * Ssh (ν / 2)) := by
          refine mul_le_mul_of_nonneg_left (le_trans ?_ (labels hQ hn₀ hν2 (cb (ψ u)))) ha0
          rw [← Finset.sum_image (s := univ) (g := ψ) (f := fun l => Real.exp (-(ν / 2) * (d (cb (ψ u)) (cb l) : ℝ))) fun x _ y _ h => hψ h]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => (Real.exp_pos _).le
      _ ≤ κ * c₁ := hZ
  · obtain ⟨h1, h2⟩ := quad_blocks own (C.submatrix ψ ψ) y
    rw [h1, h2, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => hfl _
  · obtain ⟨h1, h2⟩ := quad_blocks own (C.submatrix ψ ψ) y
    rw [h1, h2, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => hce _

/-- the choice of the numbers -/
theorem choice (c₁ K ν κ : ℝ) (n₀ : ℕ) (hc₁ : 0 < c₁) (hK : 0 ≤ K) (hν : 0 < ν) (hκ : 0 < κ) : ∃ (D : ℕ) (κ₂ : ℝ), 0 < κ₂ ∧
    K * (3 / 2 * Real.exp (-(ν / 2) * D) + 2 * κ₂) * (n₀ * Ssh (ν / 2)) ≤ κ * c₁ := by
  set Z := K * (n₀ * Ssh (ν / 2)) with hZ
  have hZ0 : 0 ≤ Z := mul_nonneg hK (mul_nonneg (Nat.cast_nonneg _) (Ssh_nonneg _))
  set ε := κ * c₁ / (4 * (Z + 1)) with hε
  have hε0 : 0 < ε := by positivity
  obtain ⟨D, hD⟩ := exists_nat_gt (-(Real.log ε) / (ν / 2))
  have h1 : Real.exp (-(ν / 2) * D) ≤ ε := by
    rw [← Real.le_log_iff_exp_le hε0]
    rw [div_lt_iff₀ (by positivity)] at hD
    linarith
  refine ⟨D, ε, hε0, ?_⟩
  calc _ = Z * (3 / 2 * Real.exp (-(ν / 2) * D) + 2 * ε) := by rw [hZ]; ring
    _ ≤ Z * (4 * ε) := mul_le_mul_of_nonneg_left (by linarith) hZ0
    _ = κ * c₁ * (Z / (Z + 1)) := by rw [hε]; field_simp
    _ ≤ κ * c₁ * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).2 (by linarith)) (by positivity)
    _ = κ * c₁ := mul_one _

end

end TrP
end PaperLean

namespace PaperLean
namespace TrP

noncomputable section

open PRF1P.BKAR (Pair)

variable {L : Type} [Fintype L] {n : ℕ}

/-- the labels of all the sets -/
abbrev Lab (W : Fin n → Finset L) : Type := (i : Fin n) × (W i)

def psi (W : Fin n → Finset L) (u : Lab W) : L := u.2.1

/-- the function `φ i` as a function of the labels of all the sets -/
def lift (W : Fin n → Finset L) (φ : Fin n → (L → ℝ) → ℂ) (i : Fin n) (x : Lab W → ℝ) : ℂ := φ i (PRF1P.ext (W i) fun u => x ⟨i, u⟩)

theorem ext_meas (W : Finset L) : Measurable (PRF1P.ext W) := by
  refine measurable_pi_iff.2 fun u => ?_
  unfold PRF1P.ext
  by_cases h : u ∈ W
  · simp only [h, dite_true]
    exact measurable_pi_apply _
  · simp only [h, dite_false]
    exact measurable_const

theorem lift_BM (W : Fin n → Finset L) (φ : Fin n → (L → ℝ) → ℂ) (h : ∀ i, φ i ∈ BM L) (i : Fin n) : lift W φ i ∈ BM (Lab W) := by
  obtain ⟨hm, K, hK⟩ := h i
  refine ⟨hm.comp ((ext_meas (W i)).comp ?_), K, fun x => hK _⟩
  exact measurable_pi_iff.2 fun u => measurable_pi_apply _

theorem lift_rds (W : Fin n → Finset L) (φ : Fin n → (L → ℝ) → ℂ) (i : Fin n) : Rds (fun u : Lab W => u.1 = i) (lift W φ i) := by
  intro x x' h
  unfold lift
  congr 2
  funext u
  exact h ⟨i, u⟩ rfl

theorem lift_eq (W : Fin n → Finset L) (φ : Fin n → (L → ℝ) → ℂ) (h : ∀ i, ReadsL (W i) (φ i)) (i : Fin n) (y : L → ℝ) :
    φ i y = lift W φ i fun u => y (psi W u) := by
  refine h i _ _ fun u hu => ?_
  simp [PRF1P.ext, hu, psi]

/-- the mass of one function -/
theorem mass_one (W : Fin n → Finset L) (φ : Fin n → (L → ℝ) → ℂ) (hφ : ∀ i, φ i ∈ BM L) (C : Matrix L L ℝ) (lam : ℝ)
    (hS : (lam • Mr (Sigma.fst : Lab W → Fin n) (C.submatrix (psi W) (psi W)) 0).PosDef) (i : Fin n) :
    gE (lam • Mr (Sigma.fst : Lab W → Fin n) (C.submatrix (psi W) (psi W)) 0) (fun x => ((‖lift W φ i x‖ : ℝ) : ℂ)) =
      ((gMass C (W i) lam fun y => ‖φ i y‖ : ℝ) : ℂ) := by
  obtain ⟨hm, K, hK⟩ := hφ i
  have h := gE_marg (fun u : W i => (⟨i, u⟩ : Lab W)) (fun u v h => eq_of_heq (Sigma.mk.inj h).2) _ hS
    (fun w => ((‖φ i (PRF1P.ext (W i) w)‖ : ℝ) : ℂ)) ⟨Complex.measurable_ofReal.comp (hm.comp (ext_meas (W i))).norm, K, fun x => by
      rw [Complex.norm_real, norm_norm]; exact hK _⟩
  have hmat : (lam • Mr (Sigma.fst : Lab W → Fin n) (C.submatrix (psi W) (psi W)) 0).submatrix (fun u : W i => (⟨i, u⟩ : Lab W)) (fun u : W i => (⟨i, u⟩ : Lab W)) =
      lam • C.submatrix (Subtype.val : W i → L) (Subtype.val : W i → L) := by
    ext u v
    simp [Mr, cf, psi]
  rw [hmat] at h
  refine h.trans ?_
  unfold gE gMass
  rw [← integral_complex_ofReal]
  congr 1
  funext w
  rw [Complex.ofReal_mul]
  congr 2
  exact pdens_inst _ _ _ _

/-- the real Gaussian integral -/
def gI {I : Type} [Fintype I] (S : Matrix I I ℝ) (F : (I → ℝ) → ℝ) : ℝ := ∫ x : I → ℝ, PRF1P.pdens S x * F x

/-- the mass of all the functions -/
theorem mass_all (W : Fin n → Finset L) (φ : Fin n → (L → ℝ) → ℂ) (hφ : ∀ i, φ i ∈ BM L) (C : Matrix L L ℝ) (lam : ℝ)
    (hS : (lam • Mr (Sigma.fst : Lab W → Fin n) (C.submatrix (psi W) (psi W)) 0).PosDef) :
    (2 : ℝ) ^ Fintype.card (Lab W) * gI (lam • Mr (Sigma.fst : Lab W → Fin n) (C.submatrix (psi W) (psi W)) 0) (fun x => ‖∏ i, lift W φ i x‖) =
      ∏ i, (2 : ℝ) ^ (W i).card * gMass C (W i) lam fun y => ‖φ i y‖ := by
  have hlB := lift_BM W φ hφ
  have hlr := lift_rds W φ
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  congr 1
  · congr 1
    simp [Fintype.card_sigma]
  · set S := lam • Mr (Sigma.fst : Lab W → Fin n) (C.submatrix (psi W) (psi W)) 0 with hSd
    have h1 : ((gI S (fun x => ‖∏ i, lift W φ i x‖) : ℝ) : ℂ) = gE S fun x => ∏ i, ((‖lift W φ i x‖ : ℝ) : ℂ) := by
      unfold gE gI
      rw [← integral_complex_ofReal]
      congr 1
      funext x
      dsimp only
      rw [norm_prod, Complex.ofReal_mul, Complex.ofReal_prod]
    have h2 := gE_prod (own := (Sigma.fst : Lab W → Fin n)) S hS (fun u v huv => by
        rw [hSd, Matrix.smul_apply]
        unfold Mr cf
        rw [dif_pos huv]
        simp) (fun i x => ((‖lift W φ i x‖ : ℝ) : ℂ)) (fun i => by
        obtain ⟨hm1, K1, hK1⟩ := hlB i
        exact ⟨Complex.measurable_ofReal.comp hm1.norm, K1, fun x => by rw [Complex.norm_real, norm_norm]; exact hK1 x⟩)
      (fun i x x' h => by
        show ((‖lift W φ i x‖ : ℝ) : ℂ) = ((‖lift W φ i x'‖ : ℝ) : ℂ)
        rw [hlr i x x' h]) univ
    rw [h2, Finset.prod_congr rfl fun i _ => mass_one W φ hφ C lam hS i, ← Complex.ofReal_prod] at h1
    exact Complex.ofReal_injective h1

/-- the bound for an abstract labelled family -/
theorem bound_abs {I : Type} [Fintype I] {own : I → Fin n} {C0 : Matrix I I ℝ} {κ c c₂ η : ℝ} {R : Pair n → ℝ} (hn : 1 ≤ n)
    (hD : Dat own C0 (fun e => 3 / 2 + 2 * R e) κ c c₂) (hR0 : ∀ e, 0 < R e) (hη : 2 * κ ≤ η) (hη1 : η ≤ 1) (hC0 : C0.PosDef)
    (φ : Fin n → (I → ℝ) → ℂ) (hφ : ∀ i, φ i ∈ BM I) (hr : ∀ i, Rds (fun u => own u = i) (φ i)) (m : Finset (Fin n) → ℂ) (hm0 : m ∅ = 1)
    (hm : ∀ B, m B = gE C0 fun x => ∏ i ∈ B, φ i x) (w : Fin n → Fin n → ℝ) (hw : ∀ i j, 0 ≤ w i j) (hwR : ∀ i j (h : i < j), (R (pr i j h.ne))⁻¹ = w i j) :
    ‖PolymerGas.cumOf m univ‖ ≤ (2 ^ Fintype.card I * gI ((1 + η) • Mr own C0 0) (fun x => ‖∏ i, φ i x‖)) * RecB.GenP1663.BprimeT.treeSum w := by
  have hρ : ∀ e, (3 : ℝ) / 2 ≤ 3 / 2 + 2 * R e := fun e => by linarith [hR0 e]
  have hpd0 : (Mr own C0 0).PosDef := Mr_pd hD 0 fun e => by
    simp only [Pi.zero_apply, abs_zero]
    linarith [hR0 e]
  have hSpd : ((1 + η) • Mr own C0 0).PosDef := hpd0.smul (by linarith [hD.κ0])
  have hM0 : 0 ≤ (2 : ℝ) ^ Fintype.card I * gI ((1 + η) • Mr own C0 0) (fun x => ‖∏ i, φ i x‖) := by
    refine mul_nonneg (by positivity) (integral_nonneg fun x => mul_nonneg ?_ (norm_nonneg _))
    unfold PRF1P.pdens
    exact mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg hSpd.det_pos.le _)) (Real.exp_pos _).le
  refine cum_le hn (fam own C0 φ) _ hm0 ?_ (fun B => fam_smooth hD hρ _ hφ B n) (fun B => fam_reads _ B)
    (fun B A hAB _ _ y hy h0 => fam_fac hD hρ _ hφ hr B A hAB y hy h0) w hw (fun e => (R e)⁻¹) hwR _ hM0 ?_
  · intro B _
    rw [hm B]
    unfold fam
    refine gE_congr' (fun u => own u ∈ B) _ _ hC0 (Mr_pd hD _ fun e => ?_) (fun u v hu hv => ?_) _ (prod_BM _ hφ B) (prod_rds _ hr B _ fun u hu => hu)
    · unfold mask
      split_ifs
      · simp only [Pi.one_apply, abs_one]; linarith [hR0 e]
      · simp only [abs_zero]; linarith [hR0 e]
    · unfold Mr cf
      by_cases hne : own u = own v
      · simp [hne]
      · rw [dif_pos hne]
        unfold mask
        rw [if_pos ((pr_sub hne B).2 ⟨hu, hv⟩)]
        simp
  · intro l hl x hx
    rw [fam_univ]
    exact cauchy hD hη hη1 R hR0 (fun e => by linarith) _ (prod_BM _ hφ univ) l hl x hx

end

end TrP

open TrP in
theorem truncBound : TruncBound := by
  intro c₁ c₂ K ν η n₀ hc₁ _ hK hν hη hη1
  obtain ⟨D, κ₂, hκ₂, hZ⟩ := choice c₁ K ν (η / 2) n₀ hc₁ hK hν (by positivity)
  refine ⟨D, κ₂⁻¹, inv_pos.2 hκ₂, ?_⟩
  intro Q L _ _ d cb C hQ hn₀ hC n hn W m φ _ hm hφ
  have hCpd : C.PosDef := pd_of_floor hC.symm hc₁ hC.floor
  have hBM : ∀ i, φ i ∈ BM L := fun i => ⟨(hφ i).2.1, (hφ i).2.2⟩
  have hrd : ∀ i, ReadsL (W i) (φ i) := fun i => (hφ i).1
  -- the labels are disjoint
  have hψ : Function.Injective (psi W) := by
    rintro ⟨i, u⟩ ⟨j, v⟩ h
    have huv : u.1 = v.1 := h
    by_cases hij : i = j
    · subst hij
      exact congrArg _ (Subtype.ext huv)
    · exfalso
      obtain ⟨h1, _, h3⟩ := hm i j hij
      have h4 := h3 u.1 u.2 v.1 v.2
      rw [huv, hQ.self] at h4
      omega
  -- the distance of a pair
  choose a b hab he using fun e : PRF1P.BKAR.Pair n => pair_lt e
  let mP : PRF1P.BKAR.Pair n → ℕ := fun e => m (a e) (b e)
  have hmPlt : ∀ i j (h : i < j), mP (pr i j h.ne) = m i j := by
    intro i j h
    obtain ⟨h1, h2⟩ := pr_inj h (hab _) (he (pr i j h.ne))
    show m (a (pr i j h.ne)) (b (pr i j h.ne)) = m i j
    rw [← h1, ← h2]
  have hmP : ∀ i j (h : i ≠ j), mP (pr i j h) = m i j := by
    intro i j h
    rcases lt_or_gt_of_ne h with h' | h'
    · exact hmPlt i j h'
    · rw [pr_symm, (hm i j h).2.1]
      exact hmPlt j i h'
  set R : PRF1P.BKAR.Pair n → ℝ := fun e => κ₂ * Real.exp (ν / 2 * mP e) with hR
  have hR0 : ∀ e, 0 < R e := fun e => mul_pos hκ₂ (Real.exp_pos _)
  have hD : Dat (Sigma.fst : Lab W → Fin n) (C.submatrix (psi W) (psi W)) (fun e => 3 / 2 + 2 * R e) (η / 2) c₁ c₂ :=
    mkDat hQ hn₀ hC hc₁ hK hν (psi W) hψ _ (by positivity) (by linarith) hκ₂ D mP (fun u v h => by
      rw [hmP]
      obtain ⟨h1, _, h3⟩ := hm _ _ h
      exact ⟨h1.le, h3 _ u.2.2 _ v.2.2⟩) hZ
  have hSpd : ((1 + η) • Mr (Sigma.fst : Lab W → Fin n) (C.submatrix (psi W) (psi W)) 0).PosDef := by
    refine (Mr_pd hD 0 fun e => ?_).smul (by linarith)
    simp only [Pi.zero_apply, abs_zero]
    linarith [hR0 e]
  rw [← mass_all W φ hBM C (1 + η) hSpd]
  refine bound_abs hn hD hR0 (by linarith) hη1 (hCpd.submatrix hψ) (lift W φ) (lift_BM W φ hBM) (lift_rds W φ)
    (fun B : Finset (Fin n) => gE C fun y => ∏ i ∈ B, φ i y) ?_ (fun B => ?_) (fun i j => κ₂⁻¹ * Real.exp (-(ν / 2) * (m i j : ℝ)))
    (fun i j => by positivity) fun i j h => ?_
  · simpa using gE_one C hCpd
  · have h1 : (fun y : L → ℝ => ∏ i ∈ B, φ i y) = fun y => (fun x => ∏ i ∈ B, lift W φ i x) fun u => y (psi W u) := by
      funext y
      exact Finset.prod_congr rfl fun i _ => lift_eq W φ hrd i y
    rw [h1]
    exact gE_marg (psi W) hψ C hCpd _ (prod_BM _ (lift_BM W φ hBM) B)
  · simp only [hR, hmPlt i j h, mul_inv, ← Real.exp_neg]
    congr 2
    ring

end PaperLean

#print axioms PaperLean.truncBound
#print axioms PaperLean.truncLinear
