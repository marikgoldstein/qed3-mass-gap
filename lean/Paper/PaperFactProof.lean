import PaperOnen
import PaperGeoProof
import PaperTayRProof
import PaperAdmProof
import PaperUnrProof
import PaperSchProof
import PaperCenProof

/-!
# The factor of a joint structure is the product of the factors of its components: proofs of `FactS` and `FactU` (module `PaperOnen`)

`FsP.Theta_fam` : for sets of a joint structure that are the disjoint unions of those of its components (`FsP.Fam1`) the factor `Theta` is the product of the factors of the components (windows 1 outside their removed sets) times the windows of the cubes outside the removed set.
`FsP.fld_HO`, `FsP.fld_RR` : the fields `fldV` of a family and `fldC` of a component agree at the held (removed) sites of the component and at the bonds with both ends there, for all live labels.
`FsP.Theta_step` : `Theta` at one step for any cutoffs and any factor `W'` that agree on the components (also usable for the first step). `FsP.thS_fam`, `FsP.kC_fam` : the two clauses of `FactS`.
`FsP.small_cdc` : labels at most `Pw` satisfy the conditions of the unit lattice; `FsP.crn_one` : an element of the unit lattice touches the region of one component only.
-/

set_option autoImplicit false

/-! ## Part A: the abstract product formula -/

open Finset
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

namespace FsP

/-- a product over a set that is the disjoint union of a finite family. -/
theorem prod_fam {α ι : Type} (S : Finset ι) {A : Finset α} {a : ι → Finset α} (h : ∀ e, e ∈ A ↔ ∃ c ∈ S, e ∈ a c) (hd : ∀ c ∈ S, ∀ c' ∈ S, c ≠ c' → ∀ e ∈ a c, e ∉ a c')
    {f : α → ℝ} {fc : ι → α → ℝ} (hf : ∀ c ∈ S, ∀ e ∈ a c, f e = fc c e) : ∏ e ∈ A, f e = ∏ c ∈ S, ∏ e ∈ a c, fc c e := by
  have e1 : A = S.biUnion a := by ext e; rw [h, mem_biUnion]
  rw [e1, prod_biUnion fun c hc c' hc' hn => disjoint_left.2 (hd c hc c' hc' hn)]
  exact prod_congr rfl fun c hc => prod_congr rfl fun e he => hf c hc e he

variable {E Q ι : Type} [Fintype E] [LinearOrder E] [Fintype Q]

/-- the sets of a joint structure and of its components, with the removed sets `R c` pairwise disjoint. -/
structure Fam1 (S : Finset ι) (G : Geo E Q) (Gs : ι → Geo E Q) (T : Finset E × Finset E × Finset Q) (t : ι → Finset E × Finset E × Finset Q) : Prop where
  str : G.IsStr T
  strc : ∀ c ∈ S, (Gs c).IsStr (t c)
  nb : ∀ c ∈ S, (Gs c).nb = G.nb
  tch : ∀ c ∈ S, (Gs c).tch = G.tch
  V : ∀ e, e ∈ T.1 ↔ ∃ c ∈ S, e ∈ (t c).1
  L : ∀ e, e ∈ T.2.1 ↔ ∃ c ∈ S, e ∈ (t c).2.1
  D : ∀ q, q ∈ T.2.2 ↔ ∃ c ∈ S, q ∈ (t c).2.2
  rem : ∀ q, q ∈ G.rem' T.1 T.2.1 T.2.2 ↔ ∃ c ∈ S, q ∈ (Gs c).rem' (t c).1 (t c).2.1 (t c).2.2
  tst : ∀ q, q ∈ G.tst T.1 T.2.1 T.2.2 ↔ ∃ c ∈ S, q ∈ (Gs c).tst (t c).1 (t c).2.1 (t c).2.2
  Low : ∀ e, e ∈ G.Low T.1 T.2.1 ↔ ∃ c ∈ S, e ∈ (Gs c).Low (t c).1 (t c).2.1
  dil : ∀ j q, q ∈ G.dil j (G.AA T.1) ↔ ∃ c ∈ S, q ∈ (Gs c).dil j ((Gs c).AA (t c).1)
  EE : ∀ e, e ∈ G.EE ↔ ∀ c ∈ S, e ∈ (Gs c).EE
  meets : ∀ c ∈ S, ∀ e, e ∉ (Gs c).EE → ¬ Disjoint (G.tch e) (Gs c).R0
  disj : ∀ c ∈ S, ∀ c' ∈ S, c ≠ c' → ∀ q ∈ (Gs c).rem' (t c).1 (t c).2.1 (t c).2.2, q ∉ (Gs c').rem' (t c').1 (t c').2.1 (t c').2.2

variable {S : Finset ι} {G : Geo E Q} {Gs : ι → Geo E Q} {T : Finset E × Finset E × Finset Q} {t : ι → Finset E × Finset E × Finset Q}

/-- an element that touches cubes of `R c` only does not touch `R c'` only. -/
theorem Fam1.sep (H : Fam1 S G Gs T t) {c c' : ι} (hc : c ∈ S) (hc' : c' ∈ S) (hn : c ≠ c') {e : E} (h1 : G.tch e ⊆ (Gs c).rem' (t c).1 (t c).2.1 (t c).2.2)
    (h2 : G.tch e ⊆ (Gs c').rem' (t c').1 (t c').2.1 (t c').2.2) : False := by
  obtain ⟨q, hq⟩ := G.tch_ne e
  exact H.disj c hc c' hc' hn q (h1 hq) (h2 hq)

/-- the elements that are neither violated nor far. -/
theorem Fam1.near (H : Fam1 S G Gs T t) (e : E) : e ∈ G.EE \ (T.1 ∪ G.Far T.1) ↔ ∃ c ∈ S, e ∈ (Gs c).EE \ ((t c).1 ∪ (Gs c).Far (t c).1) := by
  constructor
  · intro he
    obtain ⟨h1, h2⟩ := mem_sdiff.1 he
    rw [mem_union, not_or] at h2
    have h3 : ¬ Disjoint (G.tch e) (G.dil 8 (G.AA T.1)) := fun h => h2.2 ((ThP.mem_far G _ e).2 ⟨h1, h⟩)
    obtain ⟨q, hq, hq'⟩ := not_disjoint_iff.1 h3
    obtain ⟨c, hc, h4⟩ := (H.dil 8 q).1 hq'
    refine ⟨c, hc, mem_sdiff.2 ⟨(H.EE e).1 h1 c hc, ?_⟩⟩
    rw [mem_union, not_or]
    refine ⟨fun h => h2.1 ((H.V e).2 ⟨c, hc, h⟩), fun h => ?_⟩
    have h5 := ((ThP.mem_far (Gs c) _ e).1 h).2
    rw [H.tch c hc] at h5
    exact disjoint_left.1 h5 hq h4
  · rintro ⟨c, hc, he⟩
    have ht : G.tch e ⊆ (Gs c).rem' (t c).1 (t c).2.1 (t c).2.2 := by
      have := ThP.tchNear_sub (Gs c) (t c).1 (t c).2.1 (t c).2.2 he
      rwa [H.tch c hc] at this
    obtain ⟨h1, h2⟩ := mem_sdiff.1 he
    rw [mem_union, not_or] at h2
    have h3 : ¬ Disjoint ((Gs c).tch e) ((Gs c).dil 8 ((Gs c).AA (t c).1)) := fun h => h2.2 ((ThP.mem_far (Gs c) _ e).2 ⟨h1, h⟩)
    rw [H.tch c hc] at h3
    obtain ⟨q, hq, hq'⟩ := not_disjoint_iff.1 h3
    refine mem_sdiff.2 ⟨(H.EE e).2 fun c' hc' => ?_, ?_⟩
    · by_contra h4
      by_cases hn : c = c'
      · subst hn; exact h4 h1
      · obtain ⟨q', hq1, hq2⟩ := not_disjoint_iff.1 (H.meets c' hc' e h4)
        exact H.disj c hc c' hc' hn q' (ht hq1) (ThP.AA_sub_rem (Gs c') _ _ _ (mem_union_left _ hq2))
    · rw [mem_union, not_or]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · obtain ⟨c', hc', h4⟩ := (H.V e).1 h
        by_cases hn : c = c'
        · subst hn; exact h2.1 h4
        · have h5 := ThP.tchV_sub (Gs c') (t c').1 (t c').2.1 (t c').2.2 h4
          rw [H.tch c' hc'] at h5
          exact H.sep hc hc' hn ht h5
      · exact disjoint_left.1 ((ThP.mem_far G _ e).1 h).2 hq ((H.dil 8 q).2 ⟨c, hc, hq'⟩)

/-- **the factor of a joint structure**: the product of the factors of the components (with windows 1 outside their removed sets), times the windows of the cubes outside the removed set. -/
theorem Theta_fam (H : Fam1 S G Gs T t) (x : Geo.Num E Q) (xc : ι → Geo.Num E Q)
    (hchi : ∀ c ∈ S, ∀ e, G.tch e ⊆ (Gs c).rem' (t c).1 (t c).2.1 (t c).2.2 → x.chi e = (xc c).chi e)
    (hw : ∀ c ∈ S, ∀ q ∈ (Gs c).rem' (t c).1 (t c).2.1 (t c).2.2, x.w T.1 q = (xc c).w (t c).1 q ∧ x.s T.1 q = (xc c).s (t c).1 q)
    (hw1 : ∀ c ∈ S, ∀ q, q ∉ (Gs c).rem' (t c).1 (t c).2.1 (t c).2.2 → (xc c).w (t c).1 q = 1) (hW : x.W' T.1 = ∏ c ∈ S, (xc c).W' (t c).1) :
    G.Theta x T = (∏ c ∈ S, (Gs c).Theta (xc c) (t c)) * ∏ q ∈ univ \ G.rem' T.1 T.2.1 T.2.2, x.w T.1 q := by
  have tV : ∀ c ∈ S, ∀ e ∈ (t c).1, G.tch e ⊆ (Gs c).rem' (t c).1 (t c).2.1 (t c).2.2 := fun c hc e he => by
    have := ThP.tchV_sub (Gs c) (t c).1 (t c).2.1 (t c).2.2 he; rwa [H.tch c hc] at this
  have tN : ∀ c ∈ S, ∀ e ∈ (Gs c).EE \ ((t c).1 ∪ (Gs c).Far (t c).1), G.tch e ⊆ (Gs c).rem' (t c).1 (t c).2.1 (t c).2.2 := fun c hc e he => by
    have := ThP.tchNear_sub (Gs c) (t c).1 (t c).2.1 (t c).2.2 he; rwa [H.tch c hc] at this
  have tL : ∀ c ∈ S, ∀ e ∈ (t c).2.1, G.tch e ⊆ (Gs c).rem' (t c).1 (t c).2.1 (t c).2.2 := fun c hc e he => by
    have := ThP.tchL_sub (Gs c) (t c).1 (t c).2.1 (t c).2.2 he; rwa [H.tch c hc] at this
  have tW : ∀ c ∈ S, ∀ e ∈ (Gs c).Low (t c).1 (t c).2.1, G.tch e ⊆ (Gs c).rem' (t c).1 (t c).2.1 (t c).2.2 := fun c hc e he => by
    have := ThP.tchLow_sub (Gs c) (t c).1 (t c).2.1 (t c).2.2 he; rwa [H.tch c hc] at this
  have sT : ∀ c ∈ S, ∀ q ∈ (Gs c).tst (t c).1 (t c).2.1 (t c).2.2, q ∈ (Gs c).rem' (t c).1 (t c).2.1 (t c).2.2 := fun c _ q hq => ThP.tst_sub_rem (Gs c) _ _ _ hq
  have sD : ∀ c ∈ S, ∀ q ∈ (t c).2.2, q ∈ (Gs c).tst (t c).1 (t c).2.1 (t c).2.2 := fun c hc q hq => (H.strc c hc).2.2.2 hq
  have e1 : ∏ e ∈ T.1, (1 - x.chi e) = ∏ c ∈ S, ∏ e ∈ (t c).1, (1 - (xc c).chi e) :=
    prod_fam S H.V (fun c hc c' hc' hn e he he' => H.sep hc hc' hn (tV c hc e he) (tV c' hc' e he')) fun c hc e he => by rw [hchi c hc e (tV c hc e he)]
  have e2 : ∏ e ∈ G.EE \ (T.1 ∪ G.Far T.1), x.chi e = ∏ c ∈ S, ∏ e ∈ (Gs c).EE \ ((t c).1 ∪ (Gs c).Far (t c).1), (xc c).chi e :=
    prod_fam S H.near (fun c hc c' hc' hn e he he' => H.sep hc hc' hn (tN c hc e he) (tN c' hc' e he')) fun c hc e he => hchi c hc e (tN c hc e he)
  have e3 : ∏ e ∈ T.2.1, -(1 - x.chi e) = ∏ c ∈ S, ∏ e ∈ (t c).2.1, -(1 - (xc c).chi e) :=
    prod_fam S H.L (fun c hc c' hc' hn e he he' => H.sep hc hc' hn (tL c hc e he) (tL c' hc' e he')) fun c hc e he => by rw [hchi c hc e (tL c hc e he)]
  have e4 : ∏ e ∈ G.Low T.1 T.2.1, x.chi e = ∏ c ∈ S, ∏ e ∈ (Gs c).Low (t c).1 (t c).2.1, (xc c).chi e :=
    prod_fam S H.Low (fun c hc c' hc' hn e he he' => H.sep hc hc' hn (tW c hc e he) (tW c' hc' e he')) fun c hc e he => hchi c hc e (tW c hc e he)
  have e6 : ∏ q ∈ G.tst T.1 T.2.1 T.2.2 \ T.2.2, x.s T.1 q = ∏ c ∈ S, ∏ q ∈ (Gs c).tst (t c).1 (t c).2.1 (t c).2.2 \ (t c).2.2, (xc c).s (t c).1 q := by
    refine prod_fam S (fun q => ?_) (fun c hc c' hc' hn q hq hq' => H.disj c hc c' hc' hn q (sT c hc q (mem_sdiff.1 hq).1) (sT c' hc' q (mem_sdiff.1 hq').1)) fun c hc q hq => (hw c hc q (sT c hc q (mem_sdiff.1 hq).1)).2
    rw [mem_sdiff, H.tst, H.D]
    constructor
    · rintro ⟨⟨c, hc, h1⟩, h2⟩
      exact ⟨c, hc, mem_sdiff.2 ⟨h1, fun h => h2 ⟨c, hc, h⟩⟩⟩
    · rintro ⟨c, hc, h1⟩
      refine ⟨⟨c, hc, (mem_sdiff.1 h1).1⟩, ?_⟩
      rintro ⟨c', hc', h2⟩
      by_cases hn : c = c'
      · subst hn; exact (mem_sdiff.1 h1).2 h2
      · exact H.disj c hc c' hc' hn q (sT c hc q (mem_sdiff.1 h1).1) (sT c' hc' q (sD c' hc' q h2))
  have e7 : ∏ q ∈ T.2.2, (x.w T.1 q - x.s T.1 q) = ∏ c ∈ S, ∏ q ∈ (t c).2.2, ((xc c).w (t c).1 q - (xc c).s (t c).1 q) := by
    refine prod_fam S H.D (fun c hc c' hc' hn q hq hq' => H.disj c hc c' hc' hn q (sT c hc q (sD c hc q hq)) (sT c' hc' q (sD c' hc' q hq'))) fun c hc q hq => ?_
    have := hw c hc q (sT c hc q (sD c hc q hq))
    rw [this.1, this.2]
  have e5 : ∏ q ∈ (univ \ G.dil 2 (G.AA T.1)) \ G.tst T.1 T.2.1 T.2.2, x.w T.1 q =
      (∏ c ∈ S, ∏ q ∈ (univ \ (Gs c).dil 2 ((Gs c).AA (t c).1)) \ (Gs c).tst (t c).1 (t c).2.1 (t c).2.2, (xc c).w (t c).1 q) * ∏ q ∈ univ \ G.rem' T.1 T.2.1 T.2.2, x.w T.1 q := by
    have a1 : ∀ c ∈ S, ∏ q ∈ (univ \ (Gs c).dil 2 ((Gs c).AA (t c).1)) \ (Gs c).tst (t c).1 (t c).2.1 (t c).2.2, (xc c).w (t c).1 q =
        ∏ q ∈ ((univ \ (Gs c).dil 2 ((Gs c).AA (t c).1)) \ (Gs c).tst (t c).1 (t c).2.1 (t c).2.2) ∩ (Gs c).rem' (t c).1 (t c).2.1 (t c).2.2, (xc c).w (t c).1 q := fun c hc => by
      symm
      refine prod_subset inter_subset_left fun q h1 h2 => hw1 c hc q fun h => h2 (mem_inter.2 ⟨h1, h⟩)
    rw [prod_congr rfl a1]
    have a2 : (univ \ G.dil 2 (G.AA T.1)) \ G.tst T.1 T.2.1 T.2.2 = (((univ \ G.dil 2 (G.AA T.1)) \ G.tst T.1 T.2.1 T.2.2) ∩ G.rem' T.1 T.2.1 T.2.2) ∪ (univ \ G.rem' T.1 T.2.1 T.2.2) := by
      ext q
      have b1 : q ∈ G.tst T.1 T.2.1 T.2.2 → q ∈ G.rem' T.1 T.2.1 T.2.2 := fun h => ThP.tst_sub_rem G _ _ _ h
      have b2 : q ∈ G.dil 2 (G.AA T.1) → q ∈ G.rem' T.1 T.2.1 T.2.2 := fun h => ThP.dil11_sub_rem G _ _ _ (ThP.dil_le G (by norm_num) _ h)
      simp only [mem_sdiff, mem_univ, true_and, mem_union, mem_inter]
      tauto
    rw [a2, prod_union (disjoint_left.2 fun q h1 h2 => (mem_sdiff.1 h2).2 (mem_inter.1 h1).2)]
    congr 1
    refine prod_fam S (fun q => ?_) (fun c hc c' hc' hn q hq hq' => H.disj c hc c' hc' hn q (mem_inter.1 hq).2 (mem_inter.1 hq').2) fun c hc q hq => (hw c hc q (mem_inter.1 hq).2).1
    simp only [mem_inter, mem_sdiff, mem_univ, true_and]
    rw [H.dil 2, H.tst, H.rem]
    constructor
    · rintro ⟨⟨h1, h2⟩, c, hc, h3⟩
      exact ⟨c, hc, ⟨fun h => h1 ⟨c, hc, h⟩, fun h => h2 ⟨c, hc, h⟩⟩, h3⟩
    · rintro ⟨c, hc, ⟨h1, h2⟩, h3⟩
      refine ⟨⟨?_, ?_⟩, c, hc, h3⟩
      · rintro ⟨c', hc', h4⟩
        by_cases hn : c = c'
        · subst hn; exact h1 h4
        · exact H.disj c hc c' hc' hn q h3 (ThP.dil11_sub_rem (Gs c') _ _ _ (ThP.dil_le (Gs c') (by norm_num) _ h4))
      · rintro ⟨c', hc', h4⟩
        by_cases hn : c = c'
        · subst hn; exact h2 h4
        · exact H.disj c hc c' hc' hn q h3 (sT c' hc' q h4)
  unfold Geo.Theta
  rw [e1, e2, e3, e4, e5, e6, e7, hW]
  simp only [prod_mul_distrib]
  ring

end FsP

end

end PaperLean

/-! ## Part B: the fields agree on the held sets -/

open Finset MeasureTheory
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

namespace FsP

open NewLeanP5 (dT)

/-- two configurations agree at the sites of `S` and at the bonds with both ends in `S`. -/
def Agd {n : ℕ} (S : Finset (Si n)) (Y Y' : Yy n) : Prop := (∀ x ∈ S, Y.1 x = Y'.1 x) ∧ ∀ b : Bo n, b.1 ∈ S → b.1 + ev n b.2 ∈ S → Y.2 b = Y'.2 b

theorem Agd.mono {n : ℕ} {S S' : Finset (Si n)} {Y Y' : Yy n} (H : Agd S Y Y') (h : S' ⊆ S) : Agd S' Y Y' := ⟨fun x hx => H.1 x (h hx), fun b h1 h2 => H.2 b (h h1) (h h2)⟩
theorem Agd.rfl' {n : ℕ} {S : Finset (Si n)} {Y : Yy n} : Agd S Y Y := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- the scalar field in the axial gauge, for links of a step. -/
theorem axY_fib1 {n : ℕ} [NeZero n] (z : Si (5 * n) → ℂ) (v : Bo n → Circle) (u : Bo (5 * n) → Circle) : (axY (z, fib v u)).1 = z := by
  have h : axgC (fib v u) = fun _ => 1 := funext fun x => by
    unfold axgC axg
    rw [AvP.axial_fib v u]
    exact Circle.coe_injective ((AvP.toC_coe (w := 1) norm_one).trans Circle.coe_one.symm)
  funext x
  show ((axgC (fib v u) x : Circle) : ℂ) * z x = z x
  rw [h, Circle.coe_one, one_mul]

/-- the average with the links of a step is the sum over the block. -/
theorem avz_fib {n : ℕ} [NeZero n] (z : Si (5 * n) → ℂ) (v : Bo n → Circle) (u : Bo (5 * n) → Circle) (y : Si n) : avz (cl (fib v u)) z y = ((Real.sqrt 5 / 125 : ℝ) : ℂ) * ∑ t : Offs, z (pt y t) := by
  unfold avz
  congr 1
  refine sum_congr rfl fun t _ => ?_
  rw [AvP.axial_fib v u y t, one_mul]

variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {h : ℕ}

section step
variable {σ σ' : Fam g} {w w' : Wd M} {y y' : Yy (side M h)} {l l' : Lb (side M h) → ℝ} {HH : Finset (Si (side M (h + 1)))}

/-- **one step**: the configurations of a step agree on a union `HH` of held blocks if the held labels agree there and the coarse configurations agree on the blocks. -/
theorem cn_agd [LamR] (hb : ∀ x x' : Si (side M (h + 1)), bl (n := side M h) x = bl (n := side M h) x' → (x ∈ HH ↔ x' ∈ HH)) (h1 : HH ⊆ HO σ h) (h2 : HH ⊆ HO σ' h) (hw : ∀ x ∈ HH, (w h).1 x = (w' h).1 x)
    (hw' : ∀ b : frB (side M h), b.1.1 ∈ HH → (w h).2 b = (w' h).2 b) (hy : Agd (HH.image (bl (n := side M h))) y y') : Agd HH (P.cn h σ y w l) (P.cn h σ' y' w' l') := by
  refine ⟨fun x hx => ?_, fun b hb1 hb2 => ?_⟩
  · exact (if_pos (h1 hx)).trans ((hw x hx).trans (if_pos (h2 hx)).symm)
  · show fib (n := side M h) y.2 (lnk (TyR.raw P h σ y w l)) b = fib (n := side M h) y'.2 (lnk (TyR.raw P h σ' y' w' l')) b
    refine AdS.fib_cg2 (n := side M h) b (fun h4 => ?_) fun b' hb' => ?_
    · refine hy.2 (bl (n := side M h) b.1, b.2) (mem_image_of_mem _ hb1) ?_
      have e : bl (n := side M h) (b.1 + ev _ b.2) = bl (n := side M h) b.1 + ev _ b.2 := AvP.bl_face (n := side M h) b.1 b.2 h4
      exact mem_image.2 ⟨_, hb2, e⟩
    · have hH : b'.1 ∈ HH := by
        rcases hb' with e | e
        · exact (hb b'.1 b.1 e).2 hb1
        · exact (hb _ _ e).2 hb2
      unfold lnk
      by_cases hf : b' ∉ treeB (side M h) ∧ b' ∉ fcB (side M h)
      · rw [dif_pos hf, dif_pos hf]
        refine congrArg Circle.exp ?_
        exact (if_pos (h1 hH)).trans ((hw' ⟨b', hf⟩ hH).trans (if_pos (h2 hH)).symm)
      · rw [dif_neg hf, dif_neg hf]

/-- the averages of the scalar fields over a held block. -/
theorem avz_agd [LamR] {y₁ : Si (side M h)} (h1 : ∀ t : Offs, (P.cn h σ y w l).1 (pt (n := side M h) y₁ t) = (P.cn h σ' y' w' l').1 (pt (n := side M h) y₁ t)) :
    avz (n := side M h) (cl (P.cn h σ y w l).2) (P.cn h σ y w l).1 y₁ = avz (n := side M h) (cl (P.cn h σ' y' w' l').2) (P.cn h σ' y' w' l').1 y₁ := by
  refine (avz_fib (n := side M h) (P.cn h σ y w l).1 y.2 (lnk (TyR.raw P h σ y w l)) y₁).trans (Eq.trans ?_ (avz_fib (n := side M h) (P.cn h σ' y' w' l').1 y'.2 (lnk (TyR.raw P h σ' y' w' l')) y₁).symm)
  exact congrArg _ (sum_congr rfl fun t _ => h1 t)

/-- **the exponent of the kernel** reads one block and the coarse site. -/
theorem kerX_agd [LamR] {y₁ : Si (side M h)} (h0 : y.1 y₁ = y'.1 y₁) (h1 : ∀ t : Offs, (P.cn h σ y w l).1 (pt (n := side M h) y₁ t) = (P.cn h σ' y' w' l').1 (pt (n := side M h) y₁ t)) :
    kerX (n := side M h) y (P.cn h σ y w l) y₁ = kerX (n := side M h) y' (P.cn h σ' y' w' l') y₁ := by
  unfold kerX
  rw [h0, avz_agd h1]

variable (P h) in
/-- what the centre reads: the configuration in the ball of radius `s h`. -/
def Rd [LamR] : Prop := ∀ (y y' : Yy (side M h)) (y₀ : Si (side M h)), (∀ x, dT x y₀ ≤ P.s h → y.1 x = y'.1 x) → (∀ b : Bo (side M h), dT b.1 y₀ ≤ P.s h → dT (b.1 + ev _ b.2) y₀ ≤ P.s h → y.2 b = y'.2 b) →
    (P.p.Rgl h (P.s h) P.c₇ y y₀ ↔ P.p.Rgl h (P.s h) P.c₇ y' y₀) ∧ (∀ x, bl (n := side M h) x = y₀ → P.p.zc h (P.s h) P.c₇ y x = P.p.zc h (P.s h) P.c₇ y' x) ∧ ∀ b : frB (side M h), bl b.1.1 = y₀ → P.p.tc h (P.s h) P.c₇ y b = P.p.tc h (P.s h) P.c₇ y' b

/-- **the window of a held site**: it reads the held labels and what the centre reads. -/
theorem winL_agd [LamR] (hR : Rd P h) (t : ℝ) {x : Si (side M (h + 1))} (h1 : x ∈ HO σ h) (h2 : x ∈ HO σ' h) (hw : (w h).1 x = (w' h).1 x) (hw' : ∀ b : frB (side M h), b.1.1 = x → (w h).2 b = (w' h).2 b)
    {S : Finset (Si (side M h))} (hS : ∀ z, dT z (bl (n := side M h) x) ≤ P.s h → z ∈ S) (hy : Agd S y y') : P.winL h t (P.cn h σ y w l) y x = P.winL h t (P.cn h σ' y' w' l') y' x := by
  obtain ⟨r1, r2, r3⟩ := hR y y' (bl (n := side M h) x) (fun z hz => hy.1 z (hS z hz)) fun b hb1 hb2 => hy.2 b (hS _ hb1) (hS _ hb2)
  have a1 : (axY (n := side M h) (P.cn h σ y w l)).1 x = (axY (n := side M h) (P.cn h σ' y' w' l')).1 x := by
    have e1 : (axY (n := side M h) (P.cn h σ y w l)).1 = (P.cn h σ y w l).1 := axY_fib1 (n := side M h) _ _ _
    have e2 : (axY (n := side M h) (P.cn h σ' y' w' l')).1 = (P.cn h σ' y' w' l').1 := axY_fib1 (n := side M h) _ _ _
    rw [e1, e2]
    exact (if_pos h1).trans (hw.trans (if_pos h2).symm)
  have a2 : ∀ b : frB (side M h), b.1.1 = x → rel (n := side M h) (axY (n := side M h) (P.cn h σ y w l)).2 b = rel (n := side M h) (axY (n := side M h) (P.cn h σ' y' w' l')).2 b := by
    intro b hb
    have e1 : (axY (n := side M h) (P.cn h σ y w l)).2 = fib y.2 (lnk (TyR.raw P h σ y w l)) := TyR.axY_fib (n := side M h) _ _ _
    have e2 : (axY (n := side M h) (P.cn h σ' y' w' l')).2 = fib y'.2 (lnk (TyR.raw P h σ' y' w' l')) := TyR.axY_fib (n := side M h) _ _ _
    rw [e1, e2, TyR.rel_fib, TyR.rel_fib]
    refine congrArg TyR.rdA ?_
    exact (if_pos (hb ▸ h1)).trans ((hw' b hb).trans (if_pos (hb ▸ h2)).symm)
  have a3 : P.p.labLe h (P.s h) P.c₇ t (P.cn h σ y w l) y x ↔ P.p.labLe h (P.s h) P.c₇ t (P.cn h σ' y' w' l') y' x := by
    unfold Par.labLe
    rw [a1, r2 x rfl]
    refine and_congr_right fun _ => forall_congr' fun b => forall_congr' fun hb => ?_
    rw [a2 b hb, r3 b (congrArg (bl (n := side M h)) hb)]
  unfold RPar.winL
  simp only [r1, a3]

end step

/-! ## conditions -/

/-- the corners of an element are its sites. -/
theorem ste_toE (e : EC (side M (h + 1))) : ste (toE (n := side M h) e) = crn e := by
  rcases e with x | b | q <;> rfl

theorem plaqU_agd {n : ℕ} {S : Finset (Si n)} [NeZero n] {Y Y' : Yy n} (H : Agd S Y Y') {q : Pl n} (h1 : q.1 ∈ S) (h2 : q.1 + ev n q.2.1.1 ∈ S) (h3 : q.1 + ev n q.2.1.2 ∈ S) (h4 : q.1 + ev n q.2.1.1 + ev n q.2.1.2 ∈ S) :
    plaqU (cl Y.2) q = plaqU (cl Y'.2) q := by
  have h5 : q.1 + ev n q.2.1.2 + ev n q.2.1.1 ∈ S := by rw [add_right_comm]; exact h4
  unfold plaqU cl
  rw [H.2 (q.1, q.2.1.1) h1 h2, H.2 (q.1, q.2.1.2) h1 h3, H.2 (q.1 + ev n q.2.1.1, q.2.1.2) h2 h4, H.2 (q.1 + ev n q.2.1.2, q.2.1.1) h3 h5]

/-- the condition of an element reads its corners and the bonds between them. -/
theorem cdc_agd {i : ℕ} {S : Finset (Si (side M i))} {Y Y' : Yy (side M i)} (H : Agd S Y Y') (t : ℝ) {e : EC (side M i)} (he : crn e ⊆ S) : P.cdc i t Y e ↔ P.cdc i t Y' e := by
  rcases e with x | b | q
  · have h1 : x ∈ S := he (mem_singleton_self x)
    show P.p.cndX i t Y x ↔ P.p.cndX i t Y' x
    unfold Par.cndX
    rw [H.1 x h1]
  · have h1 : b.1 ∈ S := he (mem_insert_self _ _)
    have h2 : b.1 + ev _ b.2 ∈ S := he (mem_insert_of_mem (mem_singleton_self _))
    show cndB t Y b ↔ cndB t Y' b
    unfold cndB covD cl
    rw [H.1 _ h1, H.1 _ h2, H.2 b h1 h2]
  · have h1 : q.1 ∈ S := he (mem_insert_self _ _)
    have h2 : q.1 + ev _ q.2.1.1 ∈ S := he (mem_insert_of_mem (mem_insert_self _ _))
    have h3 : q.1 + ev _ q.2.1.2 ∈ S := he (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))
    have h4 : q.1 + ev _ q.2.1.1 + ev _ q.2.1.2 ∈ S := he (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))))
    show cndP (P.p.eh i) t Y q ↔ cndP (P.p.eh i) t Y' q
    unfold cndP
    rw [plaqU_agd H h1 h2 h3 h4]

/-- **the cutoff of an element** whose sites are held. -/
theorem chiS_agd [LamR] {σ σ' : Fam g} {w w' : Wd M} {y y' : Yy (side M h)} {l l' : Lb (side M h) → ℝ} {HH : Finset (Si (side M (h + 1)))} (H : Agd HH (P.cn h σ y w l) (P.cn h σ' y' w' l')) (hy : Agd (HH.image (bl (n := side M h))) y y')
    {e : El (side M h)} (he : ste e ⊆ HH) : P.chiS h (P.cn h σ y w l) y.1 e = P.chiS h (P.cn h σ' y' w' l') y'.1 e := by
  have key : P.p.cnd h (P.pk (h + 1)) (P.cn h σ y w l) y.1 e ↔ P.p.cnd h (P.pk (h + 1)) (P.cn h σ' y' w' l') y'.1 e := by
    rcases e with x | y₁ | b | q
    · exact cdc_agd (P := P) (i := h + 1) H (P.pk (h + 1)) (e := Sum.inl x) he
    · have h1 : ∀ t : Offs, pt (n := side M h) y₁ t ∈ HH := fun t => he (mem_filter.2 ⟨mem_univ _, AvP.bl_pt y₁ t⟩)
      have h2 : y₁ ∈ HH.image (bl (n := side M h)) := mem_image.2 ⟨_, h1 fun _ => 0, AvP.bl_pt y₁ _⟩
      show cndY (n := side M h) _ (P.cn h σ y w l) y.1 y₁ ↔ cndY (n := side M h) _ (P.cn h σ' y' w' l') y'.1 y₁
      unfold cndY
      rw [hy.1 y₁ h2, avz_agd fun t => H.1 _ (h1 t)]
    · exact cdc_agd (P := P) (i := h + 1) H (P.pk (h + 1)) (e := Sum.inr (Sum.inl b)) he
    · exact cdc_agd (P := P) (i := h + 1) H (P.pk (h + 1)) (e := Sum.inr (Sum.inr q)) he
  unfold RPar.chiS
  simp only [key]

end FsP

end

end PaperLean

/-! ## Part C: one step -/

open Finset MeasureTheory
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

namespace FsP

open NewLeanP5 (dT)

variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {h n : ℕ} {σ : Fam g}

/-! ## the sets of the components -/

theorem mem_HO1 (c : Str g.p) (h : ℕ) (x : Si (side M (h + 1))) : x ∈ HO {c} h ↔ (g.p h).pav x ∈ ((g.p h).geo (RR {c} (h + 1))).rem' (c.t h).1 (c.t h).2.1 (c.t h).2.2 := by
  rw [GeP.mem_HO, GeP.Rq_single, GeP.RR_single]

/-- the held sets of two components are disjoint. -/
theorem HO_disj (hσ : IsFam g σ) (hh : h < g.N) {c c' : Str g.p} (hc : c ∈ σ) (hc' : c' ∈ σ) (hn : c ≠ c') {x : Si (side M (h + 1))} (hx : x ∈ HO {c} h) (hx' : x ∈ HO {c'} h) : False := by
  have h1 := GeP.far_comp hσ hh hc hc' hn hx hx'
  rw [MiP.dT_self] at h1
  exact Nat.not_lt_zero _ h1

theorem RR_disj (hσ : IsFam g σ) (hh : h < g.N) {c c' : Str g.p} (hc : c ∈ σ) (hc' : c' ∈ σ) (hn : c ≠ c') {y : Si (side M h)} (hx : y ∈ RR {c} h) (hx' : y ∈ RR {c'} h) : False := by
  rw [UnR.RR_lt _ hh] at hx hx'
  obtain ⟨x, h1, h2⟩ := mem_image.1 hx
  obtain ⟨x', h1', h2'⟩ := mem_image.1 hx'
  exact HO_disj hσ hh hc hc' hn h1 ((GeP.HO_blk {c'} h x x' (h2.trans h2'.symm)).2 h1')

theorem sub_fam {α : Type} [DecidableEq α] {σ : Fam g} {f : Str g.p → Finset α} {a : α} : a ∈ σ.biUnion f ↔ ∃ c ∈ (univ : Finset ↥σ), a ∈ f c.1 := by
  rw [mem_biUnion]
  constructor
  · rintro ⟨c, hc, h⟩; exact ⟨⟨c, hc⟩, mem_univ _, h⟩
  · rintro ⟨c, _, h⟩; exact ⟨c.1, c.2, h⟩

/-- the sets of a step of a family of separated components. -/
theorem fam1 (hσ : IsFam g σ) (hh : h < g.N) : Fam1 (univ : Finset ↥σ) ((g.p h).geo (RR σ (h + 1))) (fun c => (g.p h).geo (RR {c.1} (h + 1))) ((Str.joinF σ).t h) (fun c => c.1.t h) := by
  have hG : ∀ c : Str g.p, (g.p h).geo (RR {c} (h + 1)) = SbP.Gg g c h := fun c => by unfold SbP.Gg; rw [GeP.RR_single]
  obtain ⟨s1, s2, s3⟩ := SbP.fam_step σ hh hσ
  refine
    { str := (SbP.fam_all σ hσ).1.1 h hh
      strc := fun c _ => by show ((g.p h).geo (RR {c.1} (h + 1))).IsStr _; rw [hG]; exact (hσ.1 c.1 c.2).1.1 h hh
      nb := fun _ _ => rfl
      tch := fun _ _ => rfl
      V := fun e => ?_
      L := fun e => ?_
      D := fun q => ?_
      rem := fun q => ?_
      tst := fun q => ?_
      Low := fun e => ?_
      dil := fun j q => ?_
      EE := fun e => ?_
      meets := fun c _ e he => ?_
      disj := fun c _ c' _ hn q hq hq' => ?_ }
  · refine mem_biUnion.trans ⟨?_, ?_⟩
    · rintro ⟨c, hc, h⟩; exact ⟨⟨c, hc⟩, mem_univ _, h⟩
    · rintro ⟨c, _, h⟩; exact ⟨c.1, c.2, h⟩
  · refine mem_biUnion.trans ⟨?_, ?_⟩
    · rintro ⟨c, hc, h⟩; exact ⟨⟨c, hc⟩, mem_univ _, h⟩
    · rintro ⟨c, _, h⟩; exact ⟨c.1, c.2, h⟩
  · refine mem_biUnion.trans ⟨?_, ?_⟩
    · rintro ⟨c, hc, h⟩; exact ⟨⟨c, hc⟩, mem_univ _, h⟩
    · rintro ⟨c, _, h⟩; exact ⟨c.1, c.2, h⟩
  · refine (Finset.ext_iff.1 s1 q).trans (sub_fam.trans ?_)
    simp only [hG]
  · refine (Finset.ext_iff.1 s2 q).trans (sub_fam.trans ?_)
    simp only [hG]
  · refine (Finset.ext_iff.1 s3 e).trans (sub_fam.trans ?_)
    simp only [hG]
  · rw [GeP.AA_union hσ hh, GeP.dil_biUnion]
    refine sub_fam.trans (exists_congr fun c => and_congr_right fun _ => ?_)
    rw [GeP.joinF_single, ThP.dil_congr (g := (g.p h).geo (RR {c.1} (h + 1))) (g₁ := (g.p h).geo (RR σ (h + 1))) rfl]
  · refine (ScP.mem_EE _ _).trans ⟨fun H c _ => (ScP.mem_EE _ _).2 (disjoint_left.2 fun x h1 h2 => disjoint_left.1 H h1 ?_), fun H => disjoint_left.2 fun x h1 h2 => ?_⟩
    · rw [GeP.RR_union hσ (Nat.succ_le_of_lt hh)]; exact mem_biUnion.2 ⟨c.1, c.2, h2⟩
    · rw [GeP.RR_union hσ (Nat.succ_le_of_lt hh)] at h2
      obtain ⟨c, hc, h3⟩ := mem_biUnion.1 h2
      exact disjoint_left.1 ((ScP.mem_EE _ _).1 (H ⟨c, hc⟩ (mem_univ _))) h1 h3
  · rw [ScP.mem_EE] at he
    obtain ⟨x, h1, h2⟩ := not_disjoint_iff.1 he
    exact not_disjoint_iff.2 ⟨(g.p h).pav x, mem_image_of_mem _ h1, mem_image_of_mem _ h2⟩
  · obtain ⟨x, rfl⟩ := (g.p h).surj q
    exact HO_disj hσ hh c.2 c'.2 (fun e => hn (Subtype.ext e)) ((mem_HO1 c.1 h x).2 hq) ((mem_HO1 c'.1 h x).2 hq')

/-- the deep sites of a component are removed. -/
theorem Dps_sub (c : Str g.p) (hh : h < g.N) : Dps c h ⊆ RR {c} h := by
  intro y hy
  obtain ⟨x, h1, rfl⟩ := (ScP.mem_dpV _ _ _).1 hy
  rw [UnR.RR_lt _ hh]
  refine mem_image_of_mem _ ((mem_HO1 c h x).2 ?_)
  rw [GeP.RR_single]
  exact ThP.dil11_sub_rem _ _ _ _ (ThP.dil_le _ (by norm_num) _ h1)

/-- the deep sites of a family are those of its components. -/
theorem Dps_fam (hσ : IsFam g σ) (hh : h < g.N) (y : Si (side M h)) : y ∈ Dps (Str.joinF σ) h ↔ ∃ c ∈ σ, y ∈ Dps c h := by
  have e1 : ∀ τ : Fam g, y ∈ Dps (Str.joinF τ) h ↔ y ∈ deepS τ h := fun τ => Iff.rfl
  rw [e1, GeP.deepS_union hσ hh, mem_biUnion]
  refine exists_congr fun c => and_congr_right fun _ => ?_
  rw [← e1, GeP.joinF_single]

/-! ## the fields -/

variable {w : ∀ c : ↥σ, HV n c.1} {y : Yy (side M 0)} {v : ∀ i, Lb (side M i) → ℝ}

theorem glu_fst (hσ : IsFam g σ) (hh : h < g.N) (c : ↥σ) {x : Si (side M (h + 1))} (hx : x ∈ HO {c.1} h) : (glu n σ w h).1 x = (gluc n c.1 (w c) h).1 x :=
  Finset.sum_eq_single c (fun c' _ hn => dif_neg fun h' => HO_disj hσ hh c.2 c'.2 (fun e => hn (Subtype.ext e).symm) hx h'.2) fun h => absurd (mem_univ _) h

theorem glu_snd (hσ : IsFam g σ) (hh : h < g.N) (c : ↥σ) {b : frB (side M h)} (hx : b.1.1 ∈ HO {c.1} h) : (glu n σ w h).2 b = (gluc n c.1 (w c) h).2 b :=
  Finset.sum_eq_single c (fun c' _ hn => dif_neg fun h' => HO_disj hσ hh c.2 c'.2 (fun e => hn (Subtype.ext e).symm) hx h'.2) fun h => absurd (mem_univ _) h

theorem HO1_sub (hσ : IsFam g σ) (hh : h < g.N) (c : ↥σ) : HO {c.1} h ⊆ HO σ h := fun x hx => by
  rw [GeP.HO_union hσ hh]; exact mem_biUnion.2 ⟨c.1, c.2, hx⟩

theorem fld_step [LamR] (hσ : IsFam g σ) (hh : h < g.N) (c : ↥σ) (H : Agd (RR {c.1} h) (P.fldV σ (glu n σ w) y v h) (P.fldC n c.1 y (w c) h)) : Agd (HO {c.1} h) (P.fldV σ (glu n σ w) y v (h + 1)) (P.fldC n c.1 y (w c) (h + 1)) := by
  refine cn_agd (GeP.HO_blk {c.1} h) (HO1_sub hσ hh c) (Subset.refl _) (fun x hx => glu_fst hσ hh c hx) (fun b hb => glu_snd hσ hh c hb) ?_
  rw [← UnR.RR_lt _ hh]
  exact H

/-- **the fields of a family agree with those of a component** at its held sites and at the bonds between them. -/
theorem fld_RR [LamR] (hσ : IsFam g σ) (c : ↥σ) : ∀ h, h ≤ g.N → Agd (RR {c.1} h) (P.fldV σ (glu n σ w) y v h) (P.fldC n c.1 y (w c) h)
  | 0, _ => Agd.rfl'
  | h + 1, hh => (fld_step hσ (show h < g.N by omega) c (fld_RR hσ c h (by omega))).mono (UnR.RR_sub_HO _ h)

theorem fld_HO [LamR] (hσ : IsFam g σ) (hh : h < g.N) (c : ↥σ) : Agd (HO {c.1} h) (P.fldV σ (glu n σ w) y v (h + 1)) (P.fldC n c.1 y (w c) (h + 1)) := fld_step hσ hh c (fld_RR hσ c h hh.le)

/-- the configurations agree where the centre at a held site reads them. -/
theorem fld_ball [LamR] (hσ : IsFam g σ) (hh : h < g.N) (hp : ∀ h, h < g.N → PavM (g.p h) (P.rh (h + 1))) (hs : ∀ i, i + 1 < g.N → P.s (i + 1) ≤ P.rh (i + 1)) (c : ↥σ) {x : Si (side M (h + 1))} (hx : x ∈ HO {c.1} h) :
    ∃ S : Finset (Si (side M h)), (∀ z, dT z (bl (n := side M h) x) ≤ P.s h → z ∈ S) ∧ Agd S (P.fldV σ (glu n σ w) y v h) (P.fldC n c.1 y (w c) h) := by
  cases h with
  | zero => exact ⟨univ, fun _ _ => mem_univ _, Agd.rfl'⟩
  | succ i =>
    refine ⟨HO {c.1} i, fun z hz => ?_, fld_HO hσ (by omega) c⟩
    by_contra hn
    have h1 := GeP.far_RR (hp i (by omega)) hn ((UnR.mem_HO_iff _ hh x).1 hx)
    have h2 := hs i hh
    have h3 : dT z (bl (n := side M (i + 1)) x) ≤ P.s (i + 1) := hz
    omega

/-! ## the factor of a step -/

theorem ind_prod {ι : Type} [Fintype ι] {A : Prop} {B : ι → Prop} {_ : Decidable A} (h : A ↔ ∀ i, B i) : (if A then (1 : ℝ) else 0) = ∏ i, if B i then (1 : ℝ) else 0 := by
  by_cases hA : A
  · rw [if_pos hA]; exact (prod_eq_one fun i _ => if_pos (h.1 hA i)).symm
  · rw [if_neg hA]
    have : ∃ i, ¬ B i := by by_contra hn; exact hA (h.2 fun i => by by_contra h'; exact hn ⟨i, h'⟩)
    obtain ⟨i, hi⟩ := this
    exact (prod_eq_zero (mem_univ i) (if_neg hi)).symm

/-- the windows of the cubes outside the removed set are the windows of the live sites. -/
theorem win_live [LamR] (K : ℝ) (Y : Yy (side M (h + 1))) (Y' : Yy (side M h)) (chi : El (side M h) → ℝ) (W' : Finset (El (side M h)) → ℝ) (V : Finset (El (side M h))) :
    ∏ q ∈ univ \ ((g.p h).geo (RR σ (h + 1))).rem' ((Str.joinF σ).t h).1 ((Str.joinF σ).t h).2.1 ((Str.joinF σ).t h).2.2, (P.numS K h chi Y Y' W').w V q = P.wnS K h (HO σ h) Y Y' := by
  unfold RPar.wnS
  rw [← prod_fiberwise_of_maps_to (g := (g.p h).pav) (t := univ \ ((g.p h).geo (RR σ (h + 1))).rem' ((Str.joinF σ).t h).1 ((Str.joinF σ).t h).2.1 ((Str.joinF σ).t h).2.2)
    (s := univ \ HO σ h) (fun x hx => mem_sdiff.2 ⟨mem_univ _, fun h' => (mem_sdiff.1 hx).2 ((GeP.mem_HO σ h x).2 h')⟩)]
  refine prod_congr rfl fun q hq => ?_
  show ∏ x ∈ univ.filter (fun x => (g.p h).pav x = q), _ = _
  refine prod_congr ?_ fun x _ => rfl
  ext x
  refine ScP.mem_flt.trans (Iff.trans ?_ ScP.mem_flt.symm)
  refine ⟨fun e => ⟨mem_sdiff.2 ⟨mem_univ _, fun h' => (mem_sdiff.1 hq).2 (e.2 ▸ (GeP.mem_HO σ h x).1 h')⟩, e.2⟩, fun e => ⟨mem_univ _, e.2⟩⟩

/-- the conditions left by the step before are the conditions left on the components. -/
theorem left_iff [LamR] (hσ : IsFam g σ) (hh : h + 1 < g.N) (t : ℝ) :
    (∀ e : EC (side M (h + 1)), Disjoint (crn e) (Dps (Str.joinF σ) (h + 1)) → (¬ Disjoint (crn e) (RR σ (h + 1)) ∨ toE (n := side M h) e ∈ ((Str.joinF σ).t h).1) → P.cdc (h + 1) t (P.fldV σ (glu n σ w) y v (h + 1)) e) ↔
      ∀ c : ↥σ, ∀ e : EC (side M (h + 1)), Disjoint (crn e) (Dps c.1 (h + 1)) → (¬ Disjoint (crn e) (RR (g := g) {c.1} (h + 1)) ∨ toE (n := side M h) e ∈ (c.1.t h).1) → P.cdc (h + 1) t (P.fldC n c.1 y (w c) (h + 1)) e := by
  have hh' : h < g.N := by omega
  -- an element of a component lies in its held set
  have key : ∀ (c : ↥σ) (e : EC (side M (h + 1))), (¬ Disjoint (crn e) (RR (g := g) {c.1} (h + 1)) ∨ toE (n := side M h) e ∈ (c.1.t h).1) → crn e ⊆ HO {c.1} h := by
    intro c e he x hx
    have hx' : (g.p h).pav x ∈ ((g.p h).geo (RR {c.1} (h + 1))).tch (toE (n := side M h) e) := mem_image_of_mem _ (by rw [ste_toE]; exact hx)
    refine (mem_HO1 c.1 h x).2 ?_
    rcases he with he | he
    · obtain ⟨z, h1, h2⟩ := not_disjoint_iff.1 he
      have hz : (g.p h).pav z ∈ ((g.p h).geo (RR {c.1} (h + 1))).tch (toE (n := side M h) e) := mem_image_of_mem _ (by rw [ste_toE]; exact h1)
      have hz0 : (g.p h).pav z ∈ ((g.p h).geo (RR {c.1} (h + 1))).dil 0 (((g.p h).geo (RR {c.1} (h + 1))).AA (c.1.t h).1) := mem_union_left _ (mem_image_of_mem _ h2)
      refine ThP.dil11_sub_rem _ _ _ _ (ThP.dil_le _ (show 1 ≤ 11 by norm_num) _ ?_)
      rcases ((g.p h).geo (RR {c.1} (h + 1))).tch_nb _ _ hz _ hx' with e1 | e1
      · rw [← e1]; exact ThP.dil_succ_sub _ 0 _ hz0
      · exact ThP.nb_mem_dil _ hz0 e1
    · exact ThP.tchV_sub _ _ _ _ he hx'
  have dis : ∀ (c : ↥σ) (e : EC (side M (h + 1))), crn e ⊆ HO {c.1} h → (Disjoint (crn e) (Dps (Str.joinF σ) (h + 1)) ↔ Disjoint (crn e) (Dps c.1 (h + 1))) := by
    intro c e he
    constructor
    · intro H
      exact disjoint_left.2 fun x h1 h2 => disjoint_left.1 H h1 ((Dps_fam hσ hh x).2 ⟨c.1, c.2, h2⟩)
    · intro H
      refine disjoint_left.2 fun x h1 h2 => ?_
      obtain ⟨c', hc', h3⟩ := (Dps_fam hσ hh x).1 h2
      by_cases hn : c.1 = c'
      · subst hn; exact disjoint_left.1 H h1 h3
      · exact HO_disj hσ hh' c.2 hc' hn (he h1) (UnR.RR_sub_HO _ h (Dps_sub c' hh h3))
  constructor
  · intro H c e h1 h2
    have he := key c e h2
    refine (cdc_agd (fld_HO hσ hh' c) t he).1 (H e ((dis c e he).2 h1) ?_)
    rcases h2 with h2 | h2
    · left
      obtain ⟨z, a1, a2⟩ := not_disjoint_iff.1 h2
      refine not_disjoint_iff.2 ⟨z, a1, ?_⟩
      rw [GeP.RR_union hσ hh.le]; exact mem_biUnion.2 ⟨c.1, c.2, a2⟩
    · right; exact mem_biUnion.2 ⟨c.1, c.2, h2⟩
  · intro H e h1 h2
    obtain ⟨c, hc⟩ : ∃ c : ↥σ, ¬ Disjoint (crn e) (RR (g := g) {c.1} (h + 1)) ∨ toE (n := side M h) e ∈ (c.1.t h).1 := by
      rcases h2 with h2 | h2
      · obtain ⟨z, a1, a2⟩ := not_disjoint_iff.1 h2
        rw [GeP.RR_union hσ hh.le] at a2
        obtain ⟨c, hc, a3⟩ := mem_biUnion.1 a2
        exact ⟨⟨c, hc⟩, Or.inl (not_disjoint_iff.2 ⟨z, a1, a3⟩)⟩
      · obtain ⟨c, hc, a3⟩ := mem_biUnion.1 h2
        exact ⟨⟨c, hc⟩, Or.inr a3⟩
    have he := key c e hc
    exact (cdc_agd (fld_HO hσ hh' c) t he).2 (H c e ((dis c e he).1 h1) hc)

/-- **the factor of a joint structure at one step** (Theta alone), for any cutoffs `chi`, `chic` and any factors `W'` that agree. -/
theorem Theta_step [LamR] (hσ : IsFam g σ) (hh : h < g.N) (hR : Rd P h) (hp : ∀ h, h < g.N → PavM (g.p h) (P.rh (h + 1))) (hs : ∀ i, i + 1 < g.N → P.s (i + 1) ≤ P.rh (i + 1)) (K : ℝ)
    {chi : El (side M h) → ℝ} {chic : ↥σ → El (side M h) → ℝ} {W' : Finset (El (side M h)) → ℝ} {Wc : ↥σ → Finset (El (side M h)) → ℝ} (hchi : ∀ (c : ↥σ) e, ste e ⊆ HO {c.1} h → chi e = chic c e) (hW : W' ((Str.joinF σ).t h).1 = ∏ c : ↥σ, Wc c (c.1.t h).1) :
    ((g.p h).geo (RR σ (h + 1))).Theta (P.numS K h chi (P.fldV σ (glu n σ w) y v (h + 1)) (P.fldV σ (glu n σ w) y v h) W') ((Str.joinF σ).t h) =
      (∏ c : ↥σ, ((g.p h).geo (RR (g := g) {c.1} (h + 1))).Theta (P.numC n c.1 y (w c) K h (chic c) (Wc c)) (c.1.t h)) * P.wnS K h (HO σ h) (P.fldV σ (glu n σ w) y v (h + 1)) (P.fldV σ (glu n σ w) y v h) := by
  have hwin : ∀ (c : ↥σ) (t : ℝ) (x : Si (side M (h + 1))), x ∈ HO {c.1} h → P.winL h t (P.fldV σ (glu n σ w) y v (h + 1)) (P.fldV σ (glu n σ w) y v h) x = P.winL h t (P.fldC n c.1 y (w c) (h + 1)) (P.fldC n c.1 y (w c) h) x := by
    intro c t x hx
    obtain ⟨S, h1, h2⟩ := fld_ball (P := P) (n := n) (w := w) (y := y) (v := v) hσ hh hp hs c hx
    exact winL_agd hR t (HO1_sub hσ hh c hx) hx (glu_fst hσ hh c hx) (fun b hb => glu_snd hσ hh c (by rw [hb]; exact hx)) h1 h2
  have h0 := Theta_fam (fam1 hσ hh) (P.numS K h chi (P.fldV σ (glu n σ w) y v (h + 1)) (P.fldV σ (glu n σ w) y v h) W') (fun c => P.numC n c.1 y (w c) K h (chic c) (Wc c)) ?_ ?_ ?_ hW
  · rw [h0, win_live]
  · intro c _ e he
    refine hchi c e fun x hx => (mem_HO1 c.1 h x).2 (he ?_)
    exact mem_image_of_mem _ hx
  · intro c _ q hq
    have hx : ∀ x ∈ univ.filter (fun x => (g.p h).pav x = q), x ∈ HO {c.1} h := fun x hx => (mem_HO1 c.1 h x).2 (by rw [(mem_filter.1 hx).2]; exact hq)
    constructor
    · refine Eq.trans ?_ (if_pos hq).symm
      exact prod_congr rfl fun x h1 => hwin c _ x (hx x h1)
    · exact prod_congr rfl fun x h1 => hwin c _ x (hx x h1)
  · intro c _ q hq
    exact if_neg hq

/-- **the first clause of `FactS`.** -/
theorem thS_fam [LamR] (hσ : IsFam g σ) (hh : h + 1 < g.N) (hR : Rd P h) (hp : ∀ h, h < g.N → PavM (g.p h) (P.rh (h + 1))) (hs : ∀ i, i + 1 < g.N → P.s (i + 1) ≤ P.rh (i + 1)) (K : ℝ) :
    P.thS K h (RRs (Str.joinF σ) (h + 1)) (Dps (Str.joinF σ) (h + 1)) ((Str.joinF σ).t h) (P.fldV σ (glu n σ w) y v (h + 1)) (P.fldV σ (glu n σ w) y v h) =
      (∏ c : ↥σ, P.tC n c.1 y (w c) K h) * P.wnS K h (HO σ h) (P.fldV σ (glu n σ w) y v (h + 1)) (P.fldV σ (glu n σ w) y v h) := by
  have hh' : h < g.N := by omega
  unfold RPar.thS
  refine (if_pos (fam1 hσ hh').str).trans ?_
  have h1 := Theta_step (P := P) (n := n) (w := w) (y := y) (v := v) hσ hh' hR hp hs K (chi := P.chiS h (P.fldV σ (glu n σ w) y v (h + 1)) (P.fldV σ (glu n σ w) y v h).1)
    (chic := fun c => P.chiS h (P.fldC n c.1 y (w c) (h + 1)) (P.fldC n c.1 y (w c) h).1) (W' := fun _ => 1) (Wc := fun _ _ => 1)
    (fun c e he => chiS_agd (fld_HO hσ hh' c) (by rw [← UnR.RR_lt _ hh']; exact fld_RR hσ c h hh'.le) he) prod_const_one.symm
  refine (congrArg₂ (· * ·) h1 (ind_prod (left_iff (P := P) (n := n) (w := w) (y := y) (v := v) hσ hh (2 * K * P.pk (h + 2))))).trans ?_
  unfold RPar.tC
  rw [prod_mul_distrib, mul_right_comm]
  refine congrArg (· * _) (congrArg (_ * ·) (prod_congr rfl fun c _ => ?_))
  congr

/-- **the second clause of `FactS`**: the kernels at the removed coarse sites. -/
theorem kC_fam [LamR] (hσ : IsFam g σ) (hh : h < g.N) :
    ∏ y₁ ∈ RR σ h, (Real.pi⁻¹ * Real.exp (-kerX (n := side M h) (P.fldV σ (glu n σ w) y v h) (P.fldV σ (glu n σ w) y v (h + 1)) y₁)) = ∏ c : ↥σ, P.kC n c.1 y (w c) h := by
  unfold RPar.kC
  refine prod_fam (univ : Finset ↥σ) (fun y₁ => by rw [GeP.RR_union hσ hh.le]; exact sub_fam) (fun c _ c' _ hn y₁ h1 h2 => RR_disj hσ hh c.2 c'.2 (fun e => hn (Subtype.ext e)) h1 h2) fun c _ y₁ h1 => ?_
  have h3 : ∀ t : Offs, pt (n := side M h) y₁ t ∈ HO {c.1} h := fun t => (UnR.mem_HO_iff _ hh _).2 (by rw [show bl (n := side M h) (pt (n := side M h) y₁ t) = y₁ from AvP.bl_pt y₁ t]; exact h1)
  have h4 : kerX (n := side M h) (P.fldV σ (glu n σ w) y v h) (P.fldV σ (glu n σ w) y v (h + 1)) y₁ = kerX (n := side M h) (P.fldC n c.1 y (w c) h) (P.fldC n c.1 y (w c) (h + 1)) y₁ :=
    kerX_agd ((fld_RR hσ c h hh.le).1 y₁ h1) fun t => (fld_HO hσ hh c).1 _ (h3 t)
  rw [h4]

end FsP

end

end PaperLean

/-! ## Part D: the constants, the unit lattice, `FactS` and `FactU` -/

open Finset MeasureTheory
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

namespace FsP

open NewLeanP5 (dT)

variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {h n : ℕ} {σ : Fam g}

/-! ## the constants -/

theorem LL_succ [LamR] {A : RBase} {K cR : ℝ} (hP : P.Good A K cR 1) (i : ℕ) : P.LL (i + 1) ≤ P.LL i + 1 := by
  rw [GeP.LL_eq hP, GeP.LL_eq hP]
  have h1 := GeP.log_sqrt5
  have h2 : 0 ≤ Real.log (Real.sqrt 5) := Real.log_nonneg (Real.one_le_sqrt.2 (by norm_num))
  have h3 : ((g.N - i : ℕ) : ℝ) ≤ ((g.N - (i + 1) : ℕ) : ℝ) + 1 := by exact_mod_cast (show g.N - i ≤ g.N - (i + 1) + 1 by omega)
  nlinarith

/-- the balls of the centres are smaller than the cubes of the height below. -/
theorem s_le_rh [LamR] {A : RBase} {K cR : ℝ} (hK : 1 ≤ K) (hP : P.Good A K cR 1) (i : ℕ) (hi : i + 1 < g.N) : P.s (i + 1) ≤ P.rh (i + 1) := by
  have h1 := hP.rh_up (i + 1 + 1) (by omega) (by omega)
  have h2 := hP.rh_low (i + 1) (by omega) (by omega)
  have h3 := LL_succ hP (i + 1)
  have h4 := GeP.LL_ge hP (show i + 1 ≤ g.N by omega)
  have h5 : (P.rh (i + 1 + 1) : ℝ) ≤ 4 * P.rh (i + 1) := by nlinarith
  have h6 : P.rh (i + 1 + 1) ≤ 4 * P.rh (i + 1) := by exact_mod_cast h5
  rw [hP.s_eq]
  omega

end FsP

/-- **the factor of a joint structure at a step** is the product of the factors of its components, times the windows of the live sites. -/
theorem factS [LamR] : FactS := by
  intro δ Mc gM k hδ hMc h0 h1 F1 F3 hol
  obtain ⟨Cc, _, HC⟩ := cenLaw δ Mc gM k hδ hMc h0 h1 F1 hol
  refine ⟨1, 1, 1, one_pos, le_rfl, le_rfl, one_pos, 1, one_pos, fun A hA e1 e2 _ e4 _ κ₁ ε _ _ => ⟨1, 100, le_rfl, by norm_num, fun K hK => ?_⟩⟩
  have hK0 : 0 < K := by linarith
  have hk2 : 0 < A.k.c₂ := A.k.c₂_pos
  refine ⟨A.k.c₂ / K, by positivity, fun cR hcR hcR' => ⟨min (min 1 A.k.c₂) (1 * cR), by positivity, fun M κ _ g P hG => ?_⟩⟩
  have hη0 : 0 < min (min 1 A.k.c₂) (1 * cR) := by positivity
  have hη1 : min (min 1 A.k.c₂) (1 * cR) ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hKc : K * cR ≤ A.k.c₂ := by rw [le_div_iff₀ hK0] at hcR'; linarith
  have hG1 : P.Good A K cR 1 := TyR.Good_mono hη0 hη1 hG
  have hR : ∀ h, h < g.N → FsP.Rd P h := by
    intro h hh
    have hcen := (ScP.step_ok hG hη0 hη1 hK hcR hKc ((min_le_left _ _).trans (min_le_right _ _)) one_pos (min_le_right _ _) hh).1
    rw [e1, e2, e4] at hcen
    exact (HC M g.N h (P.s h) hh P.p P.c₇ hcen).2.1
  intro n hN σ hσ y w v
  refine ⟨fun h hh => FsP.thS_fam hσ (by omega) (hR h (by omega)) hG.pav (FsP.s_le_rh (by linarith) hG1) K, fun h hh => FsP.kC_fam hσ (by omega)⟩

namespace FsP

open NewLeanP5 (dT)

variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {h n : ℕ} {σ : Fam g}

/-! ## the unit lattice -/

/-- the corners of an element are within the distance 2 of one point. -/
theorem crn_near {m : ℕ} [NeZero m] (e : EC m) : ∃ p : Si m, ∀ z ∈ crn e, dT z p ≤ 2 := by
  have hs : ∀ x : Si m, dT x x ≤ 0 := fun x => by rw [MiP.dT_self]
  have h1 : ∀ (x : Si m) μ, dT (x + ev m μ) x ≤ 1 := fun x μ => by rw [MiP.dT_comm]; exact MiP.dT_ev1 x μ
  rcases e with x | b | q
  · exact ⟨x, fun z hz => by rw [mem_singleton.1 hz]; exact (hs x).trans (by norm_num)⟩
  · refine ⟨b.1, fun z hz => ?_⟩
    rcases mem_insert.1 hz with rfl | hz
    · exact (hs _).trans (by norm_num)
    · rw [mem_singleton.1 hz]; exact (h1 _ _).trans (by norm_num)
  · refine ⟨q.1, fun z hz => ?_⟩
    rcases mem_insert.1 hz with rfl | hz
    · exact (hs _).trans (by norm_num)
    rcases mem_insert.1 hz with rfl | hz
    · exact (h1 _ _).trans (by norm_num)
    rcases mem_insert.1 hz with rfl | hz
    · exact (h1 _ _).trans (by norm_num)
    · rw [mem_singleton.1 hz]
      exact (MiP.dT_tri _ (q.1 + ev m q.2.1.1) _).trans (add_le_add (h1 _ _) (h1 _ _))

theorem mem_ovR0 (c : Str g.p) (x : Si (side M 0)) : x ∈ ovR 0 c ↔ x ∈ c.RN g.N g.bx g.ρf := ScP.mem_flt.trans ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩

/-- an element of the unit lattice touches the region of one component only. -/
theorem crn_one (hσ : IsFam g σ) (hw : g.ρw = 4 * g.r) {c c' : Str g.p} (hc : c ∈ σ) (hc' : c' ∈ σ) (hn : c ≠ c') {e : EC (side M 0)} {z z' : Si (side M 0)} (hz : z ∈ crn e) (hz' : z' ∈ crn e) (h1 : z ∈ ovR 0 c) (h2 : z' ∈ ovR 0 c') : False := by
  obtain ⟨p, hp⟩ := crn_near e
  have a1 : (z : Si M) ∈ c.WW g := SbP.RN_WW c ((mem_ovR0 c z).1 h1)
  have a2 : (z' : Si M) ∈ c'.WW g := SbP.RN_WW c' ((mem_ovR0 c' z').1 h2)
  have a3 : dT z z' ≤ 4 := (MiP.dT_tri z p z').trans (add_le_add (hp z hz) ((MiP.dT_comm p z').trans_le (hp z' hz')))
  have a4 : (z : Si M) ∈ c'.WW g := by
    refine (SbP.mem_enl _ _ _).2 ⟨z', (mem_ovR0 c' z').1 h2, ?_⟩
    have := g.r_pos
    have a5 : dT (M := M) z z' ≤ 4 := a3
    omega
  have a6 := hσ.2 c hc c' hc' hn z a1 z a4
  exact Nat.not_lt_zero _ (a6.trans_eq (MiP.dT_self (n := M) z))

theorem arg_exp_le (θ : ℝ) : |Complex.arg ((Circle.exp θ : Circle) : ℂ)| ≤ |θ| := by
  by_cases h : |θ| < Real.pi
  · rw [Circle.arg_exp (abs_lt.1 h).1 (abs_lt.1 h).2.le]
  · exact (Complex.abs_arg_le_pi _).trans (not_lt.1 h)

theorem exp_sub_le (θ : ℝ) : ‖((Circle.exp θ : Circle) : ℂ) - 1‖ ≤ |θ| := by
  rw [Circle.coe_exp, mul_comm]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

theorem four_le {a b c d r : ℝ} (h1 : |a| ≤ r) (h2 : |b| ≤ r) (h3 : |c| ≤ r) (h4 : |d| ≤ r) : |a + b - c - d| ≤ 4 * r := by
  rw [abs_le] at *
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]

/-- **small labels satisfy the conditions**: at an element whose labels are at most `Pw`. -/
theorem small_cdc {Pw t : ℝ} (he : 0 < P.p.eh 0) (h1 : 1 ≤ Pw) (h2 : 4 * Pw ≤ t) (h3 : P.p.xh 0 + P.p.eh 0 * Pw ≤ 1) (h4 : Real.sqrt (P.p.eh 0) ≤ P.p.xh 0) (x : NewLeanP5.A0Var M → ℝ) (hx : ∀ u, -P.rho < x (Sum.inl u))
    (e : EC (side M 0)) (hs : ∀ z ∈ crn e, |x (Sum.inl z)| ≤ Pw ∧ ∀ μ, |x (Sum.inr (z, μ))| ≤ Pw) : P.cdc 0 t (conf (P.p.eh 0) P.rho x) e := by
  have hxh : 0 ≤ P.p.xh 0 := (Real.sqrt_nonneg _).trans h4
  have hxh1 : P.p.xh 0 ≤ 1 := by have : 0 ≤ P.p.eh 0 * Pw := by positivity
                                 linarith
  have hr : P.p.eh 0 * P.rho = P.p.xh 0 := mul_div_cancel₀ _ he.ne'
  have hr0 : 0 ≤ P.rho := div_nonneg hxh he.le
  rcases e with z | b | q
  · have a1 := (hs z (mem_singleton_self z)).1
    show P.p.cndX 0 t (conf (P.p.eh 0) P.rho x) z
    unfold Par.cndX
    rw [if_pos h4]
    have a2 : ‖(conf (P.p.eh 0) P.rho x).1 z‖ - P.p.xh 0 / P.p.eh 0 = x (Sum.inl z) := by
      show ‖((P.rho + x (Sum.inl z) : ℝ) : ℂ)‖ - P.rho = _
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [hx z])]; ring
    refine (congrArg (fun r : ℝ => P.p.xh 0 * |r|) a2).trans_le ?_
    calc P.p.xh 0 * |x (Sum.inl z)| ≤ 1 * Pw := mul_le_mul hxh1 a1 (abs_nonneg _) zero_le_one
      _ ≤ t := by linarith
  · have a1 := (hs b.1 (mem_insert_self _ _)).1
    have a2 := (hs b.1 (mem_insert_self _ _)).2 b.2
    have a3 := (hs (b.1 + ev _ b.2) (mem_insert_of_mem (mem_singleton_self _))).1
    show ‖((Circle.exp (P.p.eh 0 * x (Sum.inr b)) : Circle) : ℂ) * ((P.rho + x (Sum.inl (b.1 + ev _ b.2)) : ℝ) : ℂ) - ((P.rho + x (Sum.inl b.1) : ℝ) : ℂ)‖ ≤ t
    set E : ℂ := ((Circle.exp (P.p.eh 0 * x (Sum.inr b)) : Circle) : ℂ) with hE
    have hE1 : ‖E‖ = 1 := Circle.norm_coe _
    have a4 : ‖E - 1‖ ≤ P.p.eh 0 * Pw := by
      refine (exp_sub_le _).trans ?_
      rw [abs_mul, abs_of_pos he]; exact mul_le_mul_of_nonneg_left a2 he.le
    have a5 : E * ((P.rho + x (Sum.inl (b.1 + ev _ b.2)) : ℝ) : ℂ) - ((P.rho + x (Sum.inl b.1) : ℝ) : ℂ) = (E - 1) * (P.rho : ℂ) + E * ((x (Sum.inl (b.1 + ev _ b.2)) : ℝ) : ℂ) - ((x (Sum.inl b.1) : ℝ) : ℂ) := by push_cast; ring
    rw [a5]
    refine (norm_sub_le _ _).trans ?_
    refine (add_le_add_left (norm_add_le _ _) _).trans ?_
    rw [norm_mul, norm_mul, hE1, one_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hr0]
    have a6 : ‖E - 1‖ * P.rho ≤ Pw := by
      calc ‖E - 1‖ * P.rho ≤ P.p.eh 0 * Pw * P.rho := mul_le_mul_of_nonneg_right a4 hr0
        _ = P.p.xh 0 * Pw := by rw [← hr]; ring
        _ ≤ 1 * Pw := mul_le_mul_of_nonneg_right hxh1 (by linarith)
        _ = Pw := one_mul _
    have a7 : ‖x (Sum.inl (b.1 + ev _ b.2))‖ ≤ Pw := a3
    have a8 : ‖x (Sum.inl b.1)‖ ≤ Pw := a1
    linarith
  · have a1 := (hs q.1 (mem_insert_self _ _)).2 q.2.1.1
    have a2 := (hs q.1 (mem_insert_self _ _)).2 q.2.1.2
    have a3 := (hs (q.1 + ev _ q.2.1.1) (mem_insert_of_mem (mem_insert_self _ _))).2 q.2.1.2
    have a4 := (hs (q.1 + ev _ q.2.1.2) (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))).2 q.2.1.1
    show |Complex.arg (plaqU (cl (conf (P.p.eh 0) P.rho x).2) q)| / P.p.eh 0 ≤ t
    have a5 : plaqU (cl (conf (P.p.eh 0) P.rho x).2) q = ((Circle.exp (P.p.eh 0 * (x (Sum.inr (q.1, q.2.1.1)) + x (Sum.inr (q.1 + ev _ q.2.1.1, q.2.1.2)) - x (Sum.inr (q.1 + ev _ q.2.1.2, q.2.1.1)) - x (Sum.inr (q.1, q.2.1.2)))) : Circle) : ℂ) := by
      rw [mul_sub, mul_sub, mul_add, sub_eq_add_neg, sub_eq_add_neg, Circle.exp_add, Circle.exp_add, Circle.exp_add, Circle.exp_neg, Circle.exp_neg, Circle.coe_mul, Circle.coe_mul, Circle.coe_mul, Circle.coe_inv, Circle.coe_inv]
      rfl
    rw [a5, div_le_iff₀ he]
    refine (arg_exp_le _).trans ?_
    rw [abs_mul, abs_of_pos he, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ he.le
    exact (four_le a1 a3 a4 a2).trans h2

end FsP

/-- **the conditions left on the unit lattice** are those of the components. -/
theorem factU [LamR] : FactU := by
  refine GeP.rlem_of _ ?_
  intro A K cR M κ _ g P hK hP n hN Pw h1 h2 h3 h4 σ hσ x hx _ hs
  have he : 0 < P.p.eh 0 := ScP.eh_pos hP 0
  have hh : 0 < g.N := by omega
  have hRN : (Str.joinF σ).RN g.N g.bx g.ρf = σ.biUnion fun c => c.RN g.N g.bx g.ρf := (SbP.fam_all σ hσ).2.2.1
  have hD : ∀ c : Str g.p, Dps c 0 ⊆ ovR 0 c := fun c z hz => by
    refine (FsP.mem_ovR0 c z).2 (mem_union_left _ ?_)
    have := FsP.Dps_sub c hh hz
    rwa [GeP.RR_single] at this
  unfold RPar.omW
  refine (FsP.ind_prod (B := fun c : ↥σ => ∀ e : EC (side M 0), Disjoint (crn e) (Dps c.1 0) → ¬ Disjoint (crn e) (ovR 0 c.1) → P.cdc 0 (2 * K * P.pk 1) (conf (P.p.eh 0) P.rho x) e) ?_).trans (prod_congr rfl fun c _ => by unfold RPar.uC; congr)
  constructor
  · intro H c e a1 a2
    refine H e (disjoint_left.2 fun z b1 b2 => ?_)
    obtain ⟨c', hc', b3⟩ := (FsP.Dps_fam hσ hh z).1 b2
    by_cases hn : c.1 = c'
    · subst hn; exact disjoint_left.1 a1 b1 b3
    · obtain ⟨z', b4, b5⟩ := not_disjoint_iff.1 a2
      exact FsP.crn_one hσ hP.ρw_eq c.2 hc' hn b4 b1 b5 (hD c' b3)
  · intro H e a1
    by_cases a2 : ∃ c : ↥σ, ¬ Disjoint (crn e) (ovR 0 c.1)
    · obtain ⟨c, a3⟩ := a2
      exact H c e (disjoint_left.2 fun z b1 b2 => disjoint_left.1 a1 b1 ((FsP.Dps_fam hσ hh z).2 ⟨c.1, c.2, b2⟩)) a3
    · refine FsP.small_cdc he h1 h2 h3 h4 x hx e fun z hz => ?_
      have a3 : (z : Si M) ∉ (Str.joinF σ).RN g.N g.bx g.ρf := by
        rw [hRN]
        intro hm
        obtain ⟨c, hc, hm⟩ := mem_biUnion.1 hm
        exact a2 ⟨⟨c, hc⟩, not_disjoint_iff.2 ⟨z, hz, (FsP.mem_ovR0 c z).2 hm⟩⟩
      exact ⟨hs _ fun hu => a3 (ScP.mem_flt.1 hu).2, fun μ => hs _ fun hu => a3 (ScP.mem_flt.1 hu).2⟩

end

end PaperLean

#print axioms PaperLean.factS
#print axioms PaperLean.factU

