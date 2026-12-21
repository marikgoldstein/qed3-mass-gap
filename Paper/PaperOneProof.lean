import PaperOne
import PaperPolyProof

/-!
# Proof of the one-point theorem `OnePoint` (prover L10, 12-21)

From `TruncBound` and `TruncLinear` (hypotheses of `onePoint`); the calculus of the norms, the merging lemma and the ratio of partition functions come from `PaperPolyProof`.
A clusters and regrouping, B, C sums over trees, D, E the merging number of a polymer, F, G, H the norm of the activity of a polymer, I numerator and denominator, J, K assembly.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! Part A: clusters of finite sets for a symmetric relation, and the regrouping of the cumulant expansion into a polymer gas -/

open Finset
open scoped BigOperators Classical

namespace PaperLean
namespace OnP

noncomputable section

section Cluster

variable {P : Type} (J : P → P → Prop)

/-- reached inside `X` by steps of joined pieces. -/
def Rch (X : Finset P) (p q : P) : Prop := Relation.ReflTransGen (fun a b => a ∈ X ∧ b ∈ X ∧ J a b) p q

/-- the cluster of `p` in `X`. -/
def clus (X : Finset P) (p : P) : Finset P := X.filter fun q => Rch J X p q

/-- the clusters of `X`. -/
def cl (X : Finset P) : Finset (Finset P) := X.image (clus J X)

variable {J}

theorem Rch.symm (hs : ∀ a b, J a b → J b a) {X : Finset P} {p q : P} (h : Rch J X p q) : Rch J X q p := by
  have : Std.Symm (fun a b : P => a ∈ X ∧ b ∈ X ∧ J a b) := ⟨fun _ _ h => ⟨h.2.1, h.1, hs _ _ h.2.2⟩⟩
  exact Relation.ReflTransGen.stdSymm.symm _ _ h

theorem Rch.mono {X Y : Finset P} (hXY : X ⊆ Y) {p q : P} (h : Rch J X p q) : Rch J Y p q :=
  Relation.ReflTransGen.mono (r := fun a b => a ∈ X ∧ b ∈ X ∧ J a b) (p := fun a b => a ∈ Y ∧ b ∈ Y ∧ J a b)
    (fun _ _ h => ⟨hXY h.1, hXY h.2.1, h.2.2⟩) _ _ h

theorem mem_clus {X : Finset P} {p q : P} : q ∈ clus J X p ↔ q ∈ X ∧ Rch J X p q := Finset.mem_filter

/-- a set without joined pairs to the rest of `X` is not left. -/
theorem Rch.stay {X c : Finset P} (hsep : ∀ a ∈ c, ∀ b ∈ X, b ∉ c → ¬ J a b) {p q : P} (hp : p ∈ c) (h : Rch J X p q) : q ∈ c ∧ Rch J c p q := by
  induction h with
  | refl => exact ⟨hp, Relation.ReflTransGen.refl⟩
  | @tail a b _ hab ih =>
    have hb : b ∈ c := by
      by_contra hb
      exact hsep a ih.1 b hab.2.1 hb hab.2.2
    exact ⟨hb, ih.2.tail ⟨ih.1, hb, hab.2.2⟩⟩

theorem clus_eq (hs : ∀ a b, J a b → J b a) {X : Finset P} {p q : P} (h : q ∈ clus J X p) : clus J X q = clus J X p := by
  have h1 := (mem_clus.1 h).2
  ext r
  rw [mem_clus, mem_clus]
  exact and_congr_right fun _ => ⟨fun h2 => h1.trans h2, fun h2 => (h1.symm hs).trans h2⟩

theorem self_mem_clus {X : Finset P} {p : P} (hp : p ∈ X) : p ∈ clus J X p := mem_clus.2 ⟨hp, Relation.ReflTransGen.refl⟩

theorem clus_mem {X : Finset P} {p : P} (hp : p ∈ X) : clus J X p ∈ cl J X := Finset.mem_image_of_mem _ hp

theorem cl_eq_clus (hs : ∀ a b, J a b → J b a) {X c : Finset P} (hc : c ∈ cl J X) {p : P} (hp : p ∈ c) : c = clus J X p := by
  obtain ⟨q, _, rfl⟩ := Finset.mem_image.1 hc
  exact (clus_eq hs hp).symm

theorem cl_subset {X c : Finset P} (hc : c ∈ cl J X) : c ⊆ X := by
  obtain ⟨q, _, rfl⟩ := Finset.mem_image.1 hc
  exact Finset.filter_subset _ _

theorem cl_part (hs : ∀ a b, J a b → J b a) (X : Finset P) : PolymerGas.IsPart X (cl J X) := by
  refine ⟨fun c hc => ?_, fun c hc c' hc' hne => ?_, ?_⟩
  · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hc
    exact ⟨q, self_mem_clus hq⟩
  · rw [Finset.disjoint_left]
    intro p hp hp'
    exact hne ((cl_eq_clus hs hc hp).trans (cl_eq_clus hs hc' hp').symm)
  · ext p
    rw [Finset.mem_biUnion]
    exact ⟨fun ⟨c, hc, hp⟩ => cl_subset hc hp, fun hp => ⟨_, clus_mem hp, self_mem_clus hp⟩⟩

theorem cl_union (hs : ∀ a b, J a b → J b a) (X : Finset P) : (cl J X).biUnion id = X := (cl_part hs X).2.2

theorem cl_sep (hs : ∀ a b, J a b → J b a) {X c c' : Finset P} (hc : c ∈ cl J X) (hc' : c' ∈ cl J X) (hne : c ≠ c') {p p' : P} (hp : p ∈ c)
    (hp' : p' ∈ c') : ¬ J p p' := by
  intro h
  refine hne ((cl_eq_clus hs hc hp).trans ?_)
  have h1 : p' ∈ clus J X p := mem_clus.2 ⟨cl_subset hc' hp', Relation.ReflTransGen.single ⟨cl_subset hc hp, cl_subset hc' hp', h⟩⟩
  rw [← clus_eq hs h1]
  exact (cl_eq_clus hs hc' hp').symm

theorem cl_conn (hs : ∀ a b, J a b → J b a) {X c : Finset P} (hc : c ∈ cl J X) {p q : P} (hp : p ∈ c) (hq : q ∈ c) : Rch J c p q := by
  have h1 : Rch J X p q := by
    rw [cl_eq_clus hs hc hp] at hq
    exact (mem_clus.1 hq).2
  refine (h1.stay (fun a ha b hb hbc hab => hbc ?_) hp).2
  rw [cl_eq_clus hs hc ha]
  exact mem_clus.2 ⟨hb, Relation.ReflTransGen.single ⟨cl_subset hc ha, hb, hab⟩⟩

/-- the clusters are the only partition into connected sets without joined pairs between them. -/
theorem cl_unique {X : Finset P} {A : Finset (Finset P)} (hA : PolymerGas.IsPart X A)
    (hsep : ∀ c ∈ A, ∀ c' ∈ A, c ≠ c' → ∀ p ∈ c, ∀ p' ∈ c', ¬ J p p') (hconn : ∀ c ∈ A, ∀ p ∈ c, ∀ q ∈ c, Rch J c p q) : cl J X = A := by
  have key : ∀ c ∈ A, ∀ p ∈ c, clus J X p = c := by
    intro c hc p hp
    ext q
    rw [mem_clus]
    constructor
    · rintro ⟨_, h⟩
      refine (h.stay (fun a ha b hb hbc => ?_) hp).1
      obtain ⟨c', hc', hbc'⟩ := hA.exists_mem hb
      exact hsep c hc c' hc' (fun h => hbc (h ▸ hbc')) a ha b hbc'
    · intro hq
      exact ⟨hA.subset hc hq, (hconn c hc p hp q hq).mono (hA.subset hc)⟩
  ext c
  constructor
  · intro hc
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hc
    obtain ⟨c, hc, hpc⟩ := hA.exists_mem hp
    rw [key c hc p hpc]
    exact hc
  · intro hc
    obtain ⟨p, hp⟩ := hA.1 c hc
    rw [← key c hc p hp]
    exact clus_mem (hA.subset hc hp)

/-- the clusters of a union of clusters. -/
theorem cl_biUnion (hs : ∀ a b, J a b → J b a) {X : Finset P} {B : Finset (Finset P)} (hB : B ⊆ cl J X) : cl J (B.biUnion id) = B :=
  cl_unique ⟨fun c hc => (cl_part hs X).1 c (hB hc), fun c hc c' hc' h => (cl_part hs X).2.1 c (hB hc) c' (hB hc') h, rfl⟩
    (fun _ hc _ hc' hne _ hp _ hp' => cl_sep hs (hB hc) (hB hc') hne hp hp') fun _ hc _ hp _ hq => cl_conn hs (hB hc) hp hq

variable (J)

/-- two polymers are incompatible. -/
def inc (X Y : Finset P) : Prop := X = Y ∨ ∃ p ∈ X, ∃ p' ∈ Y, J p p'

variable {J}

theorem inc_refl (X : Finset P) : inc J X X := Or.inl rfl

theorem inc_symm (hs : ∀ a b, J a b → J b a) (X Y : Finset P) (h : inc J X Y) : inc J Y X := by
  rcases h with h | ⟨p, hp, p', hp', h⟩
  · exact Or.inl h.symm
  · exact Or.inr ⟨p', hp', p, hp, hs _ _ h⟩

variable (J)

/-- the truncated moment of a set of pieces over its clusters. -/
def zeta (m : Finset P → ℂ) (Y : Finset P) : ℂ := PolymerGas.cumOf (fun B : Finset (Finset P) => m (B.biUnion id)) (cl J Y)

variable {J}

/-- **Regrouping**: the sum of the moments of all subsets is the partition function of the gas of polymers. -/
theorem regroup (hr : ∀ a, J a a) (hs : ∀ a b, J a b → J b a) (m : Finset P → ℂ) (hm : m ∅ = 1) (Λ : Finset P) :
    ∑ X ∈ Λ.powerset, m X = ∑ A ∈ (Λ.powerset.erase ∅).powerset, if NmP.Cp (inc J) A then ∏ Y ∈ A, zeta J m Y else 0 := by
  have h1 : ∀ X ∈ Λ.powerset, m X = ∑ PP ∈ PolymerGas.setParts (cl J X),
      ∏ B ∈ PP, PolymerGas.cumOf (fun B : Finset (Finset P) => m (B.biUnion id)) B := by
    intro X _
    rw [← PolymerGas.moment_cumulant (fun B : Finset (Finset P) => m (B.biUnion id)) (by simpa using hm) (cl J X), cl_union hs]
  rw [Finset.sum_congr rfl h1, Finset.sum_sigma', ← Finset.sum_filter]
  have hcl : ∀ (X : Finset P) (PP : Finset (Finset (Finset P))), PP ∈ PolymerGas.setParts (cl J X) → ∀ B ∈ PP, cl J (B.biUnion id) = B :=
    fun X PP hPP B hB => cl_biUnion hs ((PolymerGas.mem_setParts.1 hPP).subset hB)
  have hcp : ∀ A : Finset (Finset P), NmP.Cp (inc J) A → (∀ Y ∈ A, Y.Nonempty) → cl J (A.biUnion id) = (A.image (cl J)).biUnion id := by
    intro A hA hne
    refine cl_unique ⟨fun c hc => ?_, fun c hc c' hc' h => ?_, ?_⟩ (fun c hc c' hc' h p hp p' hp' hJ => ?_) (fun c hc p hp q hq => ?_)
    · obtain ⟨_, hB, hc⟩ := Finset.mem_biUnion.1 hc
      obtain ⟨Y, _, rfl⟩ := Finset.mem_image.1 hB
      exact (cl_part hs Y).1 c hc
    · obtain ⟨_, hB, hc⟩ := Finset.mem_biUnion.1 hc
      obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.1 hB
      obtain ⟨_, hB', hc'⟩ := Finset.mem_biUnion.1 hc'
      obtain ⟨Y', hY', rfl⟩ := Finset.mem_image.1 hB'
      by_cases e : Y = Y'
      · subst e
        exact (cl_part hs Y).2.1 c hc c' hc' h
      · rw [Finset.disjoint_left]
        intro p hp hp'
        exact hA Y hY Y' hY' e (Or.inr ⟨p, cl_subset hc hp, p, cl_subset hc' hp', hr p⟩)
    · ext p
      simp only [Finset.mem_biUnion, Finset.mem_image, id]
      constructor
      · rintro ⟨c, ⟨_, ⟨Y, hY, rfl⟩, hc⟩, hp⟩
        exact ⟨Y, hY, cl_subset hc hp⟩
      · rintro ⟨Y, hY, hp⟩
        exact ⟨_, ⟨_, ⟨Y, hY, rfl⟩, clus_mem hp⟩, self_mem_clus hp⟩
    · obtain ⟨_, hB, hc⟩ := Finset.mem_biUnion.1 hc
      obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.1 hB
      obtain ⟨_, hB', hc'⟩ := Finset.mem_biUnion.1 hc'
      obtain ⟨Y', hY', rfl⟩ := Finset.mem_image.1 hB'
      by_cases e : Y = Y'
      · subst e
        exact cl_sep hs hc hc' h hp hp' hJ
      · exact hA Y hY Y' hY' e (Or.inr ⟨p, cl_subset hc hp, p', cl_subset hc' hp', hJ⟩)
    · obtain ⟨_, hB, hc⟩ := Finset.mem_biUnion.1 hc
      obtain ⟨Y, _, rfl⟩ := Finset.mem_image.1 hB
      exact cl_conn hs hc hp hq
  refine Finset.sum_bij' (fun x _ => x.2.image fun B => B.biUnion id) (fun A _ => ⟨A.biUnion id, A.image (cl J)⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨X, PP⟩ hx
    obtain ⟨hX, hPP⟩ := Finset.mem_sigma.1 hx
    have hP := PolymerGas.mem_setParts.1 hPP
    simp only at hX hPP hP ⊢
    refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 fun Y hY => ?_, fun Y hY Y' hY' hne hinc => ?_⟩
    · obtain ⟨B, hB, rfl⟩ := Finset.mem_image.1 hY
      refine Finset.mem_erase.2 ⟨?_, Finset.mem_powerset.2 ?_⟩
      · obtain ⟨c, hc⟩ := hP.1 B hB
        obtain ⟨p, hp⟩ := (cl_part hs X).1 c (hP.subset hB hc)
        exact Finset.ne_empty_of_mem (Finset.mem_biUnion.2 ⟨c, hc, hp⟩)
      · intro p hp
        obtain ⟨c, hc, hp⟩ := Finset.mem_biUnion.1 hp
        exact Finset.mem_powerset.1 hX (cl_subset (hP.subset hB hc) hp)
    · obtain ⟨B, hB, rfl⟩ := Finset.mem_image.1 hY
      obtain ⟨B', hB', rfl⟩ := Finset.mem_image.1 hY'
      have hBB : B ≠ B' := fun h => hne (by rw [h])
      rcases hinc with h | ⟨p, hp, p', hp', h⟩
      · exact hne h
      · obtain ⟨c, hc, hp⟩ := Finset.mem_biUnion.1 hp
        obtain ⟨c', hc', hp'⟩ := Finset.mem_biUnion.1 hp'
        refine cl_sep hs (hP.subset hB hc) (hP.subset hB' hc') (fun e => ?_) hp hp' h
        exact Finset.disjoint_left.1 (hP.2.1 B hB B' hB' hBB) hc (e ▸ hc')
  · intro A hA
    obtain ⟨hA1, hA2⟩ := Finset.mem_filter.1 hA
    have hA1 := Finset.mem_powerset.1 hA1
    have hne : ∀ Y ∈ A, Y.Nonempty := fun Y hY => Finset.nonempty_iff_ne_empty.2 (Finset.mem_erase.1 (hA1 hY)).1
    refine Finset.mem_sigma.2 ⟨Finset.mem_powerset.2 fun p hp => ?_, PolymerGas.mem_setParts.2 ⟨fun B hB => ?_, fun B hB B' hB' h => ?_, ?_⟩⟩
    · obtain ⟨Y, hY, hp⟩ := Finset.mem_biUnion.1 hp
      exact Finset.mem_powerset.1 (Finset.mem_erase.1 (hA1 hY)).2 hp
    · obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.1 hB
      obtain ⟨p, hp⟩ := hne Y hY
      exact ⟨_, clus_mem hp⟩
    · obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.1 hB
      obtain ⟨Y', hY', rfl⟩ := Finset.mem_image.1 hB'
      rw [Finset.disjoint_left]
      intro c hc hc'
      obtain ⟨p, hp⟩ := (cl_part hs Y).1 c hc
      exact hA2 Y hY Y' hY' (fun e => h (by rw [e])) (Or.inr ⟨p, cl_subset hc hp, p, cl_subset hc' hp, hr p⟩)
    · have h3 := (hcp A hA2 hne).symm
      convert h3
  · rintro ⟨X, PP⟩ hx
    obtain ⟨hX, hPP⟩ := Finset.mem_sigma.1 hx
    have hP := PolymerGas.mem_setParts.1 hPP
    simp only at hX hPP hP ⊢
    have e1 : (PP.image fun B => B.biUnion id).biUnion id = X := by
      rw [Finset.image_biUnion]
      simp only [id]
      have h3 : PP.biUnion id = cl J X := by
        have h3 := hP.2.2
        convert h3
      conv_rhs => rw [← cl_union hs X, ← h3]
      rw [Finset.biUnion_biUnion]
      rfl
    have e2 : (PP.image fun B => B.biUnion id).image (cl J) = PP := by
      rw [Finset.image_image]
      exact (Finset.image_congr fun B hB => hcl X PP hPP B hB).trans Finset.image_id'
    exact Sigma.ext e1 (heq_of_eq e2)
  · intro A hA
    simp only
    rw [Finset.image_image]
    exact (Finset.image_congr fun Y _ => cl_union hs Y).trans Finset.image_id'
  · rintro ⟨X, PP⟩ hx
    obtain ⟨hX, hPP⟩ := Finset.mem_sigma.1 hx
    simp only at hX hPP ⊢
    rw [Finset.prod_image]
    · refine Finset.prod_congr rfl fun B hB => ?_
      unfold zeta
      rw [hcl X PP hPP B hB]
    · intro B hB B' hB' h
      simp only at h
      rw [← hcl X PP hPP B hB, ← hcl X PP hPP B' hB', h]

end Cluster

/-- the sum of the partition functions with one polymer of a set of mutually incompatible ones. -/
theorem polyZ_add {P Ω : Type} (inc : P → P → Prop) (hs : ∀ X Y, inc X Y → inc Y X) (z : P → Ω → ℂ) (Λ S : Finset P) (hd : Disjoint Λ S)
    (hS : ∀ X ∈ S, ∀ Y ∈ S, inc X Y) (ω : Ω) :
    polyZ inc z (Λ ∪ S) ω = polyZ inc z Λ ω + ∑ Y ∈ S, z Y ω * polyZ inc z (Λ.filter fun X => ¬ inc Y X) ω := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert Y S hY ih =>
    have hd' : Disjoint Λ S := hd.mono_right (Finset.subset_insert _ _)
    have hYΛ : Y ∉ Λ := fun h => Finset.disjoint_left.1 hd h (Finset.mem_insert_self _ _)
    rw [Finset.union_insert, NmP.polyZ_insert inc hs z _ Y (by rw [Finset.mem_union]; tauto) ω,
      ih hd' fun X hX X' hX' => hS X (Finset.mem_insert_of_mem hX) X' (Finset.mem_insert_of_mem hX'), Finset.sum_insert hY]
    have e : (Λ ∪ S).filter (fun X => ¬ inc Y X) = Λ.filter fun X => ¬ inc Y X := by
      have h0 : S.filter (fun X => ¬ inc Y X) = ∅ := Finset.filter_eq_empty_iff.2 fun X hX h =>
        h (hS Y (Finset.mem_insert_self _ _) X (Finset.mem_insert_of_mem hX))
      rw [Finset.filter_union, h0, Finset.union_empty]
    rw [e]
    ring

end

end OnP
end PaperLean

/-! Part B: sums over trees -/

open Finset
open scoped BigOperators Classical

namespace PaperLean
namespace OnP

noncomputable section

section Maj

variable {P Q : Type} [Fintype P] (J : P → P → Prop) (sp : P → Finset Q)

/-- the cubes of a set of pieces. -/
def cu (Y : Finset P) : Finset Q := Y.biUnion sp

omit [Fintype P] in
theorem cu_card (Y : Finset P) : ((cu sp Y).card : ℝ) ≤ ∑ p ∈ Y, ((sp p).card : ℝ) := by
  have h := Finset.card_biUnion_le (s := Y) (t := sp)
  exact_mod_cast h

/-- the majorant of the activity of the polymer `Y`, seen from its piece `p₀` (without the weight of `p₀`). -/
def maj (κ₁ : Sym2 P → ℝ) (κ₂ : Finset P → Finset P → ℝ) (v : P → ℝ) (N : ℕ) (p₀ : P) (Y : Finset P) : ℝ :=
  (∏ p ∈ Y.erase p₀, v p) * (∏ c ∈ cl J Y, PolymerGas.tps κ₁ c) * PolymerGas.rtp κ₂ N (cl J Y) (clus J Y p₀)

variable {J sp}

theorem maj_nonneg {κ₁ : Sym2 P → ℝ} {κ₂ : Finset P → Finset P → ℝ} {v : P → ℝ} (h1 : ∀ e, 0 ≤ κ₁ e) (h2 : ∀ c c', 0 ≤ κ₂ c c') (hv : ∀ p, 0 ≤ v p)
    (N : ℕ) (p₀ : P) (Y : Finset P) : 0 ≤ maj J κ₁ κ₂ v N p₀ Y :=
  mul_nonneg (mul_nonneg (Finset.prod_nonneg fun p _ => hv p) (Finset.prod_nonneg fun c _ => PolymerGas.tps_nonneg κ₁ h1 c))
    (PolymerGas.rtp_nonneg κ₂ h2 N _ _)

/-- the sum over the connected sets that contain a piece. -/
theorem clus_sum {κ₁ : Sym2 P → ℝ} {v : P → ℝ} (h1 : ∀ e, 0 ≤ κ₁ e) (hv : ∀ p, 0 ≤ v p) {δ₁ δ₂ : ℝ} (hδ₂ : 0 ≤ δ₂)
    (hc1 : ∀ p, ∑ p', κ₁ s(p, p') * (v p' * Real.exp (δ₂ * ((sp p').card : ℝ))) * Real.exp (δ₁ * ((sp p').card : ℝ)) ≤ δ₁ * ((sp p).card : ℝ)) (p₀ : P) :
    ∑ c ∈ univ.filter (fun c : Finset P => p₀ ∈ c), (∏ p ∈ c.erase p₀, v p) * PolymerGas.tps κ₁ c * Real.exp (δ₂ * ((cu sp c).card : ℝ)) ≤
      Real.exp ((δ₁ + δ₂) * ((sp p₀).card : ℝ)) := by
  have hb := PolymerGas.rt_bound (fun p p' => κ₁ s(p, p')) (fun p => v p * Real.exp (δ₂ * ((sp p).card : ℝ))) (fun p => δ₁ * ((sp p).card : ℝ))
    (fun _ _ => h1 _) (fun p => mul_nonneg (hv p) (Real.exp_pos _).le) hc1 (Fintype.card P) p₀
  rw [add_mul, Real.exp_add, mul_comm (Real.exp (δ₁ * _))]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (Real.exp_pos (δ₂ * ((sp p₀).card : ℝ))).le)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun c hc => ?_
  have hc := (Finset.mem_filter.1 hc).2
  have h3 := PolymerGas.tps_le_rtp κ₁ h1 (Fintype.card P) c p₀ hc ((Finset.card_le_univ c).trans (Nat.le_succ _))
  have h4 : Real.exp (δ₂ * ((cu sp c).card : ℝ)) ≤ Real.exp (δ₂ * ((sp p₀).card : ℝ)) * ∏ p ∈ c.erase p₀, Real.exp (δ₂ * ((sp p).card : ℝ)) := by
    rw [Finset.mul_prod_erase c (fun p => Real.exp (δ₂ * ((sp p).card : ℝ))) hc, ← Real.exp_sum, ← Finset.mul_sum]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (cu_card sp c) hδ₂)
  have h5 : 0 ≤ ∏ p ∈ c.erase p₀, v p := Finset.prod_nonneg fun p _ => hv p
  calc _ ≤ (∏ p ∈ c.erase p₀, v p) * PolymerGas.rtp (fun a b => κ₁ s(a, b)) (Fintype.card P) c p₀ *
        (Real.exp (δ₂ * ((sp p₀).card : ℝ)) * ∏ p ∈ c.erase p₀, Real.exp (δ₂ * ((sp p).card : ℝ))) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h3 h5) h4 (Real.exp_pos _).le
          (mul_nonneg h5 (PolymerGas.rtp_nonneg _ (fun _ _ => h1 _) _ _ _))
    _ = _ := by rw [Finset.prod_mul_distrib]; ring

/-- **The sum of the majorants** of all polymers that contain a piece. -/
theorem maj_sum (hs : ∀ a b, J a b → J b a) {κ₁ : Sym2 P → ℝ} {κ₂ : Finset P → Finset P → ℝ} {v : P → ℝ} (h1 : ∀ e, 0 ≤ κ₁ e) (h2 : ∀ c c', 0 ≤ κ₂ c c')
    (hv : ∀ p, 0 ≤ v p) {δ₁ δ₂ : ℝ} (hδ₂ : 0 ≤ δ₂)
    (hc1 : ∀ p, ∑ p', κ₁ s(p, p') * (v p' * Real.exp (δ₂ * ((sp p').card : ℝ))) * Real.exp (δ₁ * ((sp p').card : ℝ)) ≤ δ₁ * ((sp p).card : ℝ))
    (hc2 : ∀ c : Finset P, ∑ c' : Finset P, κ₂ c c' * ((∏ p ∈ c', v p) * PolymerGas.tps κ₁ c') * Real.exp (δ₂ * ((cu sp c').card : ℝ)) ≤
      δ₂ * ((cu sp c).card : ℝ)) (N : ℕ) (p₀ : P) :
    ∑ Y ∈ univ.filter (fun Y : Finset P => p₀ ∈ Y), maj J κ₁ κ₂ v N p₀ Y ≤ Real.exp ((δ₁ + δ₂) * ((sp p₀).card : ℝ)) := by
  refine le_trans ?_ (clus_sum h1 hv hδ₂ hc1 p₀)
  set w : Finset P → ℝ := fun c => (∏ p ∈ c, v p) * PolymerGas.tps κ₁ c with hw
  have hw0 : ∀ c, 0 ≤ w c := fun c => mul_nonneg (Finset.prod_nonneg fun p _ => hv p) (PolymerGas.tps_nonneg κ₁ h1 c)
  have hb := PolymerGas.rt_bound κ₂ w (fun c => δ₂ * ((cu sp c).card : ℝ)) h2 hw0 hc2 N
  have hu0 : ∀ c : Finset P, 0 ≤ (∏ p ∈ c.erase p₀, v p) * PolymerGas.tps κ₁ c := fun c =>
    mul_nonneg (Finset.prod_nonneg fun p _ => hv p) (PolymerGas.tps_nonneg κ₁ h1 c)
  refine le_trans ?_ (Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hb c) (hu0 c))
  simp only [Finset.mul_sum]
  rw [Finset.sum_sigma']
  set G : (_ : Finset P) × Finset (Finset P) → ℝ := fun x =>
    (∏ p ∈ x.1.erase p₀, v p) * PolymerGas.tps κ₁ x.1 * ((∏ c ∈ x.2.erase x.1, w c) * PolymerGas.rtp κ₂ N x.2 x.1) with hG
  have e1 : ∀ Y ∈ univ.filter (fun Y : Finset P => p₀ ∈ Y), maj J κ₁ κ₂ v N p₀ Y = G ⟨clus J Y p₀, cl J Y⟩ := by
    intro Y hY
    have hY := (Finset.mem_filter.1 hY).2
    have hc := clus_mem (J := J) hY
    have hpc := self_mem_clus (J := J) hY
    have hpart := cl_part hs Y
    have h3 : ∏ p ∈ Y.erase p₀, v p = (∏ p ∈ (clus J Y p₀).erase p₀, v p) * ∏ c ∈ (cl J Y).erase (clus J Y p₀), ∏ p ∈ c, v p := by
      have h4 : (Y.erase p₀) = ((clus J Y p₀).erase p₀) ∪ ((cl J Y).erase (clus J Y p₀)).biUnion id := by
        ext p
        simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_biUnion, id]
        constructor
        · rintro ⟨hne, hp⟩
          by_cases h : p ∈ clus J Y p₀
          · exact Or.inl ⟨hne, h⟩
          · exact Or.inr ⟨_, ⟨fun e => h (e ▸ self_mem_clus hp), clus_mem hp⟩, self_mem_clus hp⟩
        · rintro (⟨hne, hp⟩ | ⟨c, ⟨hne, hc'⟩, hp⟩)
          · exact ⟨hne, cl_subset hc hp⟩
          · refine ⟨fun e => hne (cl_eq_clus hs hc' (e ▸ hp)), cl_subset hc' hp⟩
      rw [h4, Finset.prod_union, Finset.prod_biUnion]
      · rfl
      · intro c hc c' hc' hne
        exact hpart.2.1 c (Finset.mem_of_mem_erase hc) c' (Finset.mem_of_mem_erase hc') hne
      · rw [Finset.disjoint_left]
        intro p hp hp'
        obtain ⟨c, hc', hp'⟩ := Finset.mem_biUnion.1 hp'
        exact Finset.disjoint_left.1 (hpart.2.1 c (Finset.mem_of_mem_erase hc') _ hc (Finset.ne_of_mem_erase hc')) hp' (Finset.mem_of_mem_erase hp)
    simp only [hG, maj, hw]
    rw [h3, Finset.prod_mul_distrib, ← Finset.mul_prod_erase (cl J Y) (PolymerGas.tps κ₁) hc]
    ring
  rw [Finset.sum_congr rfl e1]
  have hinj : Set.InjOn (fun Y : Finset P => (⟨clus J Y p₀, cl J Y⟩ : (_ : Finset P) × Finset (Finset P))) (univ.filter (fun Y : Finset P => p₀ ∈ Y)) := by
    intro Y _ Y' _ h
    have h' : cl J Y = cl J Y' := congrArg (fun x : (_ : Finset P) × Finset (Finset P) => x.2) h
    rw [← cl_union hs Y, ← cl_union hs Y', h']
  rw [← Finset.sum_image (f := G) hinj]
  have h5 : ∀ x, 0 ≤ G x := fun x => mul_nonneg (hu0 _) (mul_nonneg (Finset.prod_nonneg fun c _ => hw0 c) (PolymerGas.rtp_nonneg κ₂ h2 N _ _))
  refine (Finset.sum_le_sum_of_subset_of_nonneg
    (t := (univ.filter (fun c : Finset P => p₀ ∈ c)).sigma fun c => univ.filter fun A : Finset (Finset P) => c ∈ A) ?_ fun x _ _ => h5 x).trans (le_of_eq ?_)
  · intro x hx
    obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.1 hx
    have hY := (Finset.mem_filter.1 hY).2
    exact Finset.mem_sigma.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, self_mem_clus hY⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, clus_mem hY⟩⟩
  · refine Finset.sum_congr (by congr!) fun x _ => ?_
    simp only [hG]
    congr!

end Maj

end

end OnP
end PaperLean

/-! Part C: the criteria of the tree sums from the growth of balls -/

open Finset
open scoped BigOperators Classical

namespace PaperLean
namespace OnP

noncomputable section

theorem sum_biUnion_le' {ι α : Type} [DecidableEq α] (s : Finset ι) (t : ι → Finset α) (f : α → ℝ) (hf : ∀ a, 0 ≤ f a) :
    ∑ a ∈ s.biUnion t, f a ≤ ∑ i ∈ s, ∑ a ∈ t i, f a := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    have h1 := Finset.sum_union_inter (s₁ := t i) (s₂ := s.biUnion t) (f := f)
    have h2 : 0 ≤ ∑ a ∈ t i ∩ s.biUnion t, f a := Finset.sum_nonneg fun a _ => hf a
    linarith

/-- the sum of an exponential over a set of cubes. -/
def S0 (μ : ℝ) : ℝ := ∑' r : ℕ, (2 * (r : ℝ) + 1) ^ 3 * Real.exp (-μ * r)

theorem S0_summable {μ : ℝ} (hμ : 0 < μ) : Summable fun r : ℕ => (2 * (r : ℝ) + 1) ^ 3 * Real.exp (-μ * r) := by
  have h := fun k => Real.summable_pow_mul_exp_neg_nat_mul k hμ
  refine ((((h 3).mul_left 8).add ((h 2).mul_left 12)).add (((h 1).mul_left 6).add (h 0))).congr fun r => ?_
  ring

theorem S0_nonneg (μ : ℝ) : 0 ≤ S0 μ := tsum_nonneg fun r => mul_nonneg (by positivity) (Real.exp_pos _).le

theorem sum_exp_le {Q : Type} [Fintype Q] {d : Q → Q → ℕ} (hd : Cubes Q d) {μ : ℝ} (hμ : 0 < μ) (q : Q) :
    ∑ q', Real.exp (-μ * (d q q' : ℝ)) ≤ S0 μ := by
  set R := univ.image (d q) with hR
  rw [← Finset.sum_fiberwise_of_maps_to (g := d q) (t := R) fun x _ => Finset.mem_image_of_mem _ (Finset.mem_univ x)]
  refine le_trans (Finset.sum_le_sum fun r _ => ?_) ((S0_summable hμ).sum_le_tsum R fun r _ => mul_nonneg (by positivity) (Real.exp_pos _).le)
  calc ∑ q' ∈ univ.filter (fun q' => d q q' = r), Real.exp (-μ * (d q q' : ℝ)) = ∑ q' ∈ univ.filter (fun q' => d q q' = r), Real.exp (-μ * (r : ℝ)) :=
        Finset.sum_congr rfl fun q' hq' => by rw [(Finset.mem_filter.1 hq').2]
    _ = ((univ.filter (fun q' => d q q' = r)).card : ℝ) * Real.exp (-μ * (r : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        have h1 : (univ.filter (fun q' => d q q' = r)).card ≤ (2 * r + 1) ^ 3 :=
          (Finset.card_le_card fun q' hq' => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hq').2.le⟩).trans (hd.ball q r)
        exact_mod_cast h1

/-- the sum over the objects near a set of cubes. -/
theorem near_sum {Q X : Type} [Fintype Q] [Fintype X] {d : Q → Q → ℕ} (hd : Cubes Q d) (S : X → Finset Q) (h : X → ℝ) (hh : ∀ x, 0 ≤ h x) (ε : ℝ)
    (hε : ∀ q', ∑ x ∈ univ.filter (fun x => q' ∈ S x), h x ≤ ε) (hε0 : 0 ≤ ε) (A : Finset Q) (D : ℕ) :
    ∑ x ∈ univ.filter (fun x => ∃ q ∈ A, ∃ q' ∈ S x, d q q' ≤ D), h x ≤ (A.card : ℝ) * ((2 * (D : ℝ) + 1) ^ 3 * ε) := by
  calc _ ≤ ∑ x, ∑ q ∈ A, ∑ q' ∈ univ.filter (fun q' => d q q' ≤ D), if q' ∈ S x then h x else 0 := by
        rw [Finset.sum_filter]
        refine Finset.sum_le_sum fun x _ => ?_
        have h0 : ∀ q q' : Q, 0 ≤ (if q' ∈ S x then h x else 0) := fun q q' => by split_ifs; exacts [hh x, le_rfl]
        split_ifs with hx
        · obtain ⟨q, hq, q', hq', hd'⟩ := hx
          have h1 := Finset.single_le_sum (f := fun q => ∑ q' ∈ univ.filter (fun q' => d q q' ≤ D), if q' ∈ S x then h x else 0)
            (fun q _ => Finset.sum_nonneg fun q' _ => h0 q q') hq
          have h2 := Finset.single_le_sum (f := fun q' => if q' ∈ S x then h x else 0) (s := univ.filter (fun q' => d q q' ≤ D))
            (fun q' _ => h0 q q') (Finset.mem_filter.2 ⟨Finset.mem_univ _, hd'⟩)
          simp only [hq', ite_true] at h2
          exact h2.trans h1
        · exact Finset.sum_nonneg fun q _ => Finset.sum_nonneg fun q' _ => h0 q q'
    _ = ∑ q ∈ A, ∑ q' ∈ univ.filter (fun q' => d q q' ≤ D), ∑ x ∈ univ.filter (fun x => q' ∈ S x), h x := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun q' _ => (Finset.sum_filter _ _).symm
    _ ≤ ∑ q ∈ A, ((2 * (D : ℝ) + 1) ^ 3 * ε) := by
        refine Finset.sum_le_sum fun q _ => (Finset.sum_le_sum fun q' _ => hε q').trans ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ hε0
        exact_mod_cast hd.ball q D
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

/-- the edge weight between two sets of cubes. -/
def far {Q : Type} (d : Q → Q → ℕ) (K μ : ℝ) (A B : Finset Q) : ℝ := ∑ z ∈ A, ∑ z' ∈ B, K * Real.exp (-μ * (d z z' : ℝ))

theorem far_nonneg {Q : Type} {d : Q → Q → ℕ} {K μ : ℝ} (hK : 0 ≤ K) (A B : Finset Q) : 0 ≤ far d K μ A B :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg hK (Real.exp_pos _).le

theorem le_far {Q : Type} {d : Q → Q → ℕ} {K μ : ℝ} (hK : 0 ≤ K) {A B : Finset Q} {z z' : Q} (hz : z ∈ A) (hz' : z' ∈ B) :
    K * Real.exp (-μ * (d z z' : ℝ)) ≤ far d K μ A B := by
  have h0 : ∀ z z', 0 ≤ K * Real.exp (-μ * (d z z' : ℝ)) := fun _ _ => mul_nonneg hK (Real.exp_pos _).le
  exact (Finset.single_le_sum (f := fun z' => K * Real.exp (-μ * (d z z' : ℝ))) (fun z' _ => h0 z z') hz').trans
    (Finset.single_le_sum (f := fun z => ∑ z' ∈ B, K * Real.exp (-μ * (d z z' : ℝ))) (fun z _ => Finset.sum_nonneg fun z' _ => h0 z z') hz)

theorem far_sum {Q X : Type} [Fintype Q] [Fintype X] {d : Q → Q → ℕ} (hd : Cubes Q d) (S : X → Finset Q) (h : X → ℝ) (ε : ℝ)
    (hε : ∀ q', ∑ x ∈ univ.filter (fun x => q' ∈ S x), h x ≤ ε) (hε0 : 0 ≤ ε) (A : Finset Q) {K μ : ℝ} (hK : 0 ≤ K) (hμ : 0 < μ) :
    ∑ x, far d K μ A (S x) * h x ≤ K * S0 μ * ε * (A.card : ℝ) := by
  calc _ = ∑ z ∈ A, ∑ z', K * Real.exp (-μ * (d z z' : ℝ)) * ∑ x ∈ univ.filter (fun x => z' ∈ S x), h x := by
        have e : ∀ x, far d K μ A (S x) * h x = ∑ z ∈ A, ∑ z', if z' ∈ S x then K * Real.exp (-μ * (d z z' : ℝ)) * h x else 0 := by
          intro x
          unfold far
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [Finset.sum_mul, ← Finset.sum_filter]
          exact Finset.sum_congr (by ext z'; simp) fun _ _ => rfl
        rw [Finset.sum_congr rfl fun x _ => e x, Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z' _ => ?_
        rw [Finset.mul_sum, Finset.sum_filter]
    _ ≤ ∑ z ∈ A, ∑ z', K * Real.exp (-μ * (d z z' : ℝ)) * ε :=
        Finset.sum_le_sum fun z _ => Finset.sum_le_sum fun z' _ => mul_le_mul_of_nonneg_left (hε z') (mul_nonneg hK (Real.exp_pos _).le)
    _ ≤ ∑ _z ∈ A, K * S0 μ * ε := by
        refine Finset.sum_le_sum fun z _ => ?_
        rw [← Finset.sum_mul, ← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (sum_exp_le hd hμ z) hK) hε0
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring

section Crit

variable {P Q : Type} [Fintype P] [Fintype Q] (d : Q → Q → ℕ) (sp : P → Finset Q) (D : ℕ)

/-- joined pieces. -/
def JJ (p p' : P) : Prop := ∃ q ∈ sp p, ∃ q' ∈ sp p', d q q' ≤ D

variable {d sp D}

omit [Fintype P] in
theorem JJ_refl (hd : Cubes Q d) (hne : ∀ p, (sp p).Nonempty) (p : P) : JJ d sp D p p := by
  obtain ⟨q, hq⟩ := hne p
  exact ⟨q, hq, q, hq, by rw [hd.self]; exact Nat.zero_le _⟩

omit [Fintype P] in
theorem JJ_symm (hd : Cubes Q d) (p p' : P) (h : JJ d sp D p p') : JJ d sp D p' p := by
  obtain ⟨q, hq, q', hq', h⟩ := h
  exact ⟨q', hq', q, hq, by rw [hd.symm]; exact h⟩

omit [Fintype P] in
theorem JJ_comm (hd : Cubes Q d) (p p' : P) : JJ d sp D p p' ↔ JJ d sp D p' p := ⟨JJ_symm hd p p', JJ_symm hd p' p⟩

variable (d sp D)

/-- the weight of an edge between joined pieces. -/
def kj (U : ℝ) : Sym2 P → ℝ := Sym2.lift ⟨fun p p' => if JJ d sp D p p' ∨ JJ d sp D p' p then U else 0, fun p p' => by simp only [or_comm]⟩

variable {d sp D}

omit [Fintype P] [Fintype Q] in
theorem kj_nonneg {U : ℝ} (hU : 0 ≤ U) (e : Sym2 P) : 0 ≤ kj d sp D U e := by
  induction e using Sym2.ind with
  | h a b => simp only [kj, Sym2.lift_mk]; split_ifs; exacts [hU, le_rfl]

/-- the sum over the unions near a cube. -/
theorem union_sum (h : Finset P → ℝ) (hh : ∀ c, 0 ≤ h c) (q : Q) :
    ∑ c ∈ univ.filter (fun c : Finset P => q ∈ cu sp c), h c ≤
      ∑ p ∈ univ.filter (fun p => q ∈ sp p), ∑ c ∈ univ.filter (fun c : Finset P => p ∈ c), h c := by
  have h1 : univ.filter (fun c : Finset P => q ∈ cu sp c) ⊆ (univ.filter fun p => q ∈ sp p).biUnion fun p => univ.filter fun c : Finset P => p ∈ c := by
    intro c hc
    obtain ⟨p, hp, hq⟩ := Finset.mem_biUnion.1 (Finset.mem_filter.1 hc).2
    exact Finset.mem_biUnion.2 ⟨p, Finset.mem_filter.2 ⟨Finset.mem_univ _, hq⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hp⟩⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg h1 fun c _ _ => hh c).trans ?_
  exact sum_biUnion_le' _ _ _ fun c => hh c

variable {v : P → ℝ} {ε U K μ : ℝ}

theorem crit1 (hd : Cubes Q d) (hv : ∀ p, 0 ≤ v p) (hU : 0 ≤ U) (hε0 : 0 ≤ ε)
    (hsum : ∀ q, ∑ p ∈ univ.filter (fun p => q ∈ sp p), v p * Real.exp (2 * ((sp p).card : ℝ)) ≤ ε) {δ₁ δ₂ : ℝ} (hδ₁ : δ₁ = U * (2 * (D : ℝ) + 1) ^ 3 * ε)
    (h1 : δ₁ ≤ 1) (h2 : δ₂ ≤ 1) (p : P) :
    ∑ p', kj d sp D U s(p, p') * (v p' * Real.exp (δ₂ * ((sp p').card : ℝ))) * Real.exp (δ₁ * ((sp p').card : ℝ)) ≤ δ₁ * ((sp p).card : ℝ) := by
  have h3 := near_sum hd sp (fun p => v p * Real.exp (2 * ((sp p).card : ℝ))) (fun p => mul_nonneg (hv p) (Real.exp_pos _).le) ε hsum hε0 (sp p) D
  calc _ ≤ ∑ p' ∈ univ.filter (fun p' => ∃ q ∈ sp p, ∃ q' ∈ sp p', d q q' ≤ D), U * (v p' * Real.exp (2 * ((sp p').card : ℝ))) := by
        rw [Finset.sum_filter]
        refine Finset.sum_le_sum fun p' _ => ?_
        have h4 : kj d sp D U s(p, p') = if JJ d sp D p p' then U else 0 := by
          simp only [kj, Sym2.lift_mk]
          exact if_congr ⟨fun h => h.elim id (JJ_symm hd _ _), Or.inl⟩ rfl rfl
        rw [h4]
        by_cases h5 : JJ d sp D p p'
        · rw [ite_eq_left h5, ite_eq_left (show ∃ q ∈ sp p, ∃ q' ∈ sp p', d q q' ≤ D from h5), mul_assoc, mul_assoc]
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (hv p')) hU
          rw [← Real.exp_add]
          refine Real.exp_le_exp.2 ?_
          have h6 : (0 : ℝ) ≤ ((sp p').card : ℝ) := Nat.cast_nonneg _
          nlinarith
        · rw [ite_eq_right h5, ite_eq_right (show ¬ ∃ q ∈ sp p, ∃ q' ∈ sp p', d q q' ≤ D from h5), zero_mul, zero_mul]
    _ ≤ U * (((sp p).card : ℝ) * ((2 * (D : ℝ) + 1) ^ 3 * ε)) := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left h3 hU
    _ = _ := by rw [hδ₁]; ring

/-- the sum of the weights of the connected sets over one cube. -/
theorem clus_near (hv : ∀ p, 0 ≤ v p) (hU : 0 ≤ U)
    (hsum : ∀ q, ∑ p ∈ univ.filter (fun p => q ∈ sp p), v p * Real.exp (2 * ((sp p).card : ℝ)) ≤ ε) {δ₁ δ₂ : ℝ} (hδ₂ : 0 ≤ δ₂)
    (h1 : δ₁ ≤ 1) (h2 : δ₂ ≤ 1)
    (hc1 : ∀ p, ∑ p', kj d sp D U s(p, p') * (v p' * Real.exp (δ₂ * ((sp p').card : ℝ))) * Real.exp (δ₁ * ((sp p').card : ℝ)) ≤ δ₁ * ((sp p).card : ℝ)) (q : Q) :
    ∑ c ∈ univ.filter (fun c : Finset P => q ∈ cu sp c), (∏ p ∈ c, v p) * PolymerGas.tps (kj d sp D U) c * Real.exp (δ₂ * ((cu sp c).card : ℝ)) ≤ ε := by
  refine (union_sum _ (fun c => mul_nonneg (mul_nonneg (Finset.prod_nonneg fun p _ => hv p) (PolymerGas.tps_nonneg _ (kj_nonneg hU) c)) (Real.exp_pos _).le) q).trans ?_
  refine le_trans (Finset.sum_le_sum fun p₀ _ => ?_) (hsum q)
  calc _ = v p₀ * ∑ c ∈ univ.filter (fun c : Finset P => p₀ ∈ c), (∏ p ∈ c.erase p₀, v p) * PolymerGas.tps (kj d sp D U) c * Real.exp (δ₂ * ((cu sp c).card : ℝ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c hc => ?_
        rw [← Finset.mul_prod_erase c v (Finset.mem_filter.1 hc).2]
        ring
    _ ≤ v p₀ * Real.exp ((δ₁ + δ₂) * ((sp p₀).card : ℝ)) := mul_le_mul_of_nonneg_left (clus_sum (kj_nonneg hU) hv hδ₂ hc1 p₀) (hv p₀)
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (hv p₀)
        exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)

/-- **The sum of the majorants**, with the small constants. -/
theorem maj_sum2 (hd : Cubes Q d) (hv : ∀ p, 0 ≤ v p) (hU : 0 ≤ U) (hK : 0 ≤ K) (hμ : 0 < μ) (hε0 : 0 ≤ ε)
    (hsum : ∀ q, ∑ p ∈ univ.filter (fun p => q ∈ sp p), v p * Real.exp (2 * ((sp p).card : ℝ)) ≤ ε)
    (h1 : U * (2 * (D : ℝ) + 1) ^ 3 * ε ≤ 1) (h2 : K * S0 μ * ε ≤ 1) (N : ℕ) (p₀ : P) :
    ∑ Y ∈ univ.filter (fun Y : Finset P => p₀ ∈ Y), maj (JJ d sp D) (kj d sp D U) (fun c c' => far d K μ (cu sp c) (cu sp c')) v N p₀ Y ≤
      Real.exp ((U * (2 * (D : ℝ) + 1) ^ 3 * ε + K * S0 μ * ε) * ((sp p₀).card : ℝ)) := by
  have hδ₂ : 0 ≤ K * S0 μ * ε := mul_nonneg (mul_nonneg hK (S0_nonneg μ)) hε0
  have hc1 := crit1 (D := D) hd hv hU hε0 hsum rfl h1 h2
  refine maj_sum (JJ_symm hd) (kj_nonneg hU) (fun _ _ => far_nonneg hK _ _) hv hδ₂ hc1 (fun c => ?_) N p₀
  have h3 := far_sum hd (cu sp) (fun c' => (∏ p ∈ c', v p) * PolymerGas.tps (kj d sp D U) c' * Real.exp (K * S0 μ * ε * ((cu sp c').card : ℝ))) ε
    (clus_near hv hU hsum hδ₂ h1 h2 hc1) hε0 (cu sp c) hK hμ
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun c' _ => ?_)) h3
  ring

end Crit

end

end OnP
end PaperLean

/-! Part D1: the merging number of a set of cubes, and its bound by a tree -/

open Finset
open scoped BigOperators Classical

namespace PaperLean
namespace OnP

noncomputable section

section Prod

variable {α β : Type} [DecidableEq α]

omit [DecidableEq α] in
theorem prod_ge_one (s : Finset α) (f : α → ℝ) (hf : ∀ a, 1 ≤ f a) : 1 ≤ ∏ a ∈ s, f a :=
  Finset.one_le_prod₀ fun a _ => hf a

theorem prod_union_le (s t : Finset α) (f : α → ℝ) (hf : ∀ a, 1 ≤ f a) : ∏ a ∈ s ∪ t, f a ≤ (∏ a ∈ s, f a) * ∏ a ∈ t, f a := by
  rw [← Finset.prod_union_inter]
  exact le_mul_of_one_le_right (zero_le_one.trans (prod_ge_one _ f hf)) (prod_ge_one _ f hf)

theorem prod_biUnion_le (s : Finset β) (t : β → Finset α) (f : α → ℝ) (hf : ∀ a, 1 ≤ f a) : ∏ a ∈ s.biUnion t, f a ≤ ∏ b ∈ s, ∏ a ∈ t b, f a := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.prod_insert hi]
    exact (prod_union_le _ _ f hf).trans (mul_le_mul_of_nonneg_left ih (zero_le_one.trans (prod_ge_one _ f hf)))

theorem prod_image_le (s : Finset β) (g : β → α) (f : α → ℝ) (hf : ∀ a, 1 ≤ f a) : ∏ a ∈ s.image g, f a ≤ ∏ b ∈ s, f (g b) := by
  have h : s.image g = s.biUnion fun b => {g b} := by
    ext a; simp only [Finset.mem_image, Finset.mem_biUnion, Finset.mem_singleton]
    exact ⟨fun ⟨b, hb, h⟩ => ⟨b, hb, h.symm⟩, fun ⟨b, hb, h⟩ => ⟨b, hb, h.symm⟩⟩
  rw [h]
  refine (prod_biUnion_le s _ f hf).trans (le_of_eq ?_)
  exact Finset.prod_congr rfl fun b _ => Finset.prod_singleton _ _

end Prod

variable {Q : Type}

/-- the graph connects the cubes of the set. -/
def Cn (G : Finset (Q × Q)) (c : Finset Q) : Prop := ∀ q ∈ c, ∀ q' ∈ c, Relation.ReflTransGen (fun x y => (x, y) ∈ G ∨ (y, x) ∈ G) q q'

theorem conn_mono {G G' : Finset (Q × Q)} (h : G ⊆ G') {q q' : Q} (hq : Relation.ReflTransGen (fun x y => (x, y) ∈ G ∨ (y, x) ∈ G) q q') :
    Relation.ReflTransGen (fun x y => (x, y) ∈ G' ∨ (y, x) ∈ G') q q' :=
  Relation.ReflTransGen.mono (r := fun x y => (x, y) ∈ G ∨ (y, x) ∈ G) (p := fun x y => (x, y) ∈ G' ∨ (y, x) ∈ G')
    (fun _ _ h' => h'.imp (fun h1 => h h1) fun h1 => h h1) _ _ hq

/-- connected sets of cubes along a path of indices. -/
theorem conn_family {V : Type} {G : Finset (Q × Q)} (S : V → Finset Q) (I : V → Prop) (R : V → V → Prop) (hS : ∀ v, I v → Cn G (S v))
    (hR : ∀ u v, R u v → I v ∧ ∃ x ∈ S u, ∃ y ∈ S v, (x, y) ∈ G ∨ (y, x) ∈ G) {u v : V} (h : Relation.ReflTransGen R u v) (hu : I u) :
    I v ∧ ∀ x ∈ S u, ∀ y ∈ S v, Relation.ReflTransGen (fun x y => (x, y) ∈ G ∨ (y, x) ∈ G) x y := by
  induction h with
  | refl => exact ⟨hu, hS u hu⟩
  | @tail a b _ hab ih =>
    obtain ⟨hb, x', hx', y', hy', he⟩ := hR a b hab
    exact ⟨hb, fun x hx y hy => ((ih.2 x hx x' hx').tail he).trans (hS b hb y' hy' y hy)⟩

/-- the factor of an edge. -/
def ef (d : Q → Q → ℕ) (A γ : ℝ) (e : Q × Q) : ℝ := A * Real.exp (γ * (d e.1 e.2 : ℝ))

theorem one_le_ef {d : Q → Q → ℕ} {A γ : ℝ} (hA : 1 ≤ A) (hγ : 0 ≤ γ) (e : Q × Q) : 1 ≤ ef d A γ e :=
  one_le_mul_of_one_le_of_one_le hA (Real.one_le_exp (mul_nonneg hγ (Nat.cast_nonneg _)))

theorem cn_univ [Fintype Q] (c : Finset Q) : Cn (univ : Finset (Q × Q)) c := fun _ _ _ _ => Relation.ReflTransGen.single (Or.inl (Finset.mem_univ _))

/-- the merging number: the smallest product of the edge factors over the graphs that connect the set. -/
def MM [Fintype Q] (d : Q → Q → ℕ) (A γ : ℝ) (c : Finset Q) : ℝ :=
  (univ.filter fun G : Finset (Q × Q) => Cn G c).inf' ⟨univ, Finset.mem_filter.2 ⟨Finset.mem_univ _, cn_univ c⟩⟩ fun G => ∏ e ∈ G, ef d A γ e

theorem MM_le [Fintype Q] (d : Q → Q → ℕ) (A γ : ℝ) {c : Finset Q} {G : Finset (Q × Q)} (hG : Cn G c) : MM d A γ c ≤ ∏ e ∈ G, ef d A γ e :=
  Finset.inf'_le (fun G => ∏ e ∈ G, ef d A γ e) (Finset.mem_filter.2 ⟨Finset.mem_univ G, hG⟩)

theorem MM_exists [Fintype Q] (d : Q → Q → ℕ) (A γ : ℝ) (c : Finset Q) : ∃ G : Finset (Q × Q), Cn G c ∧ MM d A γ c = ∏ e ∈ G, ef d A γ e := by
  obtain ⟨G, hG, h⟩ := Finset.exists_mem_eq_inf' (s := univ.filter fun G : Finset (Q × Q) => Cn G c)
    ⟨univ, Finset.mem_filter.2 ⟨Finset.mem_univ _, cn_univ c⟩⟩ fun G => ∏ e ∈ G, ef d A γ e
  exact ⟨G, (Finset.mem_filter.1 hG).2, h⟩

theorem one_le_MM [Fintype Q] {d : Q → Q → ℕ} {A γ : ℝ} (hA : 1 ≤ A) (hγ : 0 ≤ γ) (c : Finset Q) : 1 ≤ MM d A γ c := by
  obtain ⟨G, _, h⟩ := MM_exists d A γ c
  rw [h]
  exact prod_ge_one _ _ fun e => one_le_ef hA hγ e

section Graph

variable {P : Type} [Fintype P] {d : Q → Q → ℕ} {sp : P → Finset Q} {D : ℕ} {A γ : ℝ}

/-- the graph of one cluster. -/
theorem graph_cluster (hA : 1 ≤ A) (hγ : 0 ≤ γ) (len : P → ℕ)
    (hgr : ∀ p, ∃ G : Finset (Q × Q), Cn G (sp p) ∧ ∑ e ∈ G, d e.1 e.2 ≤ len p ∧ G.card ≤ (sp p).card)
    (hne : ∀ p, (sp p).Nonempty) (hs : ∀ p p', JJ d sp D p p' → JJ d sp D p' p) {c : Finset P} (hc : c.Nonempty)
    (hconn : ∀ p ∈ c, ∀ q ∈ c, Rch (JJ d sp D) c p q) :
    ∃ G : Finset (Q × Q), Cn G (cu sp c) ∧ (∏ e ∈ G, ef d A γ e) ^ 2 ≤
      (∏ p ∈ c, (A ^ (sp p).card * Real.exp (γ * (len p : ℝ))) ^ 2) * PolymerGas.tps (kj d sp D ((A * Real.exp (γ * (D : ℝ))) ^ 2)) c := by
  have hA0 : 0 ≤ A := zero_le_one.trans hA
  choose Gp hG1 hG2 hG3 using hgr
  -- the graph of joined pieces and a spanning forest
  let H : SimpleGraph P :=
    { Adj := fun a b => a ≠ b ∧ a ∈ c ∧ b ∈ c ∧ JJ d sp D a b
      symm := ⟨fun a b h => ⟨h.1.symm, h.2.2.1, h.2.1, hs _ _ h.2.2.2⟩⟩
      loopless := ⟨fun a h => h.1 rfl⟩ }
  obtain ⟨F, hFH, hFa, hFr⟩ := H.exists_isAcyclic_reachable_eq_le
  have hHr : ∀ p ∈ c, ∀ q ∈ c, H.Reachable p q := by
    intro p hp q hq
    have h := hconn p hp q hq
    clear hq
    induction h with
    | refl => exact SimpleGraph.Reachable.refl _
    | @tail a b _ hab ih =>
      by_cases e : a = b
      · rw [← e]; exact ih
      · exact ih.trans (SimpleGraph.Adj.reachable (show H.Adj a b from ⟨e, hab⟩))
  have hFt : PolymerGas.IsTreeOn c F := by
    refine ⟨fun u v h => ⟨(hFH h).2.1, (hFH h).2.2.1⟩, fun u hu v hv => ?_, hFa⟩
    rw [hFr]
    exact hHr u hu v hv
  -- one pair of cubes for every edge
  have hpr : ∀ e : Sym2 P, ∃ x : Q × Q, e ∈ F.edgeSet → d x.1 x.2 ≤ D ∧ ∀ a b, e = s(a, b) → (x.1 ∈ sp a ∧ x.2 ∈ sp b) ∨ (x.1 ∈ sp b ∧ x.2 ∈ sp a) := by
    intro e
    by_cases he : e ∈ F.edgeSet
    · induction e using Sym2.ind with
      | h a b =>
        obtain ⟨q, hq, q', hq', hd⟩ := (hFH (SimpleGraph.mem_edgeSet _ |>.1 he)).2.2.2
        refine ⟨(q, q'), fun _ => ⟨hd, fun a' b' h => ?_⟩⟩
        rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · subst h1; subst h2; exact Or.inl ⟨hq, hq'⟩
        · subst h1; subst h2; exact Or.inr ⟨hq, hq'⟩
    · obtain ⟨p, _⟩ := hc
      obtain ⟨q, _⟩ := hne p
      exact ⟨(q, q), fun h => absurd h he⟩
  choose pr hpr using hpr
  have h1 := one_le_ef (d := d) hA hγ
  refine ⟨c.biUnion Gp ∪ F.edgeFinset.image pr, ?_, ?_⟩
  · intro q hq q' hq'
    obtain ⟨p, hp, hq⟩ := Finset.mem_biUnion.1 hq
    obtain ⟨p', hp', hq'⟩ := Finset.mem_biUnion.1 hq'
    have hFp : Relation.ReflTransGen F.Adj p p' := (SimpleGraph.reachable_iff_reflTransGen p p').1 (hFt.2.1 p hp p' hp')
    refine (conn_family (G := c.biUnion Gp ∪ F.edgeFinset.image pr) sp (fun p => p ∈ c) F.Adj (fun v hv x hx y hy => ?_) (fun a b hab => ?_) hFp hp).2 q hq q' hq'
    · exact conn_mono ((Finset.subset_biUnion_of_mem Gp hv).trans Finset.subset_union_left) (hG1 v x hx y hy)
    · have h2 := hpr s(a, b) hab
      have h3 : pr s(a, b) ∈ c.biUnion Gp ∪ F.edgeFinset.image pr :=
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ (SimpleGraph.mem_edgeFinset.2 hab))
      refine ⟨(hFH hab).2.2.1, ?_⟩
      rcases h2.2 a b rfl with ⟨h4, h5⟩ | ⟨h4, h5⟩
      · exact ⟨_, h4, _, h5, Or.inl h3⟩
      · exact ⟨_, h5, _, h4, Or.inr h3⟩
  · have e1 : ∏ e ∈ c.biUnion Gp ∪ F.edgeFinset.image pr, ef d A γ e ≤
        (∏ p ∈ c, (A ^ (sp p).card * Real.exp (γ * (len p : ℝ)))) * ∏ _e ∈ F.edgeFinset, (A * Real.exp (γ * (D : ℝ))) := by
      refine (prod_union_le _ _ _ h1).trans (mul_le_mul ?_ ?_ (zero_le_one.trans (prod_ge_one _ _ h1)) ?_)
      · refine (prod_biUnion_le _ _ _ h1).trans (Finset.prod_le_prod₀ (fun p _ => zero_le_one.trans (prod_ge_one _ _ h1)) fun p _ => ?_)
        unfold ef
        rw [Finset.prod_mul_distrib, Finset.prod_const, ← Real.exp_sum, ← Finset.mul_sum]
        refine mul_le_mul (pow_le_pow_right₀ hA (hG3 p)) (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hγ)) (Real.exp_pos _).le (pow_nonneg hA0 _)
        exact_mod_cast hG2 p
      · refine (prod_image_le _ _ _ h1).trans (Finset.prod_le_prod₀ (fun e _ => zero_le_one.trans (h1 _)) fun e he => ?_)
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hγ)) hA0
        exact_mod_cast (hpr e (SimpleGraph.mem_edgeFinset.1 he)).1
      · exact Finset.prod_nonneg fun p _ => mul_nonneg (pow_nonneg hA0 _) (Real.exp_pos _).le
    refine (pow_le_pow_left₀ (zero_le_one.trans (prod_ge_one _ _ h1)) e1 2).trans ?_
    rw [mul_pow, ← Finset.prod_pow, ← Finset.prod_pow]
    refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun p _ => sq_nonneg _)
    unfold PolymerGas.tps
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun G : SimpleGraph P => ∏ e ∈ G.edgeFinset, kj d sp D ((A * Real.exp (γ * (D : ℝ))) ^ 2) e)
      (fun G _ => Finset.prod_nonneg fun e _ => kj_nonneg (sq_nonneg _) e) (Finset.mem_filter.2 ⟨Finset.mem_univ F, hFt⟩))
    refine Finset.prod_congr rfl fun e he => ?_
    induction e using Sym2.ind with
    | h a b =>
      simp only [kj, Sym2.lift_mk]
      rw [ite_eq_left (Or.inl (hFH (SimpleGraph.mem_edgeFinset.1 he)).2.2.2)]

end Graph

end

end OnP
end PaperLean

/-! Part D2: the merging number of a polymer against the sum over trees of its clusters -/

open Finset
open scoped BigOperators Classical

namespace PaperLean
namespace OnP

noncomputable section

variable {Q : Type} [Fintype Q] {P : Type} [Fintype P] {d : Q → Q → ℕ} {sp : P → Finset Q} {D : ℕ} {A γ : ℝ}

/-- the weight of a cluster. -/
def Wc (d : Q → Q → ℕ) (sp : P → Finset Q) (D : ℕ) (A γ : ℝ) (len : P → ℕ) (c : Finset P) : ℝ :=
  (∏ p ∈ c, (A ^ (sp p).card * Real.exp (γ * (len p : ℝ))) ^ 2) * PolymerGas.tps (kj d sp D ((A * Real.exp (γ * (D : ℝ))) ^ 2)) c

theorem Wc_nonneg (len : P → ℕ) (c : Finset P) : 0 ≤ Wc d sp D A γ len c :=
  mul_nonneg (Finset.prod_nonneg fun _ _ => sq_nonneg _) (PolymerGas.tps_nonneg _ (kj_nonneg (sq_nonneg _)) c)

theorem graph_polymer (hA : 1 ≤ A) (hγ : 0 ≤ γ) (len : P → ℕ)
    (hgr : ∀ p, ∃ G : Finset (Q × Q), Cn G (sp p) ∧ ∑ e ∈ G, d e.1 e.2 ≤ len p ∧ G.card ≤ (sp p).card)
    (hne : ∀ p, (sp p).Nonempty) (hs : ∀ p p', JJ d sp D p p' → JJ d sp D p' p) {n : ℕ} (c : Fin n → Finset P) (hc : ∀ i, (c i).Nonempty)
    (hconn : ∀ i, ∀ p ∈ c i, ∀ q ∈ c i, Rch (JJ d sp D) (c i) p q) {Y : Finset P} (hY : ∀ p ∈ Y, ∃ i, p ∈ c i)
    (z z' : Fin n → Fin n → Q) (hz : ∀ i j, z i j ∈ cu sp (c i)) (hz' : ∀ i j, z' i j ∈ cu sp (c j)) (T : SimpleGraph (Fin n)) (hT : T.IsTree) :
    MM d A γ (cu sp Y) ^ 2 ≤ (∏ i, Wc d sp D A γ len (c i)) *
      ∏ a, ∏ b, if a < b ∧ T.Adj a b then (A * Real.exp (γ * (d (z a b) (z' a b) : ℝ))) ^ 2 else 1 := by
  have h1 := one_le_ef (d := d) hA hγ
  have h0 : ∀ G : Finset (Q × Q), 0 ≤ ∏ e ∈ G, ef d A γ e := fun G => zero_le_one.trans (prod_ge_one _ _ h1)
  choose Gc hG1 hG2 using fun i => graph_cluster (A := A) (γ := γ) hA hγ len hgr hne hs (hc i) (hconn i)
  set E : Finset (Fin n × Fin n) := univ.filter fun x => x.1 < x.2 ∧ T.Adj x.1 x.2 with hE
  set G : Finset (Q × Q) := univ.biUnion Gc ∪ E.image fun x => (z x.1 x.2, z' x.1 x.2) with hG
  have hGc : Cn G (cu sp Y) := by
    intro q hq q' hq'
    obtain ⟨p, hp, hq⟩ := Finset.mem_biUnion.1 hq
    obtain ⟨p', hp', hq'⟩ := Finset.mem_biUnion.1 hq'
    obtain ⟨i, hi⟩ := hY p hp
    obtain ⟨j, hj⟩ := hY p' hp'
    have hr : Relation.ReflTransGen T.Adj i j := (SimpleGraph.reachable_iff_reflTransGen i j).1 (hT.connected.preconnected i j)
    refine (conn_family (G := G) (fun i => cu sp (c i)) (fun _ => True) T.Adj (fun v _ x hx y hy => ?_) (fun a b hab => ⟨trivial, ?_⟩) hr trivial).2 q
      (Finset.mem_biUnion.2 ⟨p, hi, hq⟩) q' (Finset.mem_biUnion.2 ⟨p', hj, hq'⟩)
    · exact conn_mono ((Finset.subset_biUnion_of_mem Gc (Finset.mem_univ v)).trans Finset.subset_union_left) (hG1 v x hx y hy)
    · rcases lt_or_gt_of_ne hab.ne with h | h
      · exact ⟨_, hz a b, _, hz' a b, Or.inl (Finset.mem_union_right _ (Finset.mem_image_of_mem (fun x : Fin n × Fin n => (z x.1 x.2, z' x.1 x.2))
          (Finset.mem_filter.2 ⟨Finset.mem_univ (a, b), h, hab⟩)))⟩
      · exact ⟨_, hz' b a, _, hz b a, Or.inr (Finset.mem_union_right _ (Finset.mem_image_of_mem (fun x : Fin n × Fin n => (z x.1 x.2, z' x.1 x.2))
          (Finset.mem_filter.2 ⟨Finset.mem_univ (b, a), h, hab.symm⟩)))⟩
  have h2 : MM d A γ (cu sp Y) ≤ (∏ i, ∏ e ∈ Gc i, ef d A γ e) * ∏ x ∈ E, A * Real.exp (γ * (d (z x.1 x.2) (z' x.1 x.2) : ℝ)) := by
    refine (MM_le d A γ hGc).trans ((prod_union_le _ _ _ h1).trans (mul_le_mul (prod_biUnion_le _ _ _ h1) (prod_image_le _ _ _ h1) (h0 _) ?_))
    exact Finset.prod_nonneg fun i _ => h0 _
  have h3 := pow_le_pow_left₀ (zero_le_one.trans (one_le_MM hA hγ _)) h2 2
  refine h3.trans ?_
  rw [mul_pow, ← Finset.prod_pow, ← Finset.prod_pow]
  refine mul_le_mul (Finset.prod_le_prod₀ (fun i _ => sq_nonneg _) fun i _ => hG2 i) (le_of_eq ?_) (Finset.prod_nonneg fun _ _ => sq_nonneg _)
    (Finset.prod_nonneg fun i _ => Wc_nonneg len _)
  rw [hE, Finset.prod_filter, ← Finset.univ_product_univ, Finset.prod_product]

/-- the bound of a polymer by the rooted sum over trees. -/
theorem tree_polymer (hd : Cubes Q d) (hA : 1 ≤ A) (hγ : 0 ≤ γ) (len : P → ℕ)
    (hgr : ∀ p, ∃ G : Finset (Q × Q), Cn G (sp p) ∧ ∑ e ∈ G, d e.1 e.2 ≤ len p ∧ G.card ≤ (sp p).card)
    (hne : ∀ p, (sp p).Nonempty) {n : ℕ} (c : Fin n → Finset P) (hinj : Function.Injective c) (hc : ∀ i, (c i).Nonempty)
    (hconn : ∀ i, ∀ p ∈ c i, ∀ q ∈ c i, Rch (JJ d sp D) (c i) p q) {Y : Finset P} (hY : ∀ p ∈ Y, ∃ i, p ∈ c i)
    (z z' : Fin n → Fin n → Q) (hz : ∀ i j, z i j ∈ cu sp (c i)) (hz' : ∀ i j, z' i j ∈ cu sp (c j)) {K₁ ν : ℝ} (hK : 0 ≤ K₁) (hν : 8 * γ ≤ ν)
    (N : ℕ) (hN : n ≤ N + 1) (j₀ : Fin n) :
    MM d A γ (cu sp Y) ^ 2 * RecB.GenP1663.BprimeT.treeSum (fun i j => K₁ * Real.exp (-(ν / 2) * (d (z i j) (z' i j) : ℝ))) ≤
      (∏ i, Wc d sp D A γ len (c i)) *
        PolymerGas.rtp (fun a b => far d (K₁ * A ^ 2) (ν / 4) (cu sp a) (cu sp b)) N (univ.map ⟨c, hinj⟩) (c j₀) := by
  have hA0 : 0 ≤ A := zero_le_one.trans hA
  have hKA : 0 ≤ K₁ * A ^ 2 := mul_nonneg hK (sq_nonneg _)
  set κ : Finset P → Finset P → ℝ := fun a b => far d (K₁ * A ^ 2) (ν / 4) (cu sp a) (cu sp b) with hκ
  have hκ0 : ∀ a b, 0 ≤ κ a b := fun a b => far_nonneg hKA _ _
  have hκs : ∀ a b, κ a b = κ b a := by
    intro a b
    simp only [hκ, far]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [hd.symm]
  have hW : 0 ≤ ∏ i, Wc d sp D A γ len (c i) := Finset.prod_nonneg fun i _ => Wc_nonneg len _
  have h2 : RecB.GenP1663.BprimeT.treeSum (fun i j => κ (c i) (c j)) ≤ PolymerGas.rtp κ N (univ.map ⟨c, hinj⟩) (c j₀) := by
    refine (RecB.GenPK124.G4C.treeSum_le_rtp_root _ (fun a b => hκ0 _ _) (fun a b => hκs _ _) j₀ N hN).trans (le_of_eq ?_)
    exact RecB.GenP1663.BprimeT.rtp_map_P10 ⟨c, hinj⟩ κ N univ j₀
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h2 hW)
  unfold RecB.GenP1663.BprimeT.treeSum
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun T hT => ?_
  have hT := (Finset.mem_filter.1 hT).2
  have h3 := graph_polymer hA hγ len hgr hne (JJ_symm hd) c hc hconn hY z z' hz hz' T hT
  have h4 : 0 ≤ ∏ a, ∏ b, (if a < b ∧ T.Adj a b then K₁ * Real.exp (-(ν / 2) * (d (z a b) (z' a b) : ℝ)) else 1) :=
    Finset.prod_nonneg fun a _ => Finset.prod_nonneg fun b _ => by split_ifs; exacts [mul_nonneg hK (Real.exp_pos _).le, zero_le_one]
  refine (mul_le_mul_of_nonneg_right h3 h4).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hW
  rw [← Finset.prod_mul_distrib]
  have h5 : ∀ a b : Fin n, 0 ≤ (if a < b ∧ T.Adj a b then (A * Real.exp (γ * (d (z a b) (z' a b) : ℝ))) ^ 2 else 1) := fun a b => by
    split_ifs; exacts [sq_nonneg _, zero_le_one]
  have h6 : ∀ a b : Fin n, 0 ≤ (if a < b ∧ T.Adj a b then K₁ * Real.exp (-(ν / 2) * (d (z a b) (z' a b) : ℝ)) else 1) := fun a b => by
    split_ifs; exacts [mul_nonneg hK (Real.exp_pos _).le, zero_le_one]
  refine Finset.prod_le_prod₀ (fun a _ => mul_nonneg (Finset.prod_nonneg fun b _ => h5 a b) (Finset.prod_nonneg fun b _ => h6 a b)) fun a _ => ?_
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun b _ => mul_nonneg (h5 a b) (h6 a b)) fun b _ => ?_
  split_ifs with h
  · refine le_trans ?_ (le_far hKA (hz a b) (hz' a b))
    have h7 : (0 : ℝ) ≤ (d (z a b) (z' a b) : ℝ) := Nat.cast_nonneg _
    set t : ℝ := (d (z a b) (z' a b) : ℝ)
    calc (A * Real.exp (γ * t)) ^ 2 * (K₁ * Real.exp (-(ν / 2) * t)) = K₁ * A ^ 2 * (Real.exp (γ * t) * Real.exp (γ * t) * Real.exp (-(ν / 2) * t)) := by ring
      _ ≤ K₁ * A ^ 2 * Real.exp (-(ν / 4) * t) := by
          rw [← Real.exp_add, ← Real.exp_add]
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hKA
          nlinarith
  · simp

end

end OnP
end PaperLean

/-! Part F: weights of unions, Gaussian integrals of bounded functions -/

open Finset MeasureTheory Matrix
open scoped BigOperators Classical

namespace PaperLean
namespace OnP

noncomputable section

section Wt

variable {Q : Type}

theorem wt_biUnion_le (s : Sys Q) (q : Q) {X : Type} (J : Finset X) (τ : X → Finset s.I) : s.wt q (J.biUnion τ) ≤ ∏ x ∈ J, s.wt q (τ x) := by
  induction J using Finset.induction_on with
  | empty => rw [Finset.biUnion_empty, s.wt_empty, Finset.prod_empty]
  | insert i J hi ih =>
    rw [Finset.biUnion_insert, Finset.prod_insert hi]
    exact (s.wt_union q _ _).trans (mul_le_mul_of_nonneg_left ih (zero_le_one.trans (s.one_le _ _)))

theorem wt_merge [Fintype Q] (s : Sys Q) {d : Q → Q → ℕ} {A γ : ℝ} (hA : 1 ≤ A) (hγ : 0 ≤ γ) (hd : s.Lip d A γ) (hs : ∀ q q', d q q' = d q' q)
    (c : Finset Q) {X : Type} (J : Finset X) (qp : X → Q) (hq : ∀ x ∈ J, qp x ∈ c) (τ : X → Finset s.I) {q₀ : Q} (hq₀ : q₀ ∈ c) :
    s.wt q₀ (J.biUnion τ) ≤ MM d A γ c * ∏ x ∈ J, s.wt (qp x) (τ x) := by
  obtain ⟨G, hG, hM⟩ := MM_exists d A γ c
  have h := mergeW s d A γ hA hγ hd hs c G hG (fun q => (J.filter fun x => qp x = q).biUnion τ) q₀ hq₀
  have e : c.biUnion (fun q => (J.filter fun x => qp x = q).biUnion τ) = J.biUnion τ := by
    ext i
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · rintro ⟨q, _, x, ⟨hx, _⟩, hi⟩; exact ⟨x, hx, hi⟩
    · rintro ⟨x, hx, hi⟩; exact ⟨qp x, hq x hx, x, ⟨hx, rfl⟩, hi⟩
  rw [e] at h
  refine h.trans ?_
  have h0 : 0 ≤ MM d A γ c := zero_le_one.trans (one_le_MM hA hγ c)
  have hM' : (∏ e ∈ G, A * Real.exp (γ * (d e.1 e.2 : ℝ))) = MM d A γ c := hM.symm
  rw [hM']
  refine mul_le_mul_of_nonneg_left ?_ h0
  rw [← Finset.prod_fiberwise_of_maps_to hq]
  refine Finset.prod_le_prod₀ (fun q _ => zero_le_one.trans (s.one_le _ _)) fun q _ => (wt_biUnion_le s q _ τ).trans (le_of_eq ?_)
  exact Finset.prod_congr rfl fun x hx => by rw [(Finset.mem_filter.1 hx).2]

end Wt

section Gauss

variable {L : Type} [Fintype L]

theorem pdens_integrable {I : Type} [Fintype I] [DecidableEq I] (C : Matrix I I ℝ) (hC : C.PosDef) : Integrable (PRF1P.pdens C) := by
  have h := PRF1P.pdens_integral_P1AS5 C hC
  by_contra hn
  rw [integral_undef hn] at h
  exact zero_ne_one h

/-- bounded measurable functions. -/
def Bd (F : (L → ℝ) → ℂ) : Prop := Measurable F ∧ ∃ B : ℝ, ∀ y, ‖F y‖ ≤ B

omit [Fintype L] in
theorem Bd.prod {ι : Type} (J : Finset ι) {F : ι → (L → ℝ) → ℂ} (h : ∀ i, Bd (F i)) : Bd fun y => ∏ i ∈ J, F i y := by
  choose hm K hK using h
  refine ⟨Finset.measurable_fun_prod _ fun i _ => hm i, ∏ i ∈ J, K i, fun x => ?_⟩
  rw [norm_prod]
  exact Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => hK i x

omit [Fintype L] in
theorem Bd.sum {ι : Type} (J : Finset ι) {F : ι → (L → ℝ) → ℂ} (h : ∀ i, Bd (F i)) : Bd fun y => ∑ i ∈ J, F i y := by
  choose hm K hK using h
  exact ⟨Finset.measurable_fun_sum _ fun i _ => hm i, ∑ i ∈ J, K i, fun x => (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hK i x)⟩

theorem Bd.integrable {C : Matrix L L ℝ} (hC : C.PosDef) {F : (L → ℝ) → ℂ} (h : Bd F) : Integrable fun y : L → ℝ => (PRF1P.pdens C y : ℂ) * F y := by
  obtain ⟨hm, K, hK⟩ := h
  exact (pdens_integrable C hC).ofReal.mul_bdd (c := K) hm.aestronglyMeasurable (Filter.Eventually.of_forall hK)

theorem gE_sum {C : Matrix L L ℝ} (hC : C.PosDef) {ι : Type} (J : Finset ι) {F : ι → (L → ℝ) → ℂ} (h : ∀ i, Bd (F i)) :
    gE C (fun y => ∑ i ∈ J, F i y) = ∑ i ∈ J, gE C (F i) := by
  unfold gE
  rw [← integral_finsetSum J fun i _ => (h i).integrable hC]
  simp only [Finset.mul_sum]

theorem gE_one {C : Matrix L L ℝ} (hC : C.PosDef) : gE C (fun _ => 1) = 1 := by
  unfold gE
  simp only [mul_one]
  rw [integral_complex_ofReal, PRF1P.pdens_integral_P1AS5 C hC]
  simp

theorem pd_of_cov {Q : Type} [Fintype Q] {d : Q → Q → ℕ} {cb : L → Q} {C : Matrix L L ℝ} {c₁ c₂ K ν : ℝ} (hc : 0 < c₁) (h : CovClass d cb C c₁ c₂ K ν) :
    C.PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.2 ⟨?_, fun y hy => ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact h.symm
  · have h1 := h.floor y
    have h2 : 0 < y ⬝ᵥ y := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _) fun h0 => hy (dotProduct_self_eq_zero.1 h0.symm)
    have h3 : star y = y := by ext i; simp
    rw [h3]
    exact lt_of_lt_of_le (mul_pos hc h2) h1

omit [Fintype L] in
theorem ext_measurable (W : Finset L) : Measurable (PRF1P.ext (U := L) W) := by
  refine measurable_pi_iff.2 fun u => ?_
  unfold PRF1P.ext
  by_cases h : u ∈ W
  · simp only [h, dite_true]; exact measurable_pi_apply _
  · simp only [h, dite_false]; exact measurable_const

/-- the mass of a function below a multiple of a bounded function. -/
theorem gMass_le {C : Matrix L L ℝ} (hC : C.PosDef) (W : Finset L) {lam : ℝ} (hl : 0 < lam) {f g : (L → ℝ) → ℝ} {β : ℝ} (hf : ∀ y, 0 ≤ f y)
    (hg : Measurable g) {B : ℝ} (hB : ∀ y, |g y| ≤ B) (hfg : ∀ y, f y ≤ β * g y) : gMass C W lam f ≤ β * gMass C W lam g := by
  have hC' : (lam • C.submatrix (Subtype.val : W → L) (Subtype.val : W → L)).PosDef := (hC.submatrix Subtype.val_injective).smul hl
  unfold gMass
  rw [← integral_const_mul]
  have hi : Integrable fun x : W → ℝ => PRF1P.pdens (lam • C.submatrix (Subtype.val : W → L) (Subtype.val : W → L)) x * g (PRF1P.ext W x) :=
    (pdens_integrable _ hC').mul_bdd (c := B) (hg.comp (ext_measurable W)).aestronglyMeasurable (Filter.Eventually.of_forall fun x => hB _)
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => mul_nonneg (PRF1P.pdens_nonneg_P1AS5 _ hC' x) (hf _)) (hi.const_mul β)
    (Filter.Eventually.of_forall fun x => ?_)
  calc _ ≤ PRF1P.pdens (lam • C.submatrix (Subtype.val : W → L) (Subtype.val : W → L)) x * (β * g (PRF1P.ext W x)) :=
        mul_le_mul_of_nonneg_left (hfg _) (PRF1P.pdens_nonneg_P1AS5 _ hC' x)
    _ = _ := by ring

theorem labs_card {Q : Type} [Fintype Q] (cb : L → Q) (n₀ : ℕ) (h : ∀ q, (univ.filter fun u => cb u = q).card ≤ n₀) (S : Finset Q) :
    (labs cb S).card ≤ n₀ * S.card := by
  have e : labs cb S = S.biUnion fun q => univ.filter fun u => cb u = q := by
    ext u; simp [labs]
  rw [e]
  refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun q _ => h q).trans (le_of_eq ?_))
  rw [Finset.sum_const, smul_eq_mul, mul_comm]

theorem labs_mono {Q : Type} (cb : L → Q) {S T : Finset Q} (h : S ⊆ T) : labs cb S ⊆ labs cb T := by
  intro u hu
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h (Finset.mem_filter.1 hu).2⟩

end Gauss

end

end OnP
end PaperLean

/-! Part G: the norm of the activity of a polymer -/

open Finset MeasureTheory Matrix
open scoped BigOperators Classical

namespace PaperLean
namespace OnP

noncomputable section

/-- the bound of truncated expectations for one covariance. -/
def TB {Q L : Type} [Fintype Q] [Fintype L] (d : Q → Q → ℕ) (cb : L → Q) (C : Matrix L L ℝ) (ν η : ℝ) (D : ℕ) (K₁ : ℝ) : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ (W : Fin n → Finset L) (m : Fin n → Fin n → ℕ) (φ : Fin n → (L → ℝ) → ℂ), (∀ i, (W i).Nonempty) →
      (∀ i j, i ≠ j → D < m i j ∧ m i j = m j i ∧ ∀ u ∈ W i, ∀ v ∈ W j, m i j ≤ d (cb u) (cb v)) →
      (∀ i, ReadsL (W i) (φ i) ∧ Measurable (φ i) ∧ ∃ B : ℝ, ∀ x, ‖φ i x‖ ≤ B) →
        ‖PolymerGas.cumOf (fun B : Finset (Fin n) => gE C fun y => ∏ i ∈ B, φ i y) univ‖ ≤
          (∏ i, (2 : ℝ) ^ (W i).card * gMass C (W i) (1 + η) fun y => ‖φ i y‖) *
            RecB.GenP1663.BprimeT.treeSum fun i j => K₁ * Real.exp (-(ν / 2) * (m i j : ℝ))

theorem min_dist {Q : Type} (d : Q → Q → ℕ) {A B : Finset Q} (hA : A.Nonempty) (hB : B.Nonempty) :
    ∃ x : Q × Q, x.1 ∈ A ∧ x.2 ∈ B ∧ ∀ q ∈ A, ∀ q' ∈ B, d x.1 x.2 ≤ d q q' := by
  obtain ⟨x, hx, h⟩ := Finset.exists_min_image (A ×ˢ B) (fun x => d x.1 x.2) (hA.product hB)
  exact ⟨x, (Finset.mem_product.1 hx).1, (Finset.mem_product.1 hx).2, fun q hq q' hq' => h (q, q') (Finset.mem_product.2 ⟨hq, hq'⟩)⟩

section Zeta

variable {Q L : Type} [Fintype Q] [Fintype L] {d : Q → Q → ℕ} {cb : L → Q} {C : Matrix L L ℝ} {s : Sys Q} {P : Type} [Fintype P]
  {x : PData s L P} {o : P} {η κ₀ γ ε : ℝ}

/-- the moment of a set of pieces. -/
def Fm (x : PData s L P) (C : Matrix L L ℝ) (ω : s.Om) (Y : Finset P) : ℂ := gE C fun y => ∏ p ∈ Y, x.F p y ω

theorem f_bd (hx : x.OK d cb C o η κ₀ γ ε) (p : P) (T : Finset s.I) (ω : s.Om) : Bd fun y => x.f p T y ω := by
  obtain ⟨B, hB⟩ := hx.g_bdd p
  exact ⟨hx.f_meas p T ω, x.β p T * B, fun y => (hx.f_le p T y ω).trans (mul_le_mul_of_nonneg_left (hB y) (hx.β_nonneg p T))⟩

theorem F_bd (hx : x.OK d cb C o η κ₀ γ ε) (p : P) (ω : s.Om) : Bd fun y => x.F p y ω := by
  unfold PData.F
  exact Bd.sum univ fun T => f_bd hx p T ω

theorem Fm_empty (hC : C.PosDef) (ω : s.Om) : Fm x C ω ∅ = 1 := by
  unfold Fm
  simp only [Finset.prod_empty]
  exact gE_one hC

/-- one choice of the parts: the truncated moment. -/
def tm (x : PData s L P) (C : Matrix L L ℝ) {n : ℕ} (c : Fin n → Finset P) (σ : ∀ i, (c i) → Finset s.I) (ω : s.Om) : ℂ :=
  PolymerGas.cumOf (fun B : Finset (Fin n) => gE C fun y => ∏ i ∈ B, ∏ p : c i, x.f p (σ i p) y ω) univ

/-- the activity is the sum of the truncated moments of the parts. -/
theorem zeta_eq (hL : TruncLinear) (hC : C.PosDef) (hx : x.OK d cb C o η κ₀ γ ε) (J : P → P → Prop) (hs : ∀ a b, J a b → J b a) {Y : Finset P} {n : ℕ}
    (hn : 1 ≤ n) (c : Fin n → Finset P) (hinj : Function.Injective c) (hc : univ.map ⟨c, hinj⟩ = cl J Y) (ω : s.Om) :
    zeta J (Fm x C ω) Y = ∑ σ : (∀ i, (c i) → Finset s.I), tm x C c σ ω := by
  have h1 := hL L C hC n hn (fun i => (c i) → Finset s.I) (fun i σ y => ∏ p : c i, x.f p (σ p) y ω) fun i σ =>
    Bd.prod univ fun p : c i => f_bd hx p (σ p) ω
  unfold tm
  rw [← h1]
  unfold zeta
  rw [← hc, ← PolymerGas.cumOf_map]
  congr 1
  funext B
  unfold Fm
  congr 1
  funext y
  have hmem : ∀ i, c i ∈ cl J Y := fun i => by rw [← hc]; exact Finset.mem_map_of_mem ⟨c, hinj⟩ (Finset.mem_univ i)
  have e : (B.map ⟨c, hinj⟩).biUnion id = B.biUnion c := by
    ext p; simp
  rw [e, Finset.prod_biUnion]
  · refine Finset.prod_congr rfl fun i _ => ?_
    unfold PData.F
    rw [← Finset.prod_coe_sort, Finset.prod_univ_sum]
    exact Finset.sum_congr (by ext σ; simp) fun _ _ => rfl
  · intro i _ j _ hij
    exact (cl_part hs Y).2.1 _ (hmem i) _ (hmem j) fun h => hij (hinj h)

/-- every truncated moment reads the parameters of its parts. -/
theorem tm_reads (hx : x.OK d cb C o η κ₀ γ ε) {n : ℕ} (c : Fin n → Finset P) (σ : ∀ i, (c i) → Finset s.I) :
    s.Reads ((univ : Finset (Σ i, c i)).biUnion fun q => σ q.1 q.2) (tm x C c σ) := by
  intro ω ω' h
  unfold tm
  congr 1
  funext B
  congr 1
  funext y
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun p _ => ?_
  exact hx.f_reads p (σ i p) y ω ω' fun j hj => h j (Finset.mem_biUnion.2 ⟨⟨i, p⟩, Finset.mem_univ _, hj⟩)

/-- the size of a truncated moment. -/
theorem tm_le {n₀ D : ℕ} {ν K₁ : ℝ} (hTB : TB d cb C ν η D K₁) (hK : 0 ≤ K₁) (hη : 0 < η) (hC : C.PosDef) (hd : Cubes Q d)
    (hcard : ∀ q, (univ.filter fun u => cb u = q).card ≤ n₀ ∧ ∃ u, cb u = q) (hx : x.OK d cb C o η κ₀ γ ε) {n : ℕ} (hn : 1 ≤ n)
    (c : Fin n → Finset P) (hne : ∀ i, (c i).Nonempty) (hsep : ∀ i j, i ≠ j → ∀ p ∈ c i, ∀ p' ∈ c j, ¬ JJ d x.sp D p p')
    (z z' : Fin n → Fin n → Q) (hz : ∀ i j, z i j ∈ cu x.sp (c i)) (hz' : ∀ i j, z' i j ∈ cu x.sp (c j))
    (hzm : ∀ i j, ∀ q ∈ cu x.sp (c i), ∀ q' ∈ cu x.sp (c j), d (z i j) (z' i j) ≤ d q q') (σ : ∀ i, (c i) → Finset s.I) (ω : s.Om) :
    ‖tm x C c σ ω‖ ≤ (∏ i, ∏ p : c i, x.β p (σ i p)) * ((∏ i, ∏ p ∈ c i, (2 : ℝ) ^ (n₀ * (x.sp p).card) * x.a p) *
      RecB.GenP1663.BprimeT.treeSum fun i j => K₁ * Real.exp (-(ν / 2) * (d (z i j) (z' i j) : ℝ))) := by
  have h1 := hTB n hn (fun i => labs cb (cu x.sp (c i))) (fun i j => d (z i j) (z' i j)) (fun i y => ∏ p : c i, x.f p (σ i p) y ω) (fun i => ?_)
    (fun i j hij => ⟨?_, ?_, fun u hu v hv => hzm i j _ (Finset.mem_filter.1 hu).2 _ (Finset.mem_filter.1 hv).2⟩) (fun i => ⟨?_, ?_⟩)
  · refine h1.trans ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (RecB.GenPK112.GTiG4.treeSum_nonneg fun _ _ => mul_nonneg hK (Real.exp_pos _).le)
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun i _ => ?_) fun i _ => ?_
    · refine mul_nonneg (by positivity) (integral_nonneg fun y => mul_nonneg (PRF1P.pdens_nonneg_P1AS5 _ ?_ _) (norm_nonneg _))
      exact (hC.submatrix Subtype.val_injective).smul (by linarith)
    · have hβ : 0 ≤ ∏ p : c i, x.β p (σ i p) := Finset.prod_nonneg fun p _ => hx.β_nonneg _ _
      choose B hB using hx.g_bdd
      have h2 : gMass C (labs cb (cu x.sp (c i))) (1 + η) (fun y => ‖∏ p : c i, x.f p (σ i p) y ω‖) ≤
          (∏ p : c i, x.β p (σ i p)) * gMass C (labs cb (cu x.sp (c i))) (1 + η) (fun y => ∏ p ∈ c i, x.g p y) := by
        refine gMass_le hC _ (by linarith) (fun y => norm_nonneg _) (Finset.measurable_fun_prod _ fun p _ => hx.g_meas p) (B := ∏ p ∈ c i, B p)
          (fun y => ?_) fun y => ?_
        · rw [abs_of_nonneg (Finset.prod_nonneg fun p _ => hx.g_nonneg p y)]
          exact Finset.prod_le_prod₀ (fun p _ => hx.g_nonneg p y) fun p _ => hB p y
        · rw [norm_prod, ← Finset.prod_coe_sort (c i), ← Finset.prod_mul_distrib]
          exact Finset.prod_le_prod₀ (fun p _ => norm_nonneg _) fun p _ => hx.f_le p (σ i p) y ω
      have h3 := h2.trans (mul_le_mul_of_nonneg_left (hx.mass (c i)) hβ)
      have h4 : (2 : ℝ) ^ (labs cb (cu x.sp (c i))).card ≤ ∏ p ∈ c i, (2 : ℝ) ^ (n₀ * (x.sp p).card) := by
        rw [Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum]
        refine pow_le_pow_right₀ (by norm_num) ((labs_card cb n₀ (fun q => (hcard q).1) _).trans (Nat.mul_le_mul_left _ ?_))
        exact Finset.card_biUnion_le
      have h5 : 0 ≤ gMass C (labs cb (cu x.sp (c i))) (1 + η) (fun y => ‖∏ p : c i, x.f p (σ i p) y ω‖) :=
        integral_nonneg fun y => mul_nonneg (PRF1P.pdens_nonneg_P1AS5 _ ((hC.submatrix Subtype.val_injective).smul (by linarith)) _) (norm_nonneg _)
      refine (mul_le_mul h4 h3 h5 (Finset.prod_nonneg fun p _ => by positivity)).trans (le_of_eq ?_)
      rw [Finset.prod_mul_distrib]
      ring
  · obtain ⟨p, hp⟩ := hne i
    obtain ⟨q, hq⟩ := hx.ne p
    obtain ⟨u, hu⟩ := (hcard q).2
    exact ⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [hu]; exact Finset.mem_biUnion.2 ⟨p, hp, hq⟩⟩⟩
  · obtain ⟨p, hp, hq⟩ := Finset.mem_biUnion.1 (hz i j)
    obtain ⟨p', hp', hq'⟩ := Finset.mem_biUnion.1 (hz' i j)
    by_contra h
    exact hsep i j hij p hp p' hp' ⟨_, hq, _, hq', not_lt.1 h⟩
  · refine le_antisymm ?_ ?_
    · rw [hd.symm (z j i)]; exact hzm i j _ (hz' j i) _ (hz j i)
    · rw [hd.symm (z i j)]; exact hzm j i _ (hz' i j) _ (hz i j)
  · intro y y' h
    refine Finset.prod_congr rfl fun p _ => hx.f_local p (σ i p) ω y y' fun u hu => h u (labs_mono cb ?_ hu)
    exact Finset.subset_biUnion_of_mem x.sp p.2
  · exact Bd.prod univ fun p : c i => f_bd hx p (σ i p) ω

end Zeta

end

end OnP
end PaperLean

/-! Part H: the norm of the activity of a polymer, assembled -/

open Finset MeasureTheory Matrix
open scoped BigOperators Classical

namespace PaperLean
namespace OnP

noncomputable section

variable {Q L : Type} [Fintype Q] [Fintype L] {d : Q → Q → ℕ} {cb : L → Q} {C : Matrix L L ℝ} {s : Sys Q} {P : Type} [Fintype P]
  {x : PData s L P} {o : P} {η κ₀ γ ε : ℝ}

omit [Fintype P] in
/-- a sum over all choices of the parts. -/
theorem sum_choice {n : ℕ} (c : Fin n → Finset P) (h : P → Finset s.I → ℝ) :
    ∑ σ : (∀ i, (c i) → Finset s.I), ∏ i, ∏ p : c i, h p (σ i p) = ∏ i, ∏ p : c i, ∑ T, h p T := by
  have h1 : ∀ i, ∏ p : c i, ∑ T, h p T = ∑ τ : (c i) → Finset s.I, ∏ p : c i, h p (τ p) := by
    intro i
    rw [Finset.prod_univ_sum]
    exact Finset.sum_congr (by ext σ; simp) fun _ _ => rfl
  rw [Finset.prod_congr rfl fun i _ => h1 i, Finset.prod_univ_sum]
  exact (Finset.sum_congr (by ext σ; simp) fun _ _ => rfl).symm

/-- the weighted sum over the choices of the parts. -/
theorem sum_wt {A : ℝ} (hA : 1 ≤ A) (hγ : 0 ≤ γ) (hd : s.Lip d A γ) (hq : Cubes Q d) (hx : x.OK d cb C o η κ₀ γ ε) {n : ℕ} (c : Fin n → Finset P)
    {Y : Finset P} (hY : ∀ i, c i ⊆ Y) {q₀ : Q} (hq₀ : q₀ ∈ cu x.sp Y) :
    ∑ σ : (∀ i, (c i) → Finset s.I), s.wt q₀ ((univ : Finset (Σ i, c i)).biUnion fun q => σ q.1 q.2) * (∏ i, ∏ p : c i, x.β p (σ i p)) ≤
      MM d A γ (cu x.sp Y) := by
  have h0 : 0 ≤ MM d A γ (cu x.sp Y) := zero_le_one.trans (one_le_MM hA hγ _)
  choose qp hqp1 hqp2 using hx.weight
  calc _ ≤ ∑ σ : (∀ i, (c i) → Finset s.I), MM d A γ (cu x.sp Y) * ∏ i, ∏ p : c i, (s.wt (qp p) (σ i p) * x.β p (σ i p)) := by
        refine Finset.sum_le_sum fun σ _ => ?_
        have h1 := wt_merge s hA hγ hd hq.symm (cu x.sp Y) (univ : Finset (Σ i, c i)) (fun q => qp q.2)
          (fun q _ => Finset.mem_biUnion.2 ⟨q.2, hY q.1 q.2.2, hqp1 q.2⟩) (fun q => σ q.1 q.2) hq₀
        have h2 : ∏ q : (Σ i, c i), s.wt (qp q.2) (σ q.1 q.2) = ∏ i, ∏ p : c i, s.wt (qp p) (σ i p) := Fintype.prod_sigma _
        rw [h2] at h1
        have h3 : ∏ i, ∏ p : c i, (s.wt (qp p) (σ i p) * x.β p (σ i p)) = (∏ i, ∏ p : c i, s.wt (qp p) (σ i p)) * ∏ i, ∏ p : c i, x.β p (σ i p) := by
          rw [← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun i _ => Finset.prod_mul_distrib
        rw [h3, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right h1 (Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun p _ => hx.β_nonneg _ _)
    _ = MM d A γ (cu x.sp Y) * ∏ i, ∏ p : c i, ∑ T, s.wt (qp p) T * x.β p T := by
        rw [← Finset.mul_sum, sum_choice c fun p T => s.wt (qp p) T * x.β p T]
    _ ≤ MM d A γ (cu x.sp Y) * 1 := by
        have h4 : ∀ p T, 0 ≤ s.wt (qp p) T * x.β p T := fun p T => mul_nonneg (zero_le_one.trans (s.one_le _ _)) (hx.β_nonneg p T)
        refine mul_le_mul_of_nonneg_left (Finset.prod_le_one₀ (fun i _ => Finset.prod_nonneg fun p _ => Finset.sum_nonneg fun T _ => h4 _ T) fun i _ => ?_) h0
        exact Finset.prod_le_one₀ (fun p _ => Finset.sum_nonneg fun T _ => h4 _ T) fun p _ => hqp2 p
    _ = _ := mul_one _

/-- **The activity of a polymer.** -/
theorem zeta_bound {A ν K₁ : ℝ} {n₀ D : ℕ} (hTB : TB d cb C ν η D K₁) (hL : TruncLinear) (hK : 0 ≤ K₁) (hη : 0 < η) (hC : C.PosDef) (hA : 1 ≤ A)
    (hγ : 0 ≤ γ) (hν : 8 * γ ≤ ν) (hlip : s.Lip d A γ) (hd : Cubes Q d) (hcard : ∀ q, (univ.filter fun u => cb u = q).card ≤ n₀ ∧ ∃ u, cb u = q)
    (hx : x.OK d cb C o η κ₀ γ ε) (Y : Finset P) (hY : Y.Nonempty) :
    ∃ E : ℝ, 0 ≤ E ∧ (∀ q ∈ cu x.sp Y, s.NB q (fun ω => zeta (JJ d x.sp D) (Fm x C ω) Y) (MM d A γ (cu x.sp Y) * E)) ∧
      ∀ p₀ ∈ Y, ∀ N : ℕ, Fintype.card (Finset P) ≤ N + 1 → MM d A γ (cu x.sp Y) ^ 2 * E ≤
        (∏ p ∈ Y, (2 : ℝ) ^ (n₀ * (x.sp p).card) * x.a p) * (∏ c ∈ cl (JJ d x.sp D) Y, Wc d x.sp D A γ x.len c) *
          PolymerGas.rtp (fun a b => far d (K₁ * A ^ 2) (ν / 4) (cu x.sp a) (cu x.sp b)) N (cl (JJ d x.sp D) Y) (clus (JJ d x.sp D) Y p₀) := by
  have hs : ∀ a b, JJ d x.sp D a b → JJ d x.sp D b a := JJ_symm hd
  set J := JJ d x.sp D with hJ
  set n := (cl J Y).card with hn
  set e : Fin n ≃ ↥(cl J Y) := (cl J Y).equivFin.symm with he
  set c : Fin n → Finset P := fun i => (e i : Finset P) with hc
  have hinj : Function.Injective c := fun i j h => e.injective (Subtype.ext h)
  have hmem : ∀ i, c i ∈ cl J Y := fun i => (e i).2
  have hsurj : ∀ b ∈ cl J Y, ∃ i, c i = b := fun b hb => ⟨e.symm ⟨b, hb⟩, by simp [hc]⟩
  have hmap : univ.map ⟨c, hinj⟩ = cl J Y := by
    ext b
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨i, hi⟩ => hi ▸ hmem i, hsurj b⟩
  have hne : ∀ i, (c i).Nonempty := fun i => (cl_part hs Y).1 _ (hmem i)
  have hn1 : 1 ≤ n := by
    obtain ⟨p, hp⟩ := hY
    exact Finset.card_pos.2 ⟨_, clus_mem hp⟩
  have hcune : ∀ i, (cu x.sp (c i)).Nonempty := by
    intro i
    obtain ⟨p, hp⟩ := hne i
    obtain ⟨q, hq⟩ := hx.ne p
    exact ⟨q, Finset.mem_biUnion.2 ⟨p, hp, hq⟩⟩
  choose zz hz1 hz2 hz3 using fun i j => min_dist d (hcune i) (hcune j)
  have hsep : ∀ i j, i ≠ j → ∀ p ∈ c i, ∀ p' ∈ c j, ¬ JJ d x.sp D p p' := fun i j hij p hp p' hp' =>
    cl_sep hs (hmem i) (hmem j) (fun h => hij (hinj h)) hp hp'
  have hprod : ∀ f : Finset P → ℝ, ∏ i, f (c i) = ∏ b ∈ cl J Y, f b := fun f => by rw [← hmap, Finset.prod_map]; rfl
  have hprod2 : ∀ f : P → ℝ, ∏ i, ∏ p ∈ c i, f p = ∏ p ∈ Y, f p := by
    intro f
    rw [hprod fun b => ∏ p ∈ b, f p]
    conv_rhs => rw [← cl_union hs Y]
    rw [Finset.prod_biUnion]
    · rfl
    · intro b hb b' hb' h
      exact (cl_part hs Y).2.1 b hb b' hb' h
  set tr := RecB.GenP1663.BprimeT.treeSum fun i j => K₁ * Real.exp (-(ν / 2) * (d (zz i j).1 (zz i j).2 : ℝ)) with htr
  have htr0 : 0 ≤ tr := RecB.GenPK112.GTiG4.treeSum_nonneg fun _ _ => mul_nonneg hK (Real.exp_pos _).le
  have ha0 : 0 ≤ ∏ p ∈ Y, (2 : ℝ) ^ (n₀ * (x.sp p).card) * x.a p := Finset.prod_nonneg fun p _ => mul_nonneg (by positivity) (hx.a_nonneg p)
  refine ⟨(∏ p ∈ Y, (2 : ℝ) ^ (n₀ * (x.sp p).card) * x.a p) * tr, mul_nonneg ha0 htr0, fun q hq => ?_, fun p₀ hp₀ N hN => ?_⟩
  · have h1 := Sys.NB.sum (s := s) (q := q) (univ : Finset (∀ i, (c i) → Finset s.I)) (F := fun σ => tm x C c σ)
      (B := fun σ => s.wt q ((univ : Finset (Σ i, c i)).biUnion fun q => σ q.1 q.2) * ((∏ i, ∏ p : c i, x.β p (σ i p)) *
        ((∏ p ∈ Y, (2 : ℝ) ^ (n₀ * (x.sp p).card) * x.a p) * tr))) (by
        intro σ _
        refine Sys.NB.of_reads q _ ?_ (tm_reads hx c σ) fun ω => ?_
        · exact mul_nonneg (Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun p _ => hx.β_nonneg _ _) (mul_nonneg ha0 htr0)
        · rw [← hprod2]
          exact tm_le hTB hK hη hC hd hcard hx hn1 c hne hsep (fun i j => (zz i j).1) (fun i j => (zz i j).2) hz1 hz2 hz3 σ ω)
    refine (h1.congr fun ω => zeta_eq hL hC hx J hs hn1 c hinj hmap ω).mono ?_
    simp only [← mul_assoc]
    rw [← Finset.sum_mul, ← Finset.sum_mul]
    have h2 := sum_wt hA hγ hlip hd hx c (fun i => cl_subset (hmem i)) hq
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 ha0) htr0
  · obtain ⟨j₀, hj₀⟩ := hsurj _ (clus_mem (J := J) hp₀)
    have hcN : n ≤ N + 1 := (Finset.card_le_univ _).trans hN
    have h3 := tree_polymer (D := D) hd hA hγ x.len hx.graph hx.ne c hinj hne (fun i p hp q hq => cl_conn hs (hmem i) hp hq) (Y := Y)
      (fun p hp => by
        obtain ⟨i, hi⟩ := hsurj _ (clus_mem (J := J) hp)
        exact ⟨i, by rw [hi]; exact self_mem_clus hp⟩) (fun i j => (zz i j).1) (fun i j => (zz i j).2) hz1 hz2 hK hν N hcN j₀
    rw [hmap, hprod (Wc d x.sp D A γ x.len), hj₀] at h3
    calc _ = (∏ p ∈ Y, (2 : ℝ) ^ (n₀ * (x.sp p).card) * x.a p) * (MM d A γ (cu x.sp Y) ^ 2 * tr) := by ring
      _ ≤ _ := by
          refine (mul_le_mul_of_nonneg_left h3 ha0).trans (le_of_eq ?_)
          ring

end

end OnP
end PaperLean

/-! Part I: the numerator and the denominator as partition functions of polymers -/

open Finset MeasureTheory Matrix
open scoped BigOperators Classical

namespace PaperLean
namespace OnP

noncomputable section

theorem polyZ_congr {P Ω : Type} (inc : P → P → Prop) {z z' : P → Ω → ℂ} {Λ : Finset P} {ω : Ω} (h : ∀ Y ∈ Λ, z Y ω = z' Y ω) :
    polyZ inc z Λ ω = polyZ inc z' Λ ω := by
  rw [NmP.polyZ_eq, NmP.polyZ_eq]
  refine Finset.sum_congr rfl fun A hA => ?_
  rw [Finset.prod_congr rfl fun Y hY => h Y (Finset.mem_powerset.1 hA hY)]

variable {Q L : Type} [Fintype Q] [Fintype L] {d : Q → Q → ℕ} {cb : L → Q} {C : Matrix L L ℝ} {s : Sys Q} {P : Type} [Fintype P]
  {x : PData s L P} {o : P} {η κ₀ γ ε : ℝ}

/-- the expansion of the product over a set of pieces. -/
theorem expand (hC : C.PosDef) (hx : x.OK d cb C o η κ₀ γ ε) {J : P → P → Prop} (hr : ∀ a, J a a) (hs : ∀ a b, J a b → J b a) (Λ : Finset P) (ω : s.Om) :
    gE C (fun y => ∏ p ∈ Λ, (1 + x.F p y ω)) = polyZ (inc J) (fun Y ω => zeta J (Fm x C ω) Y) (Λ.powerset.erase ∅) ω := by
  rw [NmP.polyZ_eq, ← regroup hr hs (Fm x C ω) (Fm_empty hC ω) Λ]
  have e : (fun y => ∏ p ∈ Λ, (1 + x.F p y ω)) = fun y => ∑ X ∈ Λ.powerset, ∏ p ∈ X, x.F p y ω := by
    funext y; exact Finset.prod_one_add Λ
  rw [e, gE_sum hC Λ.powerset fun X => Bd.prod X fun p => F_bd hx p ω]
  rfl

/-- the numerator: the polymers that contain `o`. -/
theorem num_eq (hC : C.PosDef) (hx : x.OK d cb C o η κ₀ γ ε) {J : P → P → Prop} (hr : ∀ a, J a a) (hs : ∀ a b, J a b → J b a) (ω : s.Om) :
    x.N C o ω = ∑ Y ∈ univ.filter (fun Y : Finset P => o ∈ Y), zeta J (Fm x C ω) Y *
      polyZ (inc J) (fun Y ω => zeta J (Fm x C ω) Y) (((univ.erase o).powerset.erase ∅).filter fun X => ¬ inc J Y X) ω := by
  have h1 : x.N C o ω + x.Z C o ω = gE C fun y => ∏ p, (1 + x.F p y ω) := by
    have hb : Bd fun y => ∏ p ∈ univ.erase o, (1 + x.F p y ω) := by
      refine Bd.prod _ fun p => ?_
      obtain ⟨hm, B, hB⟩ := F_bd hx p ω
      exact ⟨measurable_const.add hm, 1 + B, fun y => (norm_add_le _ _).trans (by rw [norm_one]; linarith [hB y])⟩
    have hb2 : Bd fun y => x.F o y ω * ∏ p ∈ univ.erase o, (1 + x.F p y ω) := by
      obtain ⟨hm, B, hB⟩ := F_bd hx o ω
      obtain ⟨hm', B', hB'⟩ := hb
      refine ⟨hm.mul hm', B * B', fun y => ?_⟩
      rw [norm_mul]
      exact mul_le_mul (hB y) (hB' y) (norm_nonneg _) ((norm_nonneg _).trans (hB y))
    unfold PData.N PData.Z gE
    rw [← integral_add (hb2.integrable hC) (hb.integrable hC)]
    congr 1
    funext y
    show _ = (PRF1P.pdens C y : ℂ) * ∏ p, (1 + x.F p y ω)
    rw [← Finset.mul_prod_erase univ (fun p => 1 + x.F p y ω) (Finset.mem_univ o)]
    ring
  have h2 : x.Z C o ω = polyZ (inc J) (fun Y ω => zeta J (Fm x C ω) Y) ((univ.erase o).powerset.erase ∅) ω := expand hC hx hr hs _ ω
  rw [expand hC hx hr hs univ ω, h2] at h1
  have h3 : (univ : Finset P).powerset.erase ∅ = (univ.erase o).powerset.erase ∅ ∪ univ.filter (fun Y : Finset P => o ∈ Y) := by
    ext Y
    simp only [Finset.mem_erase, Finset.mem_powerset, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.subset_univ, and_true]
    constructor
    · intro hY
      by_cases ho : o ∈ Y
      · exact Or.inr ho
      · exact Or.inl ⟨hY, fun p hp => Finset.mem_erase.2 ⟨fun h => ho (h ▸ hp), Finset.mem_univ _⟩⟩
    · rintro (h | h)
      · exact h.1
      · exact Finset.ne_empty_of_mem h
  have h4 : Disjoint ((univ.erase o).powerset.erase ∅) (univ.filter fun Y : Finset P => o ∈ Y) := by
    rw [Finset.disjoint_left]
    intro Y hY hY'
    exact (Finset.mem_erase.1 (Finset.mem_powerset.1 (Finset.mem_erase.1 hY).2 (Finset.mem_filter.1 hY').2)).1 rfl
  have h5 := polyZ_add (inc J) (inc_symm hs) (fun Y ω => zeta J (Fm x C ω) Y) _ _ h4 (fun X hX Y hY =>
    Or.inr ⟨o, (Finset.mem_filter.1 hX).2, o, (Finset.mem_filter.1 hY).2, hr o⟩) ω
  have h6 := Eq.trans (show polyZ (inc J) (fun Y ω => zeta J (Fm x C ω) Y) ((univ : Finset P).powerset.erase ∅) ω = _ by
    rw [h3]
    congr! 1
    ext Y
    simp only [Finset.mem_union]) h5
  rw [h6] at h1
  linear_combination h1

omit [Fintype Q] [Fintype P] in
/-- the polymer `{o}`. -/
theorem zeta_single {J : P → P → Prop} (ω : s.Om) : zeta J (Fm x C ω) {o} = gE C fun y => x.F o y ω := by
  have h1 : cl J {o} = {{o}} := by
    unfold cl
    rw [Finset.image_singleton]
    congr 1
    ext p
    rw [mem_clus, Finset.mem_singleton]
    exact ⟨fun h => h.1, fun h => ⟨h, h ▸ Relation.ReflTransGen.refl⟩⟩
  unfold zeta PolymerGas.cumOf
  have h2 : PolymerGas.setParts ({({o} : Finset P)} : Finset (Finset P)) = {{{({o} : Finset P)}}} := by
    ext PP
    rw [PolymerGas.mem_setParts, Finset.mem_singleton]
    constructor
    · intro h
      obtain ⟨B, hB, hoB⟩ := h.exists_mem (Finset.mem_singleton_self ({o} : Finset P))
      have h3 : ∀ B' ∈ PP, B' = {{o}} := by
        intro B' hB'
        obtain ⟨b, hb⟩ := h.1 B' hB'
        have h4 := h.subset hB'
        rw [Finset.eq_singleton_iff_unique_mem]
        have h5 := Finset.mem_singleton.1 (h4 hb)
        exact ⟨h5 ▸ hb, fun b' hb' => Finset.mem_singleton.1 (h4 hb')⟩
      rw [Finset.eq_singleton_iff_unique_mem]
      exact ⟨h3 B hB ▸ hB, h3⟩
    · rintro rfl
      exact PolymerGas.isPart_singleton (Finset.singleton_nonempty _)
  rw [h1, h2, Finset.sum_singleton, Finset.card_singleton, PolymerGas.cc_one, one_mul, Finset.prod_singleton]
  unfold Fm
  congr 1
  funext y
  simp

omit [Fintype P] in
theorem cl_single {J : P → P → Prop} : cl J {o} = {{o}} ∧ clus J {o} o = {o} := by
  have h1 : clus J {o} o = {o} := by
    ext p
    rw [mem_clus, Finset.mem_singleton]
    exact ⟨fun h => h.1, fun h => ⟨h, h ▸ Relation.ReflTransGen.refl⟩⟩
  refine ⟨?_, h1⟩
  unfold cl
  rw [Finset.image_singleton, h1]

/-- the majorant of the polymer `{o}`. -/
theorem maj_single {J : P → P → Prop} (κ₁ : Sym2 P → ℝ) (κ₂ : Finset P → Finset P → ℝ) (v : P → ℝ) (N : ℕ) : maj J κ₁ κ₂ v N o {o} = 1 := by
  unfold maj
  rw [(cl_single (J := J) (o := o)).1, (cl_single (J := J) (o := o)).2, Finset.prod_singleton, PolymerGas.tps_singleton, mul_one]
  have h : PolymerGas.rtp κ₂ N ({({o} : Finset P)} : Finset (Finset P)) {o} = 1 := by
    cases N with
    | zero => simp [PolymerGas.rtp]
    | succ N =>
      have e : ({({o} : Finset P)} : Finset (Finset P)).erase {o} = ∅ := by simp
      simp only [PolymerGas.rtp]
      rw [ite_eq_left (Finset.mem_singleton_self _)]
      convert Finset.sum_singleton (fun PP : Finset (Finset (Finset P)) => ∏ B ∈ PP, ∑ c ∈ B, κ₂ {o} c * PolymerGas.rtp κ₂ N B c) ∅ using 1
      · refine Finset.sum_congr ?_ fun _ _ => rfl
        rw [← PolymerGas.setParts_empty]
        congr 1
        convert e
      · simp
  rw [h]
  simp

end

end OnP
end PaperLean

/-! Part J: the activity of a polymer against its majorant; the elementary estimates of the constants -/

open Finset MeasureTheory Matrix
open scoped BigOperators Classical

namespace PaperLean
namespace OnP

noncomputable section

variable {Q L : Type} [Fintype Q] [Fintype L] {d : Q → Q → ℕ} {cb : L → Q} {C : Matrix L L ℝ} {s : Sys Q} {P : Type} [Fintype P]
  {x : PData s L P} {o : P} {η γ ε : ℝ}

/-- the weight of a piece. -/
def vh (x : PData s L P) (n₀ : ℕ) (A γ : ℝ) (p : P) : ℝ :=
  (2 : ℝ) ^ (n₀ * (x.sp p).card) * x.a p * (A ^ (x.sp p).card * Real.exp (γ * (x.len p : ℝ))) ^ 2 * Real.exp ((x.sp p).card : ℝ)

/-- the weight of a piece, zero for the piece `o`. -/
def v0 (x : PData s L P) (o : P) (n₀ : ℕ) (A γ : ℝ) (p : P) : ℝ := if p = o then 0 else vh x n₀ A γ p

/-- the constant in the exponent. -/
def kap (n₀ : ℕ) (A : ℝ) : ℝ := (n₀ : ℝ) * Real.log 2 + 2 * Real.log A + 3

theorem kap_pos (n₀ : ℕ) {A : ℝ} (hA : 1 ≤ A) : 0 < kap n₀ A := by
  unfold kap
  have h1 := Real.log_nonneg hA
  have h2 := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)
  have h3 : (0 : ℝ) ≤ n₀ := Nat.cast_nonneg _
  positivity

omit [Fintype Q] [Fintype L] [Fintype P] in
theorem vh_eq (n₀ : ℕ) {A : ℝ} (hA : 1 ≤ A) (γ : ℝ) (p : P) :
    vh x n₀ A γ p * Real.exp (2 * ((x.sp p).card : ℝ)) = x.a p * Real.exp (kap n₀ A * ((x.sp p).card : ℝ) + 2 * γ * (x.len p : ℝ)) := by
  have hA0 : 0 < A := zero_lt_one.trans_le hA
  have h1 : (2 : ℝ) ^ (n₀ * (x.sp p).card) = Real.exp ((n₀ : ℝ) * Real.log 2 * ((x.sp p).card : ℝ)) := by
    rw [← Real.exp_log (show (0 : ℝ) < 2 ^ (n₀ * (x.sp p).card) by positivity), Real.log_pow]
    congr 1; push_cast; ring
  have h2 : A ^ (x.sp p).card = Real.exp (Real.log A * ((x.sp p).card : ℝ)) := by
    rw [← Real.exp_log (show (0 : ℝ) < A ^ (x.sp p).card by positivity), Real.log_pow]
    congr 1; ring
  unfold vh
  rw [h1, h2, ← Real.exp_add, sq, ← Real.exp_add, mul_comm (Real.exp _) (x.a p), mul_assoc, mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 2
  unfold kap
  ring

theorem vh_nonneg {κ₀ : ℝ} (hx : x.OK d cb C o η κ₀ γ ε) (n₀ : ℕ) (A : ℝ) (p : P) : 0 ≤ vh x n₀ A γ p :=
  mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (hx.a_nonneg p)) (sq_nonneg _)) (Real.exp_pos _).le

theorem v0_nonneg {κ₀ : ℝ} (hx : x.OK d cb C o η κ₀ γ ε) (n₀ : ℕ) (A : ℝ) (p : P) : 0 ≤ v0 x o n₀ A γ p := by
  unfold v0; split_ifs; exacts [le_rfl, vh_nonneg hx n₀ A p]

theorem v0_sum (n₀ : ℕ) {A : ℝ} (hA : 1 ≤ A) (hx : x.OK d cb C o η (kap n₀ A) γ ε) (q : Q) :
    ∑ p ∈ univ.filter (fun p => q ∈ x.sp p), v0 x o n₀ A γ p * Real.exp (2 * ((x.sp p).card : ℝ)) ≤ ε := by
  refine le_trans (le_of_eq ?_) (hx.sums q)
  rw [Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases h : p = o
  · simp [v0, h]
  · by_cases h' : q ∈ x.sp p
    · rw [ite_eq_left h', ite_eq_left ⟨h, h'⟩, ← vh_eq n₀ hA]
      simp [v0, h]
    · rw [ite_eq_right h', ite_eq_right fun h2 => h' h2.2]

/-- the activity against the majorant. -/
theorem act_le_maj {κ₀ : ℝ} (hx : x.OK d cb C o η κ₀ γ ε) {n₀ D N : ℕ} {A K μ E a : ℝ} (hK : 0 ≤ K) (ha : a ≤ 1) {Y : Finset P} {p₀ : P} (hp₀ : p₀ ∈ Y)
    (ho : o ∉ Y ∨ p₀ = o)
    (hE : MM d A γ (cu x.sp Y) ^ 2 * E ≤ (∏ p ∈ Y, (2 : ℝ) ^ (n₀ * (x.sp p).card) * x.a p) * (∏ c ∈ cl (JJ d x.sp D) Y, Wc d x.sp D A γ x.len c) *
          PolymerGas.rtp (fun a b => far d K μ (cu x.sp a) (cu x.sp b)) N (cl (JJ d x.sp D) Y) (clus (JJ d x.sp D) Y p₀)) (hd : Cubes Q d) :
    MM d A γ (cu x.sp Y) ^ 2 * E * Real.exp (a * ((cu x.sp Y).card : ℝ)) ≤ vh x n₀ A γ p₀ *
      maj (JJ d x.sp D) (kj d x.sp D ((A * Real.exp (γ * (D : ℝ))) ^ 2)) (fun a b => far d K μ (cu x.sp a) (cu x.sp b)) (v0 x o n₀ A γ) N p₀ Y := by
  have hs : ∀ a b, JJ d x.sp D a b → JJ d x.sp D b a := JJ_symm hd
  set J := JJ d x.sp D with hJ
  set R := PolymerGas.rtp (fun a b => far d K μ (cu x.sp a) (cu x.sp b)) N (cl J Y) (clus J Y p₀) with hR
  have hR0 : 0 ≤ R := PolymerGas.rtp_nonneg _ (fun _ _ => far_nonneg hK _ _) _ _ _
  set T := ∏ c ∈ cl J Y, PolymerGas.tps (kj d x.sp D ((A * Real.exp (γ * (D : ℝ))) ^ 2)) c with hT
  have hW : ∏ c ∈ cl J Y, Wc d x.sp D A γ x.len c = (∏ p ∈ Y, (A ^ (x.sp p).card * Real.exp (γ * (x.len p : ℝ))) ^ 2) * T := by
    unfold Wc
    rw [Finset.prod_mul_distrib]
    congr 1
    conv_rhs => rw [← cl_union hs Y]
    rw [Finset.prod_biUnion]
    · rfl
    · intro b hb b' hb' h
      exact (cl_part hs Y).2.1 b hb b' hb' h
  have hW0 : 0 ≤ ∏ c ∈ cl J Y, Wc d x.sp D A γ x.len c := Finset.prod_nonneg fun c _ => Wc_nonneg _ _
  have h1 : Real.exp (a * ((cu x.sp Y).card : ℝ)) ≤ ∏ p ∈ Y, Real.exp ((x.sp p).card : ℝ) := by
    rw [← Real.exp_sum]
    refine Real.exp_le_exp.2 (le_trans ?_ (cu_card x.sp Y))
    have h2 : (0 : ℝ) ≤ ((cu x.sp Y).card : ℝ) := Nat.cast_nonneg _
    nlinarith
  have ha0 : 0 ≤ ∏ p ∈ Y, (2 : ℝ) ^ (n₀ * (x.sp p).card) * x.a p := Finset.prod_nonneg fun p _ => mul_nonneg (by positivity) (hx.a_nonneg p)
  refine (mul_le_mul hE h1 (Real.exp_pos _).le (mul_nonneg (mul_nonneg ha0 hW0) hR0)).trans (le_of_eq ?_)
  have h3 : vh x n₀ A γ p₀ * ∏ p ∈ Y.erase p₀, v0 x o n₀ A γ p = ∏ p ∈ Y, vh x n₀ A γ p := by
    rw [← Finset.mul_prod_erase Y (vh x n₀ A γ) hp₀]
    congr 1
    refine Finset.prod_congr rfl fun p hp => ?_
    have hpo : p ≠ o := by
      rintro rfl
      rcases ho with h | h
      · exact h (Finset.mem_of_mem_erase hp)
      · exact Finset.ne_of_mem_erase hp h.symm
    simp [v0, hpo]
  unfold maj
  rw [← hR, ← hT, ← mul_assoc, ← mul_assoc, h3, hW]
  have h4 : ∏ p ∈ Y, vh x n₀ A γ p = (∏ p ∈ Y, (2 : ℝ) ^ (n₀ * (x.sp p).card) * x.a p) *
      (∏ p ∈ Y, (A ^ (x.sp p).card * Real.exp (γ * (x.len p : ℝ))) ^ 2) * ∏ p ∈ Y, Real.exp ((x.sp p).card : ℝ) := by
    unfold vh
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  rw [h4]
  ring

/-- `exp (δ k) - 1 ≤ δ exp (2 k)`. -/
theorem exp_sub_one_le {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (k : ℕ) : Real.exp (δ * (k : ℝ)) - 1 ≤ δ * Real.exp (2 * (k : ℝ)) := by
  have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
  have h2 := Real.add_one_le_exp (-(δ * (k : ℝ)))
  have h3 : Real.exp (δ * (k : ℝ)) * Real.exp (-(δ * (k : ℝ))) = 1 := by rw [← Real.exp_add]; simp
  have h4 := Real.exp_pos (δ * (k : ℝ))
  have h5 : Real.exp (δ * (k : ℝ)) - 1 ≤ δ * (k : ℝ) * Real.exp (δ * (k : ℝ)) := by nlinarith
  have h6 : Real.exp (δ * (k : ℝ)) ≤ Real.exp (k : ℝ) := Real.exp_le_exp.2 (by nlinarith)
  have h7 : (k : ℝ) ≤ Real.exp (k : ℝ) := by linarith [Real.add_one_le_exp (k : ℝ)]
  refine h5.trans ?_
  rw [two_mul, Real.exp_add, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul h7 h6 h4.le (Real.exp_pos _).le) h0

end

end OnP
end PaperLean

/-! Part K: the one-point theorem -/

open Finset MeasureTheory Matrix
open scoped BigOperators Classical

namespace PaperLean
namespace OnP

noncomputable section

section Main

variable {Q L : Type} [Fintype Q] [Fintype L] {d : Q → Q → ℕ} {cb : L → Q} {C : Matrix L L ℝ} {s : Sys Q} {P : Type} [Fintype P]
  {x : PData s L P} {o : P} {η γ ε : ℝ}

/-- the bound for one system of pieces, with the explicit constants. -/
theorem one_aux {A ν K₁ : ℝ} {n₀ D : ℕ} (hTB : TB d cb C ν η D K₁) (hL : TruncLinear) (hK : 0 ≤ K₁) (hη : 0 < η) (hC : C.PosDef) (hA : 1 ≤ A)
    (hγ : 0 ≤ γ) (hν0 : 0 < ν) (hν : 8 * γ ≤ ν) (hlip : s.Lip d A γ) (hd : Cubes Q d)
    (hcard : ∀ q, (univ.filter fun u => cb u = q).card ≤ n₀ ∧ ∃ u, cb u = q) (hε : 0 ≤ ε) (hx : x.OK d cb C o η (kap n₀ A) γ ε)
    {t Δ δ₁ δ₂ a : ℝ} (ht : t = A * Real.exp (γ * (D : ℝ))) (hΔ : Δ = (2 * (D : ℝ) + 1) ^ 3) (hδ₁ : δ₁ = t ^ 2 * Δ * ε) (hδ₂ : δ₂ = K₁ * A ^ 2 * S0 (ν / 4) * ε)
    (ha : a = 2 * (t * Δ * ε)) (h1 : δ₁ + δ₂ ≤ 1) (h2 : a ≤ 1) :
    (∀ ω, x.Z C o ω ≠ 0) ∧ ∀ q₀ ∈ x.sp o,
      s.NB q₀ (x.Ex C o) (x.a o * Real.exp (kap n₀ A * ((x.sp o).card : ℝ) + 2 * γ * (x.len o : ℝ))) ∧
      s.NB q₀ (fun ω => x.Ex C o ω - gE C fun y => x.F o y ω)
        ((a + (δ₁ + δ₂)) * (x.a o * Real.exp (kap n₀ A * ((x.sp o).card : ℝ) + 2 * γ * (x.len o : ℝ)))) := by
  -- the constants
  have hA0 : 0 ≤ A := zero_le_one.trans hA
  have ht1 : 1 ≤ t := by rw [ht]; exact one_le_ef (d := fun _ _ : Unit => D) hA hγ ((), ())
  have ht0 : 0 ≤ t := zero_le_one.trans ht1
  have hΔ1 : 1 ≤ Δ := by rw [hΔ]; exact one_le_pow₀ (by have : (0 : ℝ) ≤ D := Nat.cast_nonneg _; linarith)
  have hKA : 0 ≤ K₁ * A ^ 2 := mul_nonneg hK (sq_nonneg _)
  have hδ₁0 : 0 ≤ δ₁ := by rw [hδ₁]; positivity
  have hδ₂0 : 0 ≤ δ₂ := by rw [hδ₂]; exact mul_nonneg (mul_nonneg hKA (S0_nonneg _)) hε
  have ha0 : 0 ≤ a := by rw [ha]; positivity
  -- the polymers and their activities
  have hJr : ∀ p, JJ d x.sp D p p := JJ_refl hd hx.ne
  have hJs : ∀ p p', JJ d x.sp D p p' → JJ d x.sp D p' p := JJ_symm hd
  set J := JJ d x.sp D with hJ
  set ζ : Finset P → s.Om → ℂ := fun Y ω => zeta J (Fm x C ω) Y with hζ
  choose! E hE0 hENB hEm using fun Y (hY : Y.Nonempty) => zeta_bound hTB hL hK hη hC hA hγ hν hlip hd hcard hx Y hY
  set M0 : Finset P → ℝ := fun Y => MM d A γ (cu x.sp Y) with hM0
  have hM01 : ∀ Y, 1 ≤ M0 Y := fun Y => one_le_MM hA hγ _
  set N := Fintype.card (Finset P) with hN
  set mj : P → Finset P → ℝ := fun p₀ Y => maj J (kj d x.sp D (t ^ 2)) (fun a b => far d (K₁ * A ^ 2) (ν / 4) (cu x.sp a) (cu x.sp b)) (v0 x o n₀ A γ) N p₀ Y
    with hmj
  set g : Finset P → ℝ := fun Y => M0 Y ^ 2 * E Y * Real.exp (a * ((cu x.sp Y).card : ℝ)) with hg
  have hg0 : ∀ Y, Y.Nonempty → 0 ≤ g Y := fun Y hY => mul_nonneg (mul_nonneg (sq_nonneg _) (hE0 Y hY)) (Real.exp_pos _).le
  have hgm : ∀ (Y : Finset P) (p₀ : P), p₀ ∈ Y → (o ∉ Y ∨ p₀ = o) → g Y ≤ vh x n₀ A γ p₀ * mj p₀ Y := by
    intro Y p₀ hp₀ ho
    have h := act_le_maj (N := N) (a := a) hx hKA h2 hp₀ ho (hEm Y ⟨p₀, hp₀⟩ p₀ hp₀ N (Nat.le_succ _)) hd
    rw [← ht] at h
    exact h
  have hv0 := v0_nonneg hx n₀ A
  have hvs := v0_sum n₀ hA hx
  have hmj0 : ∀ p₀ Y, 0 ≤ mj p₀ Y := fun p₀ Y => maj_nonneg (kj_nonneg (sq_nonneg _)) (fun _ _ => far_nonneg hKA _ _) hv0 N p₀ Y
  have hmjs : ∀ p₀, ∑ Y ∈ univ.filter (fun Y : Finset P => p₀ ∈ Y), mj p₀ Y ≤ Real.exp ((δ₁ + δ₂) * ((x.sp p₀).card : ℝ)) := by
    intro p₀
    have h := maj_sum2 (D := D) (U := t ^ 2) (K := K₁ * A ^ 2) (μ := ν / 4) hd hv0 (sq_nonneg _) hKA (by linarith) hε hvs
      (by rw [← hΔ, ← hδ₁]; linarith) (by rw [← hδ₂]; linarith) N p₀
    rw [← hΔ, ← hδ₁, ← hδ₂] at h
    exact h
  -- the activities without `o`
  set h : Finset P → ℝ := fun Y => if Y.Nonempty ∧ o ∉ Y then g Y else 0 with hh
  have hh0 : ∀ Y, 0 ≤ h Y := fun Y => by
    simp only [hh]; split_ifs with h3; exacts [hg0 Y h3.1, le_rfl]
  have hhq : ∀ q, ∑ Y ∈ univ.filter (fun Y : Finset P => q ∈ cu x.sp Y), h Y ≤ ε := by
    intro q
    refine (union_sum h hh0 q).trans (le_trans (Finset.sum_le_sum fun p₀ _ => ?_) (hvs q))
    have h3 : ∀ Y ∈ univ.filter (fun Y : Finset P => p₀ ∈ Y), h Y ≤ v0 x o n₀ A γ p₀ * mj p₀ Y := by
      intro Y hY
      have hY := (Finset.mem_filter.1 hY).2
      simp only [hh]
      split_ifs with h4
      · have hpo : p₀ ≠ o := fun e => h4.2 (e ▸ hY)
        have h5 := hgm Y p₀ hY (Or.inl h4.2)
        simpa [v0, hpo] using h5
      · exact mul_nonneg (hv0 _) (hmj0 _ _)
    refine (Finset.sum_le_sum h3).trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ((hmjs p₀).trans (Real.exp_le_exp.2 ?_)) (hv0 _)
    exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  -- the ratio of partition functions
  obtain ⟨qs, hqs⟩ := hx.ne o
  set z : Finset P → s.Om → ℂ := fun Y ω => if Y.Nonempty ∧ o ∉ Y then ζ Y ω else 0 with hz
  set c : Finset P → Finset Q := fun Y => if Y.Nonempty then cu x.sp Y else {qs} with hc
  have hcY : ∀ Y : Finset P, Y.Nonempty → c Y = cu x.sp Y := fun Y hY => by simp only [hc]; rw [ite_eq_left hY]
  have hcne : ∀ Y, (c Y).Nonempty := by
    intro Y
    by_cases hY : Y.Nonempty
    · rw [hcY Y hY]
      obtain ⟨p, hp⟩ := hY
      obtain ⟨q, hq⟩ := hx.ne p
      exact ⟨q, Finset.mem_biUnion.2 ⟨p, hp, hq⟩⟩
    · simp only [hc]; rw [ite_eq_right hY]; exact Finset.singleton_nonempty _
  set ρ : Finset P → ℝ := fun Y => if Y.Nonempty ∧ o ∉ Y then M0 Y * E Y else 0 with hρ
  have hterm : ∀ Y, t * ρ Y * MM d A γ (c Y) * Real.exp (a * ((c Y).card : ℝ)) = t * h Y := by
    intro Y
    simp only [hρ, hh]
    split_ifs with h3
    · rw [hcY Y h3.1]; simp only [hg, hM0]; ring
    · ring
  have hsingle : ∀ Y, h Y ≤ ε := by
    intro Y
    by_cases hY : Y.Nonempty
    · obtain ⟨q, hq⟩ := hcne Y
      rw [hcY Y hY] at hq
      exact (Finset.single_le_sum (f := h) (fun Y _ => hh0 Y) (Finset.mem_filter.2 ⟨Finset.mem_univ Y, hq⟩)).trans (hhq q)
    · simp only [hh]; rw [ite_eq_right fun h3 => hY h3.1]; exact hε
  have hR := ratioBound (Q := Q) (P := Finset P) s (inc J) z c (fun q Y => ∃ q' ∈ c Y, d q q' ≤ D) ρ (fun Y => MM d A γ (c Y)) t a
    inc_refl (inc_symm hJs)
    (fun Y => by simp only [hρ]; split_ifs with h3; exacts [mul_nonneg (zero_le_one.trans (hM01 Y)) (hE0 Y h3.1), le_rfl])
    (fun Y => one_le_MM hA hγ _) ht1 ha0
    (fun Y q hq => by
      simp only [hρ, hz]
      by_cases h3 : Y.Nonempty ∧ o ∉ Y
      · simp only [h3, not_false_eq_true, and_self, ite_true]
        rw [hcY Y h3.1] at hq
        exact hENB Y h3.1 q hq
      · simp only [h3, ite_false]
        simpa using Sys.NB.const (s := s) q 0)
    (fun X Y hXY => by
      rcases hXY with rfl | ⟨p, hp, p', hp', q, hq, q', hq', hdq⟩
      · obtain ⟨q, hq⟩ := hcne X
        exact ⟨q, hq, q, hq, by rw [hd.self]; exact Nat.zero_le _⟩
      · refine ⟨q, ?_, q', ?_, hdq⟩
        · rw [hcY X ⟨p, hp⟩]; exact Finset.mem_biUnion.2 ⟨p, hp, hq⟩
        · rw [hcY Y ⟨p', hp'⟩]; exact Finset.mem_biUnion.2 ⟨p', hp', hq'⟩)
    (fun q Y hqY => by
      obtain ⟨q', hq', hdq⟩ := hqY
      refine ⟨q', hq', fun F B hF => (Sys.NB.move hlip q q' hA0 hF).mono ?_⟩
      refine mul_le_mul_of_nonneg_right ?_ hF.nonneg
      rw [ht]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hγ)) hA0
      exact_mod_cast hdq)
    (fun X H B hHB q₀ hq₀ => by
      obtain ⟨G, hG, hM⟩ := MM_exists d A γ (c X)
      rw [hM]
      exact merge s d A γ hA hγ hlip hd.symm (c X) G hG H B hHB q₀ hq₀)
    (fun Y => by
      rw [hterm]
      have h3 : t * h Y ≤ t * ε := mul_le_mul_of_nonneg_left (hsingle Y) ht0
      have h4 : t * ε ≤ t * Δ * ε := by
        have : t * ε * 1 ≤ t * ε * Δ := mul_le_mul_of_nonneg_left hΔ1 (mul_nonneg ht0 hε)
        linarith
      linarith)
    (fun q => by
      simp only [hterm]
      rw [← Finset.mul_sum, ha]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ ht0
      have h3 := near_sum hd (cu x.sp) h hh0 ε hhq hε {q} D
      rw [Finset.card_singleton, Nat.cast_one, one_mul, ← hΔ] at h3
      refine le_trans ?_ h3
      rw [Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_le_sum fun Y _ => ?_
      by_cases hY : Y.Nonempty
      · rw [hcY Y hY]
        split_ifs with h6 h7 h7
        · exact le_rfl
        · exact absurd ⟨q, Finset.mem_singleton_self q, h6⟩ h7
        · exact hh0 Y
        · exact le_rfl
      · have h5 : h Y = 0 := by simp only [hh]; rw [ite_eq_right fun h3 => hY h3.1]
        rw [h5]; simp)
    ((univ.erase o).powerset.erase ∅)
  have hzζ : ∀ (Λ : Finset (Finset P)), Λ ⊆ (univ.erase o).powerset.erase ∅ → ∀ ω, polyZ (inc J) z Λ ω = polyZ (inc J) ζ Λ ω := by
    intro Λ hΛ ω
    refine polyZ_congr (inc J) fun Y hY => ?_
    have h3 := Finset.mem_erase.1 (hΛ hY)
    have h4 : Y.Nonempty ∧ o ∉ Y := ⟨Finset.nonempty_iff_ne_empty.2 h3.1, fun ho => (Finset.mem_erase.1 (Finset.mem_powerset.1 h3.2 ho)).1 rfl⟩
    simp only [hz]
    rw [ite_eq_left h4]
  have hZ : ∀ ω, x.Z C o ω = polyZ (inc J) z ((univ.erase o).powerset.erase ∅) ω := fun ω => by
    rw [hzζ _ (Finset.Subset.refl _) ω]
    exact expand hC hx hJr hJs _ ω
  have hZ0 : ∀ ω, x.Z C o ω ≠ 0 := fun ω => by rw [hZ]; exact hR.1 ω
  refine ⟨hZ0, fun q₀ hq₀ => ?_⟩
  -- the ratios
  set r : Finset P → s.Om → ℂ := fun Y ω => polyZ (inc J) z (((univ.erase o).powerset.erase ∅).filter fun X => ¬ inc J Y X) ω /
    polyZ (inc J) z ((univ.erase o).powerset.erase ∅) ω with hr
  set So := univ.filter (fun Y : Finset P => o ∈ Y) with hSo
  have hEx : ∀ ω, x.Ex C o ω = ∑ Y ∈ So, ζ Y ω * r Y ω := by
    intro ω
    unfold PData.Ex
    rw [num_eq hC hx hJr hJs ω, hZ ω, Finset.sum_div]
    refine Finset.sum_congr rfl fun Y _ => ?_
    simp only [hr]
    rw [hzζ (((univ.erase o).powerset.erase ∅).filter fun X => ¬ inc J Y X) (Finset.filter_subset _ _) ω, mul_div_assoc]
  have hoq : ∀ Y ∈ So, q₀ ∈ cu x.sp Y := fun Y hY => Finset.mem_biUnion.2 ⟨o, (Finset.mem_filter.1 hY).2, hq₀⟩
  have hYne : ∀ Y ∈ So, Y.Nonempty := fun Y hY => ⟨o, (Finset.mem_filter.1 hY).2⟩
  have hrY : ∀ Y ∈ So, s.NB q₀ (r Y) (M0 Y * Real.exp (a * ((cu x.sp Y).card : ℝ))) ∧
      s.NB q₀ (fun ω => r Y ω - 1) (M0 Y * (Real.exp (a * ((cu x.sp Y).card : ℝ)) - 1)) := by
    intro Y hY
    have h3 := hR.2 Y q₀ (by rw [hcY Y (hYne Y hY)]; exact hoq Y hY)
    rw [hcY Y (hYne Y hY)] at h3
    exact h3
  have hterms : ∀ Y ∈ So, s.NB q₀ (fun ω => ζ Y ω * r Y ω) (g Y) := by
    intro Y hY
    refine ((hENB Y (hYne Y hY) q₀ (hoq Y hY)).mul (hrY Y hY).1).mono (le_of_eq ?_)
    simp only [hg, hM0]; ring
  have hvo : 0 ≤ vh x n₀ A γ o := vh_nonneg hx n₀ A o
  have hgo : ∀ Y ∈ So, g Y ≤ vh x n₀ A γ o * mj o Y := fun Y hY => hgm Y o (Finset.mem_filter.1 hY).2 (Or.inr rfl)
  have hvoe := vh_eq (x := x) n₀ hA γ o
  have hk : (0 : ℝ) ≤ ((x.sp o).card : ℝ) := Nat.cast_nonneg _
  constructor
  · refine ((Sys.NB.sum So hterms).congr hEx).mono ?_
    refine (Finset.sum_le_sum hgo).trans ?_
    rw [← Finset.mul_sum, ← hvoe]
    refine mul_le_mul_of_nonneg_left ((hmjs o).trans (Real.exp_le_exp.2 ?_)) hvo
    exact mul_le_mul_of_nonneg_right (by linarith) hk
  · have hoS : ({o} : Finset P) ∈ So := Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_singleton_self o⟩
    have hcuo : cu x.sp {o} = x.sp o := Finset.singleton_biUnion
    have h3 := ((hENB {o} (hYne _ hoS) q₀ (hoq _ hoS)).mul (hrY _ hoS).2).add
      (Sys.NB.sum (So.erase {o}) fun Y hY => hterms Y (Finset.mem_of_mem_erase hY))
    refine (h3.congr fun ω => ?_).mono ?_
    · rw [hEx ω, ← Finset.add_sum_erase So _ hoS]
      have h4 : ζ {o} ω = gE C fun y => x.F o y ω := zeta_single ω
      rw [← h4]
      simp only [hζ]
      ring
    · have h5 : mj o {o} = 1 := maj_single _ _ _ _
      have h6 := hgo _ hoS
      rw [h5, mul_one] at h6
      have h7 : M0 {o} ^ 2 * E {o} ≤ vh x n₀ A γ o := by
        refine le_trans ?_ h6
        simp only [hg]
        exact le_mul_of_one_le_right (mul_nonneg (sq_nonneg _) (hE0 _ (hYne _ hoS))) (Real.one_le_exp (mul_nonneg ha0 (Nat.cast_nonneg _)))
      have h8 := exp_sub_one_le ha0 h2 (x.sp o).card
      have h9 := exp_sub_one_le (add_nonneg hδ₁0 hδ₂0) h1 (x.sp o).card
      have h10 : 0 ≤ Real.exp (a * ((x.sp o).card : ℝ)) - 1 := sub_nonneg.2 (Real.one_le_exp (mul_nonneg ha0 hk))
      have h11 : M0 {o} * E {o} * (M0 {o} * (Real.exp (a * ((cu x.sp {o}).card : ℝ)) - 1)) ≤ vh x n₀ A γ o * (a * Real.exp (2 * ((x.sp o).card : ℝ))) := by
        rw [hcuo]
        calc _ = M0 {o} ^ 2 * E {o} * (Real.exp (a * ((x.sp o).card : ℝ)) - 1) := by ring
          _ ≤ _ := mul_le_mul h7 h8 h10 hvo
      have h12 : ∑ Y ∈ So.erase {o}, g Y ≤ vh x n₀ A γ o * ((δ₁ + δ₂) * Real.exp (2 * ((x.sp o).card : ℝ))) := by
        refine (Finset.sum_le_sum fun Y hY => hgo Y (Finset.mem_of_mem_erase hY)).trans ?_
        rw [← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left (le_trans ?_ h9) hvo
        have h13 := Finset.add_sum_erase So (mj o) hoS
        rw [h5] at h13
        have h14 := hmjs o
        linarith
      refine (add_le_add h11 h12).trans (le_of_eq ?_)
      rw [← hvoe]
      ring

end Main

end

end OnP

/-- **The one-point theorem**, from the truncated expectation of the Gaussian and its linearity. -/
theorem onePoint (hT : TruncBound) (hL : TruncLinear) : OnePoint := by
  intro c₁ c₂ K ν η A γ n₀ hc₁ hc₂ hK hν hη hη1 hA hγ hγν
  obtain ⟨D, K₁, hK₁, hTB⟩ := hT c₁ c₂ K ν η n₀ hc₁ hc₂ hK hν hη hη1
  set t : ℝ := A * Real.exp (γ * (D : ℝ)) with ht
  set Δ : ℝ := (2 * (D : ℝ) + 1) ^ 3 with hΔ
  set S : ℝ := K₁ * A ^ 2 * OnP.S0 (ν / 4) with hS
  have hA0 : 0 ≤ A := zero_le_one.trans hA
  have ht0 : 0 ≤ t := mul_nonneg hA0 (Real.exp_pos _).le
  have hΔ0 : 0 ≤ Δ := by positivity
  have hS0 : 0 ≤ S := mul_nonneg (mul_nonneg hK₁.le (sq_nonneg _)) (OnP.S0_nonneg _)
  set c : ℝ := 2 * (t * Δ) + (t ^ 2 * Δ + S) with hc
  have hc0 : 0 ≤ c := by positivity
  refine ⟨OnP.kap n₀ A, 1 / (1 + c), 1 + c, OnP.kap_pos n₀ hA, by positivity, by positivity, ?_⟩
  intro Q L _ _ d cb C hd hcard hC s hlip P _ x o ε hε hε1 hx
  have h1 : c * ε ≤ 1 := by
    have h2 : (1 + c) * ε ≤ (1 + c) * (1 / (1 + c)) := mul_le_mul_of_nonneg_left hε1 (by positivity)
    rw [mul_one_div_cancel (by positivity)] at h2
    linarith
  have h3 : 0 ≤ t * Δ * ε := by positivity
  have h4 : 0 ≤ t ^ 2 * Δ * ε := by positivity
  have h5 : 0 ≤ S * ε := mul_nonneg hS0 hε
  have h6 : c * ε = 2 * (t * Δ * ε) + (t ^ 2 * Δ * ε + S * ε) := by rw [hc]; ring
  have key := OnP.one_aux (o := o) (hTB Q L d cb C hd (fun q => (hcard q).1) hC) hL hK₁.le hη (OnP.pd_of_cov hc₁ hC) hA hγ hν hγν hlip hd hcard hε hx
    ht hΔ rfl rfl rfl (by linarith) (by linarith)
  refine ⟨key.1, fun q₀ hq₀ => ⟨(key.2 q₀ hq₀).1.mono ?_, (key.2 q₀ hq₀).2.mono ?_⟩⟩
  · have h7 : 0 ≤ x.a o * Real.exp (OnP.kap n₀ A * ((x.sp o).card : ℝ) + 2 * γ * (x.len o : ℝ)) := mul_nonneg (hx.a_nonneg o) (Real.exp_pos _).le
    nlinarith
  · have h7 : 0 ≤ x.a o * Real.exp (OnP.kap n₀ A * ((x.sp o).card : ℝ) + 2 * γ * (x.len o : ℝ)) := mul_nonneg (hx.a_nonneg o) (Real.exp_pos _).le
    have h8 : 2 * (t * Δ * ε) + (t ^ 2 * Δ * ε + K₁ * A ^ 2 * OnP.S0 (ν / 4) * ε) ≤ (1 + c) * ε := by
      have h9 : K₁ * A ^ 2 * OnP.S0 (ν / 4) * ε = S * ε := rfl
      rw [h9]; linarith
    refine (mul_le_mul_of_nonneg_right h8 h7).trans (le_of_eq ?_)
    ring

end PaperLean

#print axioms PaperLean.onePoint
