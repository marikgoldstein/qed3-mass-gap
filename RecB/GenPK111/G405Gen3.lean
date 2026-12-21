import ShipBase.B3
import NewLean.Lib.PolymerGasBasic
import NewLean.Lib.PolymerGasCumulant

set_option autoImplicit false

set_option linter.unusedSectionVars false

set_option linter.style.longLine false

noncomputable section

namespace RecB.GenPK111.G405

open Finset

open scoped Classical

section Generic

variable {κ : Type*} [Fintype κ] [DecidableEq κ] (J : κ → κ → Prop)

def jr (S : Finset κ) : κ → κ → Prop :=
  Relation.ReflTransGen (fun A B => A ∈ S ∧ B ∈ S ∧ J A B)

def cls (S : Finset κ) (p : κ) : Finset κ := S.filter (jr J S p)

def compsS (S : Finset κ) : Finset (Finset κ) := S.image (cls J S)

def Far (S T : Finset κ) : Prop := ∀ p ∈ S, ∀ q ∈ T, ¬ J p q

def JConn (b : Finset κ) : Prop := b.Nonempty ∧ ∀ i ∈ b, ∀ j ∈ b, jr J b i j

variable {J}

lemma jr_symm (hJs : ∀ a b, J a b → J b a) {S : Finset κ} {i j : κ} (h : jr J S i j) : jr J S j i := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head ⟨hbc.2.1, hbc.1, hJs _ _ hbc.2.2⟩ ih

lemma jr_mem {S : Finset κ} {i j : κ} (h : jr J S i j) (hi : i ∈ S) : j ∈ S := by
  induction h with
  | refl => exact hi
  | tail _ hbc _ => exact hbc.2.1

lemma jr_mono {S T : Finset κ} (hsub : S ⊆ T) {i j : κ} (h : jr J S i j) : jr J T i j := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact ih.tail ⟨hsub hbc.1, hsub hbc.2.1, hbc.2.2⟩

lemma mem_cls {S : Finset κ} {i j : κ} : j ∈ cls J S i ↔ j ∈ S ∧ jr J S i j := by
  simp [cls]

lemma cls_eq (hJs : ∀ a b, J a b → J b a) {S : Finset κ} {i j : κ} (hj : j ∈ cls J S i) :
    cls J S j = cls J S i := by
  rw [mem_cls] at hj
  ext k
  rw [mem_cls, mem_cls]
  constructor
  · rintro ⟨hk, h⟩
    exact ⟨hk, hj.2.trans h⟩
  · rintro ⟨hk, h⟩
    exact ⟨hk, (jr_symm hJs hj.2).trans h⟩

lemma self_mem_cls {S : Finset κ} {i : κ} (hi : i ∈ S) : i ∈ cls J S i :=
  mem_cls.2 ⟨hi, Relation.ReflTransGen.refl⟩

lemma compsS_isPart (hJs : ∀ a b, J a b → J b a) (S : Finset κ) : PolymerGas.IsPart S (compsS J S) := by
  refine ⟨?_, ?_, ?_⟩
  · intro b hb
    rw [compsS, mem_image] at hb
    obtain ⟨i, hi, rfl⟩ := hb
    exact ⟨i, self_mem_cls hi⟩
  · intro b hb c hc hbc
    rw [compsS, mem_image] at hb hc
    obtain ⟨i, hi, rfl⟩ := hb
    obtain ⟨j, hj, rfl⟩ := hc
    rw [Finset.disjoint_left]
    intro k hki hkj
    apply hbc
    rw [← cls_eq hJs hki, ← cls_eq hJs hkj]
  · ext k
    simp only [mem_biUnion, id, compsS, mem_image]
    constructor
    · rintro ⟨_, ⟨i, _, rfl⟩, hk⟩
      exact (mem_cls.1 hk).1
    · intro hk
      exact ⟨_, ⟨k, hk, rfl⟩, self_mem_cls hk⟩

lemma jr_cls {S : Finset κ} {i j k : κ} (hj : j ∈ cls J S i) (h : jr J S j k) :
    jr J (cls J S i) j k := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail a a' _ hstep ih =>
    have ha : a ∈ cls J S i := jr_mem ih hj
    have ha' : a' ∈ cls J S i := by
      rw [mem_cls] at ha ⊢
      exact ⟨hstep.2.1, ha.2.tail hstep⟩
    exact ih.tail ⟨ha, ha', hstep.2.2⟩

lemma jconn_of_mem_comps (hJs : ∀ a b, J a b → J b a) {S b : Finset κ} (hb : b ∈ compsS J S) :
    JConn J b := by
  rw [compsS, mem_image] at hb
  obtain ⟨i, hi, rfl⟩ := hb
  refine ⟨⟨i, self_mem_cls hi⟩, fun j hj k hk => ?_⟩
  have hj' := mem_cls.1 hj
  have hk' := mem_cls.1 hk
  exact jr_cls hj ((jr_symm hJs hj'.2).trans hk'.2)

lemma far_of_mem_comps (hJs : ∀ a b, J a b → J b a) {S b c : Finset κ} (hb : b ∈ compsS J S)
    (hc : c ∈ compsS J S) (hbc : b ≠ c) : Far J b c := by
  rw [compsS, mem_image] at hb hc
  obtain ⟨i, hi, rfl⟩ := hb
  obtain ⟨j, hj, rfl⟩ := hc
  intro a ha a' ha' hJ
  apply hbc
  have ha1 := mem_cls.1 ha
  have ha1' := mem_cls.1 ha'
  have hstep : jr J S a a' := Relation.ReflTransGen.single ⟨ha1.1, ha1'.1, hJ⟩
  have : a' ∈ cls J S i := mem_cls.2 ⟨ha1'.1, ha1.2.trans hstep⟩
  rw [← cls_eq hJs this, cls_eq hJs ha']

lemma compsS_eq_of {BB : Finset (Finset κ)} (hconn : ∀ b ∈ BB, JConn J b)
    (hfar : ∀ b ∈ BB, ∀ c ∈ BB, b ≠ c → Far J b c) :
    compsS J (BB.biUnion id) = BB := by
  have key : ∀ b ∈ BB, ∀ i ∈ b, cls J (BB.biUnion id) i = b := by
    intro b hb i hi
    ext j
    rw [mem_cls]
    constructor
    · rintro ⟨-, h⟩
      induction h with
      | refl => exact hi
      | @tail a a' _ hstep ih =>
        obtain ⟨c, hc, ha'c⟩ := mem_biUnion.1 hstep.2.1
        by_cases hcb : c = b
        · rw [← hcb]; exact ha'c
        · exact absurd hstep.2.2 (hfar b hb c hc (Ne.symm hcb) a ih a' ha'c)
    · intro hj
      refine ⟨mem_biUnion.2 ⟨b, hb, hj⟩, ?_⟩
      exact jr_mono (fun k hk => mem_biUnion.2 ⟨b, hb, hk⟩) ((hconn b hb).2 i hi j hj)
  ext b
  simp only [compsS, mem_image]
  constructor
  · rintro ⟨i, hi, rfl⟩
    obtain ⟨c, hc, hic⟩ := mem_biUnion.1 hi
    rw [key c hc i hic]
    exact hc
  · intro hb
    obtain ⟨i, hi⟩ := (hconn b hb).1
    exact ⟨i, mem_biUnion.2 ⟨b, hb, hi⟩, key b hb i hi⟩

lemma biUnion_inst_eq {α β : Type*} (s : Finset α) (t : α → Finset β) (i1 i2 : DecidableEq β) :
    @Finset.biUnion α β i1 s t = @Finset.biUnion α β i2 s t := by
  cases Subsingleton.elim i1 i2; rfl

lemma biUnion_compsS (hJs : ∀ a b, J a b → J b a) (S : Finset κ) : (compsS J S).biUnion id = S :=
  (biUnion_inst_eq _ _ _ _).trans (compsS_isPart hJs S).2.2

lemma subset_of_mem_compsS {S b : Finset κ} (hb : b ∈ compsS J S) : b ⊆ S := by
  rw [compsS, mem_image] at hb
  obtain ⟨i, _, rfl⟩ := hb
  exact filter_subset _ _

lemma ok_biUnion (Ok : Finset κ → Prop) (hOk0 : Ok ∅)
    (hun : ∀ S T, Ok S → Ok T → Far J S T → Ok (S ∪ T)) :
    ∀ A : Finset (Finset κ), (∀ T ∈ A, Ok T) → (∀ T ∈ A, ∀ T' ∈ A, T ≠ T' → Far J T T') →
      Ok (A.biUnion id) := by
  intro A
  induction A using Finset.induction_on with
  | empty => intro _ _; simpa using hOk0
  | @insert T A hT ih =>
    intro hok hfar
    rw [biUnion_insert]
    apply hun _ _ (hok T (mem_insert_self T A))
    · exact ih (fun T' hT' => hok T' (mem_insert_of_mem hT'))
        (fun T₁ h₁ T₂ h₂ h12 => hfar T₁ (mem_insert_of_mem h₁) T₂ (mem_insert_of_mem h₂) h12)
    · intro p hp q hq
      obtain ⟨T', hT', hqT'⟩ := mem_biUnion.1 hq
      have hne : T ≠ T' := by rintro rfl; exact hT hT'
      exact hfar T (mem_insert_self T A) T' (mem_insert_of_mem hT') hne p hp q hqT'

end Generic

end RecB.GenPK111.G405

end
