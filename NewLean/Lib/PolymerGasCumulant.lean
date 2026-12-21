import ShipBase.B3

open Finset

namespace PolymerGas

open scoped Classical

set_option linter.unusedSectionVars false

set_option linter.style.longLine false

noncomputable section

section Parts

variable {ι : Type*}

def IsPart (I : Finset ι) (PP : Finset (Finset ι)) : Prop :=
  (∀ P ∈ PP, P.Nonempty) ∧ (∀ P ∈ PP, ∀ Q ∈ PP, P ≠ Q → Disjoint P Q) ∧ PP.biUnion id = I

def setParts (I : Finset ι) : Finset (Finset (Finset ι)) := I.powerset.powerset.filter (IsPart I)

lemma mem_setParts {I : Finset ι} {PP : Finset (Finset ι)} : PP ∈ setParts I ↔ IsPart I PP := by
  simp only [setParts, mem_filter, mem_powerset, and_iff_right_iff_imp]
  intro h P hP
  rw [mem_powerset, ← h.2.2]
  exact subset_biUnion_of_mem id hP

lemma IsPart.subset {I : Finset ι} {PP : Finset (Finset ι)} (h : IsPart I PP) {P : Finset ι} (hP : P ∈ PP) :
    P ⊆ I := by
  rw [← h.2.2]
  exact subset_biUnion_of_mem id hP

lemma IsPart.exists_mem {I : Finset ι} {PP : Finset (Finset ι)} (h : IsPart I PP) {i : ι} (hi : i ∈ I) :
    ∃ P ∈ PP, i ∈ P := by
  rw [← h.2.2, mem_biUnion] at hi
  simpa using hi

lemma IsPart.eq_of_mem {I : Finset ι} {PP : Finset (Finset ι)} (h : IsPart I PP) {P Q : Finset ι}
    (hP : P ∈ PP) (hQ : Q ∈ PP) {i : ι} (hiP : i ∈ P) (hiQ : i ∈ Q) : P = Q := by
  by_contra hne
  exact Finset.disjoint_left.1 (h.2.1 P hP Q hQ hne) hiP hiQ

lemma IsPart.card_filter_mem {I : Finset ι} {PP : Finset (Finset ι)} (h : IsPart I PP) {i : ι}
    (hi : i ∈ I) : (PP.filter (fun P => i ∈ P)).card = 1 := by
  obtain ⟨P, hP, hiP⟩ := h.exists_mem hi
  rw [card_eq_one]
  refine ⟨P, ?_⟩
  ext Q
  simp only [mem_filter, mem_singleton]
  constructor
  · rintro ⟨hQ, hiQ⟩
    exact h.eq_of_mem hQ hP hiQ hiP
  · rintro rfl
    exact ⟨hP, hiP⟩

lemma setParts_empty : setParts (∅ : Finset ι) = {∅} := by
  ext PP
  rw [mem_setParts, mem_singleton]
  constructor
  · intro h
    rw [eq_empty_iff_forall_notMem]
    intro P hP
    obtain ⟨x, hx⟩ := h.1 P hP
    exact notMem_empty x (h.subset hP hx)
  · rintro rfl
    refine ⟨by simp, by simp, by simp⟩

lemma isPart_singleton {I : Finset ι} (hI : I.Nonempty) : IsPart I {I} :=
  ⟨by simpa using hI, by simp, by simp⟩

lemma IsPart.eq_singleton_of_card {I : Finset ι} {PP : Finset (Finset ι)} (h : IsPart I PP)
    (hc : PP.card = 1) : PP = {I} := by
  obtain ⟨P, rfl⟩ := card_eq_one.1 hc
  have : ({P} : Finset (Finset ι)).biUnion id = I := h.2.2
  simp only [singleton_biUnion, id] at this
  rw [this]

lemma IsPart.nonempty_of_nonempty {I : Finset ι} {PP : Finset (Finset ι)} (h : IsPart I PP)
    (hI : I.Nonempty) : PP.Nonempty := by
  obtain ⟨i, hi⟩ := hI
  obtain ⟨P, hP, -⟩ := h.exists_mem hi
  exact ⟨P, hP⟩

lemma notMem_of_isPart_sdiff {I D : Finset ι} {QQ : Finset (Finset ι)} (hD : D.Nonempty)
    (hQQ : IsPart (I \ D) QQ) : D ∉ QQ := by
  intro hmem
  obtain ⟨x, hx⟩ := hD
  have := hQQ.subset hmem hx
  rw [mem_sdiff] at this
  exact this.2 hx

lemma isPart_insert {I D : Finset ι} {QQ : Finset (Finset ι)} (hD : D.Nonempty) (hDI : D ⊆ I)
    (hQQ : IsPart (I \ D) QQ) : IsPart I (insert D QQ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro P hP
    rw [mem_insert] at hP
    rcases hP with rfl | hP
    · exact hD
    · exact hQQ.1 P hP
  · intro P hP Q hQ hPQ
    rw [mem_insert] at hP hQ
    have hdisj : ∀ R ∈ QQ, Disjoint D R := by
      intro R hR
      rw [Finset.disjoint_left]
      intro x hxD hxR
      have := hQQ.subset hR hxR
      rw [mem_sdiff] at this
      exact this.2 hxD
    rcases hP with rfl | hP <;> rcases hQ with rfl | hQ
    · exact absurd rfl hPQ
    · exact hdisj Q hQ
    · exact (hdisj P hP).symm
    · exact hQQ.2.1 P hP Q hQ hPQ
  · rw [biUnion_insert, hQQ.2.2, id]
    exact union_sdiff_of_subset hDI

lemma isPart_erase {I : Finset ι} {PP : Finset (Finset ι)} (h : IsPart I PP) {D : Finset ι} (hD : D ∈ PP) :
    IsPart (I \ D) (PP.erase D) := by
  refine ⟨fun P hP => h.1 P (mem_of_mem_erase hP),
    fun P hP Q hQ hPQ => h.2.1 P (mem_of_mem_erase hP) Q (mem_of_mem_erase hQ) hPQ, ?_⟩
  ext x
  simp only [mem_biUnion, mem_erase, id, mem_sdiff]
  constructor
  · rintro ⟨P, ⟨hPD, hP⟩, hx⟩
    refine ⟨h.subset hP hx, fun hxD => hPD (h.eq_of_mem hP hD hx hxD)⟩
  · rintro ⟨hxI, hxD⟩
    obtain ⟨P, hP, hxP⟩ := h.exists_mem hxI
    refine ⟨P, ⟨?_, hP⟩, hxP⟩
    rintro rfl
    exact hxD hxP

theorem sum_core {R : Type*} [AddCommMonoid R] (I : Finset ι) (f : Finset ι → Finset (Finset ι) → R) :
    ∑ D ∈ I.powerset.filter (fun D => D.Nonempty), ∑ QQ ∈ setParts (I \ D), f D QQ =
      ∑ PP ∈ setParts I, ∑ D ∈ PP, f D (PP.erase D) := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  apply Finset.sum_bij' (fun x _ => (⟨insert x.1 x.2, x.1⟩ : (_ : Finset (Finset ι)) × Finset ι))
    (fun y _ => (⟨y.2, y.1.erase y.2⟩ : (_ : Finset ι) × Finset (Finset ι)))
  · rintro ⟨D, QQ⟩ hx
    simp only [mem_sigma, mem_filter, mem_powerset, mem_setParts] at hx ⊢
    exact ⟨isPart_insert hx.1.2 hx.1.1 hx.2, mem_insert_self _ _⟩
  · rintro ⟨PP, D⟩ hy
    simp only [mem_sigma, mem_filter, mem_powerset, mem_setParts] at hy ⊢
    exact ⟨⟨hy.1.subset hy.2, hy.1.1 D hy.2⟩, isPart_erase hy.1 hy.2⟩
  · rintro ⟨D, QQ⟩ hx
    simp only [mem_sigma, mem_filter, mem_powerset, mem_setParts] at hx
    simp only [erase_insert (notMem_of_isPart_sdiff hx.1.2 hx.2)]
  · rintro ⟨PP, D⟩ hy
    simp only [mem_sigma, mem_setParts] at hy
    simp only [insert_erase hy.2]
  · rintro ⟨D, QQ⟩ hx
    simp only [mem_sigma, mem_filter, mem_powerset, mem_setParts] at hx
    simp only [erase_insert (notMem_of_isPart_sdiff hx.1.2 hx.2)]

end Parts

section Cum

variable {ι : Type*} {R : Type*} [CommRing R]

def cc (k : ℕ) : R := (-1) ^ (k - 1) * ((k - 1).factorial : R)

lemma cc_one : (cc 1 : R) = 1 := by simp [cc]

lemma cc_rec (k : ℕ) (hk : 2 ≤ k) : (cc k : R) + ((k - 1 : ℕ) : R) * cc (k - 1) = 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  simp only [cc, show j + 2 - 1 = j + 1 by omega, Nat.factorial_succ]
  push_cast
  ring

def cumOf (m : Finset ι → R) (I : Finset ι) : R :=
  ∑ PP ∈ setParts I, cc PP.card * ∏ P ∈ PP, m P

theorem cumOf_recursion (m : Finset ι → R) (hm : m ∅ = 1) (I : Finset ι) (i0 : ι) (hi0 : i0 ∈ I) :
    ∑ J ∈ I.powerset.filter (fun J => i0 ∈ J), cumOf m J * m (I \ J) = m I := by
  have hIn : I.Nonempty := ⟨i0, hi0⟩
  have hImem : I ∈ I.powerset.filter (fun J => i0 ∈ J) := by simp [hi0]
  rw [← Finset.add_sum_erase _ _ hImem]
  simp only [sdiff_self, bot_eq_empty, hm, mul_one]

  have h1 : ∑ J ∈ (I.powerset.filter (fun J => i0 ∈ J)).erase I, cumOf m J * m (I \ J) =
      ∑ D ∈ I.powerset.filter (fun D => D.Nonempty),
        (if i0 ∉ D then cumOf m (I \ D) * m D else 0) := by
    rw [← Finset.sum_filter]
    apply Finset.sum_nbij' (fun J => I \ J) (fun D => I \ D)
    · intro J hJ
      simp only [mem_erase, mem_filter, mem_powerset] at hJ ⊢
      obtain ⟨hJI, hJsub, hi0J⟩ := hJ
      refine ⟨⟨sdiff_subset, ?_⟩, fun h => (mem_sdiff.1 h).2 hi0J⟩
      obtain ⟨x, hxI, hxJ⟩ := not_subset.1 (fun h => hJI (Subset.antisymm hJsub h))
      exact ⟨x, mem_sdiff.2 ⟨hxI, hxJ⟩⟩
    · intro D hD
      simp only [mem_erase, mem_filter, mem_powerset] at hD ⊢
      obtain ⟨⟨hDI, hDne⟩, hi0D⟩ := hD
      refine ⟨?_, sdiff_subset, mem_sdiff.2 ⟨hi0, hi0D⟩⟩
      intro h
      obtain ⟨x, hx⟩ := hDne
      have hx' : x ∈ I \ D := by rw [h]; exact hDI hx
      exact (mem_sdiff.1 hx').2 hx
    · intro J hJ
      simp only [mem_erase, mem_filter, mem_powerset] at hJ
      exact Finset.sdiff_sdiff_eq_self hJ.2.1
    · intro D hD
      simp only [mem_filter, mem_powerset] at hD
      exact Finset.sdiff_sdiff_eq_self hD.1.1
    · intro J hJ
      simp only [mem_erase, mem_filter, mem_powerset] at hJ
      rw [Finset.sdiff_sdiff_eq_self hJ.2.1]
  rw [h1]
  have h2 : ∑ D ∈ I.powerset.filter (fun D => D.Nonempty),
      (if i0 ∉ D then cumOf m (I \ D) * m D else 0) =
      ∑ D ∈ I.powerset.filter (fun D => D.Nonempty), ∑ QQ ∈ setParts (I \ D),
        (if i0 ∉ D then cc QQ.card * (∏ P ∈ QQ, m P) * m D else 0) := by
    apply sum_congr rfl
    intro D _
    by_cases h : i0 ∉ D
    · simp only [h, if_true, not_false_eq_true]
      unfold cumOf
      rw [sum_mul]
    · simp only [h, if_false, sum_const_zero]
  rw [h2, sum_core]
  have h3 : ∀ PP ∈ setParts I, ∑ D ∈ PP,
      (if i0 ∉ D then cc (PP.erase D).card * (∏ P ∈ PP.erase D, m P) * m D else 0)
      = ((PP.card - 1 : ℕ) : R) * (cc (PP.card - 1) * ∏ P ∈ PP, m P) := by
    intro PP hPP
    rw [mem_setParts] at hPP
    have : ∀ D ∈ PP, (if i0 ∉ D then cc (PP.erase D).card * (∏ P ∈ PP.erase D, m P) * m D else 0) =
        (if i0 ∉ D then cc (PP.card - 1) * ∏ P ∈ PP, m P else 0) := by
      intro D hD
      by_cases h : i0 ∉ D
      · simp only [h, if_true, not_false_eq_true]
        rw [card_erase_of_mem hD, mul_assoc, prod_erase_mul _ _ hD]
      · simp only [h, if_false]
    rw [sum_congr rfl this, ← sum_filter, sum_const, nsmul_eq_mul]
    have hc := hPP.card_filter_mem hi0
    have hsum := Finset.card_filter_add_card_filter_not (s := PP) (fun D => i0 ∈ D)
    rw [show (PP.filter (fun D => i0 ∉ D)).card = PP.card - 1 by omega]
  rw [sum_congr rfl h3, cumOf, ← sum_add_distrib]
  rw [sum_eq_single {I}]
  · simp [cc_one]
  · intro PP hPP hne
    rw [mem_setParts] at hPP
    have hc0 : PP.card ≠ 0 := (card_pos.2 (hPP.nonempty_of_nonempty hIn)).ne'
    have hc1 : PP.card ≠ 1 := fun h => hne (hPP.eq_singleton_of_card h)
    rw [show cc PP.card * ∏ P ∈ PP, m P + ((PP.card - 1 : ℕ) : R) * (cc (PP.card - 1) * ∏ P ∈ PP, m P)
        = (cc PP.card + ((PP.card - 1 : ℕ) : R) * cc (PP.card - 1)) * ∏ P ∈ PP, m P by ring,
      cc_rec PP.card (by omega), zero_mul]
  · intro h
    exact absurd (mem_setParts.2 (isPart_singleton hIn)) h

theorem moment_cumulant (m : Finset ι → R) (hm : m ∅ = 1) (I : Finset ι) :
    m I = ∑ PP ∈ setParts I, ∏ P ∈ PP, cumOf m P := by
  refine Finset.strongInduction (p := fun I => m I = ∑ PP ∈ setParts I, ∏ P ∈ PP, cumOf m P)
    (fun I ih => ?_) I
  rcases I.eq_empty_or_nonempty with rfl | ⟨i0, hi0⟩
  · rw [setParts_empty, sum_singleton, prod_empty, hm]
  have hcore := sum_core I (fun D QQ => if i0 ∈ D then ∏ P ∈ insert D QQ, cumOf m P else 0)
  have hR : ∑ PP ∈ setParts I, ∑ D ∈ PP,
      (if i0 ∈ D then ∏ P ∈ insert D (PP.erase D), cumOf m P else 0) =
      ∑ PP ∈ setParts I, ∏ P ∈ PP, cumOf m P := by
    apply sum_congr rfl
    intro PP hPP
    rw [mem_setParts] at hPP
    have : ∀ D ∈ PP, (if i0 ∈ D then ∏ P ∈ insert D (PP.erase D), cumOf m P else 0) =
        (if i0 ∈ D then ∏ P ∈ PP, cumOf m P else 0) := by
      intro D hD
      rw [insert_erase hD]
    rw [sum_congr rfl this, ← sum_filter, sum_const, hPP.card_filter_mem hi0, one_smul]
  have hL : ∑ D ∈ I.powerset.filter (fun D => D.Nonempty), ∑ QQ ∈ setParts (I \ D),
      (if i0 ∈ D then ∏ P ∈ insert D QQ, cumOf m P else 0) =
      ∑ J ∈ I.powerset.filter (fun J => i0 ∈ J), cumOf m J * m (I \ J) := by
    have e1 : ∀ D ∈ I.powerset.filter (fun D => D.Nonempty), ∑ QQ ∈ setParts (I \ D),
        (if i0 ∈ D then ∏ P ∈ insert D QQ, cumOf m P else 0) =
        if i0 ∈ D then cumOf m D * m (I \ D) else 0 := by
      intro D hD
      simp only [mem_filter, mem_powerset] at hD
      split_ifs with h
      · rw [ih (I \ D) (sdiff_ssubset hD.1 hD.2), mul_sum]
        apply sum_congr rfl
        intro QQ hQQ
        rw [mem_setParts] at hQQ
        rw [prod_insert (notMem_of_isPart_sdiff hD.2 hQQ)]
      · simp
    rw [sum_congr rfl e1, ← sum_filter, filter_filter]
    apply sum_congr _ (fun _ _ => rfl)
    ext J
    simp only [mem_filter, mem_powerset]
    constructor
    · rintro ⟨hJ, -, h⟩
      exact ⟨hJ, h⟩
    · rintro ⟨hJ, h⟩
      exact ⟨hJ, ⟨i0, h⟩, h⟩
  rw [← hR, ← hcore, hL, cumOf_recursion m hm I i0 hi0]

theorem cumOf_map {κ : Type*} (e : κ ↪ ι) (m : Finset ι → R) (I : Finset κ) :
    cumOf (fun P => m (P.map e)) I = cumOf m (I.map e) := by
  unfold cumOf
  have hinj : Function.Injective (fun P : Finset κ => P.map e) := Finset.map_injective e
  apply Finset.sum_nbij' (fun PP => PP.image (fun P => P.map e))
    (fun PP => PP.image (fun P => I.filter (fun i => e i ∈ P)))
  · intro PP hPP
    rw [mem_setParts] at hPP ⊢
    refine ⟨?_, ?_, ?_⟩
    · intro P' hP'
      rw [mem_image] at hP'
      obtain ⟨P, hP, rfl⟩ := hP'
      exact (hPP.1 P hP).map
    · intro P' hP' Q' hQ' hne
      rw [mem_image] at hP' hQ'
      obtain ⟨P, hP, rfl⟩ := hP'
      obtain ⟨Q, hQ, rfl⟩ := hQ'
      have hPQ : P ≠ Q := fun h => hne (h ▸ rfl)
      exact (Finset.disjoint_map e).2 (hPP.2.1 P hP Q hQ hPQ)
    · ext x
      simp only [mem_biUnion, mem_image, id]
      constructor
      · rintro ⟨_, ⟨P, hP, rfl⟩, hx⟩
        rw [mem_map] at hx ⊢
        obtain ⟨a, ha, rfl⟩ := hx
        exact ⟨a, hPP.subset hP ha, rfl⟩
      · intro hx
        rw [mem_map] at hx
        obtain ⟨a, ha, rfl⟩ := hx
        obtain ⟨P, hP, haP⟩ := hPP.exists_mem ha
        exact ⟨_, ⟨P, hP, rfl⟩, mem_map_of_mem e haP⟩
  · intro PP hPP
    rw [mem_setParts] at hPP ⊢
    refine ⟨?_, ?_, ?_⟩
    · intro P hP
      rw [mem_image] at hP
      obtain ⟨P', hP', rfl⟩ := hP
      obtain ⟨x, hx⟩ := hPP.1 P' hP'
      have hxI := hPP.subset hP' hx
      rw [mem_map] at hxI
      obtain ⟨a, ha, rfl⟩ := hxI
      exact ⟨a, mem_filter.2 ⟨ha, hx⟩⟩
    · intro P hP Q hQ hne
      rw [mem_image] at hP hQ
      obtain ⟨P', hP', rfl⟩ := hP
      obtain ⟨Q', hQ', rfl⟩ := hQ
      have hPQ : P' ≠ Q' := fun h => hne (h ▸ rfl)
      have hd := hPP.2.1 P' hP' Q' hQ' hPQ
      rw [Finset.disjoint_left] at hd ⊢
      intro a ha hb
      exact hd (mem_filter.1 ha).2 (mem_filter.1 hb).2
    · ext a
      simp only [mem_biUnion, mem_image, id]
      constructor
      · rintro ⟨_, ⟨P', hP', rfl⟩, ha⟩
        exact (mem_filter.1 ha).1
      · intro ha
        obtain ⟨P', hP', hP'a⟩ := hPP.exists_mem (mem_map_of_mem e ha)
        exact ⟨_, ⟨P', hP', rfl⟩, mem_filter.2 ⟨ha, hP'a⟩⟩
  · intro PP hPP
    rw [mem_setParts] at hPP
    rw [image_image]
    have : ∀ P ∈ PP, ((fun P' => I.filter (fun i => e i ∈ P')) ∘ (fun P => P.map e)) P = P := by
      intro P hP
      simp only [Function.comp_apply]
      ext a
      simp only [mem_filter, Finset.mem_map' e]
      constructor
      · exact fun h => h.2
      · exact fun h => ⟨hPP.subset hP h, h⟩
    rw [image_congr this]
    exact image_id'
  · intro PP hPP
    rw [mem_setParts] at hPP
    rw [image_image]
    have : ∀ P' ∈ PP, ((fun P => P.map e) ∘ (fun P' => I.filter (fun i => e i ∈ P'))) P' = P' := by
      intro P' hP'
      simp only [Function.comp_apply]
      ext x
      simp only [mem_map, mem_filter]
      constructor
      · rintro ⟨a, ⟨-, ha⟩, rfl⟩
        exact ha
      · intro hx
        have := hPP.subset hP' hx
        rw [mem_map] at this
        obtain ⟨a, ha, rfl⟩ := this
        exact ⟨a, ⟨ha, hx⟩, rfl⟩
    rw [image_congr this]
    exact image_id'
  · intro PP _
    rw [card_image_of_injective _ hinj, prod_image (fun P _ Q _ h => hinj h)]

end Cum

end

end PolymerGas
