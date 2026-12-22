import ShipBase.B3
import NewLean.Lib.PolymerGas
import NewLean.Lib.PolymerGasTrees

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology

open scoped ENNReal

namespace RecB.GenP1663.BprimeT

open Classical

abbrev Cube (M : ℕ) := Fin 3 → ZMod M

section Geometry

variable {M : ℕ}

def cd (a b : ZMod M) : ℕ := min (a - b).val (b - a).val

def dT (z y : Cube M) : ℕ := Finset.univ.sup fun i => cd (z i) (y i)

variable [NeZero M]

end Geometry

section TorusGeomP2

variable {M : ℕ} [NeZero M]

lemma tg_cd_le_of_cast {a b : ZMod M} (k : ℤ) (hk : (k : ZMod M) = a - b) :
    cd a b ≤ k.natAbs := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · have : (a - b).val = n % M := by
      rw [← hk]; simp [ZMod.val_natCast]
    simp only [cd, Int.natAbs_natCast]
    exact (min_le_left _ _).trans (this ▸ Nat.mod_le n M)
  · have hk' : b - a = (n : ZMod M) := by
      rw [← neg_sub, ← hk]; simp
    have : (b - a).val = n % M := by rw [hk', ZMod.val_natCast]
    simp only [cd, Int.natAbs_neg, Int.natAbs_natCast]
    exact (min_le_right _ _).trans (this ▸ Nat.mod_le n M)

lemma tg_exists_cast_cd (a b : ZMod M) : ∃ k : ℤ, (k : ZMod M) = a - b ∧ k.natAbs = cd a b := by
  by_cases h : (a - b).val ≤ (b - a).val
  · refine ⟨((a - b).val : ℤ), ?_, ?_⟩
    · rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    · rw [Int.natAbs_natCast, cd, min_eq_left h]
  · refine ⟨-((b - a).val : ℤ), ?_, ?_⟩
    · rw [Int.cast_neg, Int.cast_natCast, ZMod.natCast_zmod_val, neg_sub]
    · rw [Int.natAbs_neg, Int.natAbs_natCast, cd, min_eq_right (not_le.1 h).le]

lemma tg_cd_self (a : ZMod M) : cd a a = 0 := by simp [cd]

lemma tg_cd_comm (a b : ZMod M) : cd a b = cd b a := by simp [cd, min_comm]

lemma tg_cd_triangle (a b c : ZMod M) : cd a c ≤ cd a b + cd b c := by
  obtain ⟨k₁, h₁, e₁⟩ := tg_exists_cast_cd a b
  obtain ⟨k₂, h₂, e₂⟩ := tg_exists_cast_cd b c
  have := tg_cd_le_of_cast (a := a) (b := c) (k₁ + k₂) (by push_cast; rw [h₁, h₂]; ring)
  rw [← e₁, ← e₂]
  exact this.trans (Int.natAbs_add_le _ _)

lemma tg_card_ball1_le (a : ZMod M) (r : ℕ) :
    (Finset.univ.filter fun b : ZMod M => cd a b ≤ r).card ≤ 2 * r + 1 := by
  have hsub : (Finset.univ.filter fun b : ZMod M => cd a b ≤ r) ⊆
      (Finset.Icc (-(r : ℤ)) r).image (fun k : ℤ => a - (k : ZMod M)) := by
    intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    obtain ⟨k, hk, e⟩ := tg_exists_cast_cd a b
    simp only [Finset.mem_image, Finset.mem_Icc]
    refine ⟨k, ⟨by omega, by omega⟩, by rw [hk]; ring⟩
  refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
  simp only [Int.card_Icc]
  omega

end TorusGeomP2

section Abstract

variable {M : ℕ} [NeZero M] {V : Type*} [Fintype V]

def treeSum {n : ℕ} (w : Fin n → Fin n → ℝ) : ℝ :=
  ∑ T ∈ (Finset.univ.filter fun T : SimpleGraph (Fin n) => T.IsTree),
    ∏ a, ∏ b, if a < b ∧ T.Adj a b then w a b else 1

end Abstract

section TreesP10

open Finset

theorem sum_setParts_map_P10 {ι κ R : Type*} [AddCommMonoid R] (e : κ ↪ ι) (I : Finset κ)
    (F : Finset (Finset ι) → R) :
    ∑ PP ∈ PolymerGas.setParts I, F (PP.image (fun P => P.map e)) =
      ∑ PP ∈ PolymerGas.setParts (I.map e), F PP := by
  apply Finset.sum_nbij' (fun PP => PP.image (fun P => P.map e))
    (fun PP => PP.image (fun P => I.filter (fun i => e i ∈ P)))
  · intro PP hPP
    rw [PolymerGas.mem_setParts] at hPP ⊢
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
        rw [Finset.mem_map] at hx ⊢
        obtain ⟨a, ha, rfl⟩ := hx
        exact ⟨a, hPP.subset hP ha, rfl⟩
      · intro hx
        rw [Finset.mem_map] at hx
        obtain ⟨a, ha, rfl⟩ := hx
        obtain ⟨P, hP, haP⟩ := hPP.exists_mem ha
        exact ⟨_, ⟨P, hP, rfl⟩, mem_map_of_mem e haP⟩
  · intro PP hPP
    rw [PolymerGas.mem_setParts] at hPP ⊢
    refine ⟨?_, ?_, ?_⟩
    · intro P hP
      rw [mem_image] at hP
      obtain ⟨P', hP', rfl⟩ := hP
      obtain ⟨x, hx⟩ := hPP.1 P' hP'
      have hxI := hPP.subset hP' hx
      rw [Finset.mem_map] at hxI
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
    rw [PolymerGas.mem_setParts] at hPP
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
    rw [PolymerGas.mem_setParts] at hPP
    rw [image_image]
    have : ∀ P' ∈ PP, ((fun P => P.map e) ∘ (fun P' => I.filter (fun i => e i ∈ P'))) P' = P' := by
      intro P' hP'
      simp only [Function.comp_apply]
      ext x
      simp only [Finset.mem_map, mem_filter]
      constructor
      · rintro ⟨a, ⟨-, ha⟩, rfl⟩
        exact ha
      · intro hx
        have := hPP.subset hP' hx
        rw [Finset.mem_map] at this
        obtain ⟨a, ha, rfl⟩ := this
        exact ⟨a, ⟨ha, hx⟩, rfl⟩
    rw [image_congr this]
    exact image_id'
  · intro PP _
    rfl

theorem rtp_map_P10 {T' T : Type*} [Fintype T'] [Fintype T] (e : T' ↪ T) (κ : T → T → ℝ) :
    ∀ (N : ℕ) (A : Finset T') (i : T'),
      PolymerGas.rtp (fun a b => κ (e a) (e b)) N A i = PolymerGas.rtp κ N (A.map e) (e i) := by
  intro N
  induction N with
  | zero =>
    intro A i
    simp only [PolymerGas.rtp]
    have h' : (A.map e = {e i}) ↔ A = {i} := by rw [← Finset.map_singleton e i, Finset.map_inj]
    by_cases h : A = {i}
    · rw [if_pos h, if_pos (h'.2 h)]
    · rw [if_neg h, if_neg (fun h2 => h (h'.1 h2))]
  | succ N ih =>
    intro A i
    simp only [PolymerGas.rtp]
    have hmem : (e i ∈ A.map e) ↔ i ∈ A := Finset.mem_map' e
    by_cases hi : i ∈ A
    · rw [if_pos hi, if_pos (hmem.2 hi), ← Finset.map_erase, ← sum_setParts_map_P10]
      apply Finset.sum_congr rfl
      intro PP _
      rw [Finset.prod_image (fun P _ Q _ h => Finset.map_injective e h)]
      apply Finset.prod_congr rfl
      intro B _
      rw [Finset.sum_map]
      apply Finset.sum_congr rfl
      intro c _
      rw [ih B c]
    · rw [if_neg hi, if_neg (fun h => hi (hmem.1 h))]

lemma prod_lt_adj_eq_P10 {n : ℕ} (T : SimpleGraph (Fin n)) (f : Fin n → Fin n → ℝ)
    (hf : ∀ a b, f a b = f b a) :
    ∏ a, ∏ b, (if a < b ∧ T.Adj a b then f a b else 1) = ∏ e ∈ T.edgeFinset, Sym2.lift ⟨f, hf⟩ e := by
  rw [← Finset.prod_product' (s := univ) (t := univ) (f := fun a b => if a < b ∧ T.Adj a b then f a b else 1)]
  rw [← Finset.prod_filter]
  apply Finset.prod_bij (fun p _ => s(p.1, p.2))
  · intro p hp
    simp only [mem_filter, mem_product, mem_univ, true_and] at hp
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    exact hp.2
  · intro p hp q hq hpq
    simp only [mem_filter, mem_product, mem_univ, true_and] at hp hq
    rw [Sym2.eq_iff] at hpq
    rcases hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exfalso
      have := hp.1
      rw [h1, h2] at this
      exact absurd (this.trans hq.1) (lt_irrefl _)
  · intro e he
    induction e using Sym2.ind with
    | _ x y =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
      rcases lt_or_gt_of_ne he.ne with h | h
      · exact ⟨(x, y), by simp [h, he], rfl⟩
      · exact ⟨(y, x), by simp [h, he.symm], Sym2.eq_swap⟩
  · intro p _
    rw [Sym2.lift_mk]

lemma isTree_iff_isTreeOn_univ_P10 {n : ℕ} (G : SimpleGraph (Fin (n + 1))) :
    G.IsTree ↔ PolymerGas.IsTreeOn (Finset.univ : Finset (Fin (n + 1))) G := by
  constructor
  · intro h
    exact ⟨fun u v _ => ⟨mem_univ _, mem_univ _⟩, fun u _ v _ => h.connected.preconnected u v, h.isAcyclic⟩
  · intro h
    exact ⟨(SimpleGraph.connected_iff G).2 ⟨fun u v => h.2.1 u (mem_univ _) v (mem_univ _), ⟨0⟩⟩, h.2.2⟩

lemma treeSum_eq_tps_P10 {n : ℕ} (f : Fin (n + 1) → Fin (n + 1) → ℝ) (hf : ∀ a b, f a b = f b a) :
    treeSum f = PolymerGas.tps (Sym2.lift ⟨f, hf⟩) (Finset.univ : Finset (Fin (n + 1))) := by
  unfold treeSum PolymerGas.tps
  apply Finset.sum_congr
  · ext G
    simp only [mem_filter, mem_univ, true_and]
    exact isTree_iff_isTreeOn_univ_P10 G
  · intro G _
    rw [prod_lt_adj_eq_P10 G f hf]

end TreesP10

section ConcreteP10

open Finset

variable {M : ℕ} [NeZero M]

def AtomP10 (M : ℕ) : Type := {X : Finset (Cube M) // X.Nonempty} ⊕ Bool

structure BPGeo (M : ℕ) where
  R : ℕ
  s : ℕ
  ρ : ℕ
  SA : Finset (Cube M)
  SB : Finset (Cube M)

end ConcreteP10

section ActP10

open Finset

theorem sum_finpartition_P10 {ι R : Type*} [DecidableEq ι] [AddCommMonoid R] (I : Finset ι)
    (g : Finset (Finset ι) → R) :
    ∑ π : Finpartition I, g π.parts = ∑ PP ∈ PolymerGas.setParts I, g PP := by
  apply Finset.sum_bij (fun π _ => π.parts)
  · intro π _
    rw [PolymerGas.mem_setParts]
    refine ⟨fun P hP => π.nonempty_of_mem_parts hP, fun P hP Q hQ hPQ => π.disjoint hP hQ hPQ, ?_⟩
    convert π.biUnion_parts
  · intro π₁ _ π₂ _ h
    exact Finpartition.ext h
  · intro PP hPP
    rw [PolymerGas.mem_setParts] at hPP
    refine ⟨⟨PP, Finset.supIndep_iff_pairwiseDisjoint.2 (fun P hP Q hQ hPQ => hPP.2.1 P hP Q hQ hPQ),
      by rw [Finset.sup_eq_biUnion]; convert hPP.2.2,
      fun hbot => by simpa using hPP.1 _ hbot⟩, mem_univ _, rfl⟩
  · intro _ _
    rfl

variable {M : ℕ} [NeZero M] {V : Type*} [Fintype V]

end ActP10

end RecB.GenP1663.BprimeT

end
