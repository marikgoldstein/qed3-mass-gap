import PaperS5

/-!
# Theorem B of the paper (Section 7.3): the sum over the structures is the partition function of the gas

`theorem theoremB : TheoremB`, the statement of the module `PaperS5`.
Step 1 `legal_iff` : a set of pieces is legal iff each of its clusters is.
Step 2 `phi_prod`  : the function (7.2) of a set of pieces is the product of the functions of its clusters.
Step 3 `cweight_eq`: the weight of a set of pieces is the Gaussian moment of its function, also for the empty set.
Step 4 `sum_pieces`, `legal_mk` : the sets of pieces with marks `B` are the quadruples (components, residues, ties, defects).
Step 5 `sum_defects`, `sum_core`, `dens_eq` : the sums over defects, residues and ties give the density (7.1).
Step 6 `core_bound`, `phi_bdd`, `sum_phi`, `gmom_sum`, `intStr_eq` : the bounds, and the exchange of the finite sums with the integrals.
-/

set_option autoImplicit false

open Finset MeasureTheory Matrix
open scoped BigOperators Classical
open NewLeanP5 ShipGas

namespace PaperLean

noncomputable section

variable {R : ℕ} [NeZero R] {K : Comps R}

/-! ## Step 1: a set of pieces is legal iff each of its clusters is -/

theorem mem_cps (b : Finset (Fin 2 ⊕ Piece K)) (c : K.C) : c ∈ cps b ↔ Sum.inr (Sum.inl c) ∈ b := by
  simp [cps]

theorem mem_rss (b : Finset (Fin 2 ⊕ Piece K)) (A : {A : Finset (Cube R) // A.Nonempty}) :
    A ∈ rss b ↔ Sum.inr (Sum.inr (Sum.inl A)) ∈ b := by
  simp [rss]

theorem mem_tis (b : Finset (Fin 2 ⊕ Piece K))
    (p : {p : Finset (Cube R) × Finset (Cube R) // p.1.Nonempty ∧ 2 ≤ p.1.card + p.2.card}) :
    p ∈ tis b ↔ Sum.inr (Sum.inr (Sum.inr (Sum.inl p))) ∈ b := by
  simp [tis]

theorem mem_dfs (b : Finset (Fin 2 ⊕ Piece K)) (u : A0Var R) : u ∈ dfs b ↔ Sum.inr (Sum.inr (Sum.inr (Sum.inr u))) ∈ b := by
  simp [dfs]

theorem mem_mks (b : Finset (Fin 2 ⊕ Piece K)) (i : Fin 2) : i ∈ mks b ↔ Sum.inl i ∈ b := by
  simp [mks]

theorem mem_WW (σ : Finset K.C) (z : Cube R) : z ∈ K.WW σ ↔ ∃ c ∈ σ, z ∈ K.W c := by
  simp [Comps.WW]

theorem mem_body (b : Finset (Fin 2 ⊕ Piece K)) (z : Cube R) :
    z ∈ body b ↔ (∃ c ∈ cps b, z ∈ K.S c) ∨ (∃ A ∈ rss b, z ∈ A.1) ∨ ∃ p ∈ tis b, z ∈ p.1.1 ∪ p.1.2 := by
  unfold body
  rw [Finset.mem_union, Finset.mem_union, Finset.mem_biUnion, Finset.mem_biUnion, Finset.mem_biUnion, or_assoc]

variable {D : ℕ} {X b : Finset (Fin 2 ⊕ Piece K)}

theorem cluster_subset (hb : b ∈ clusters D (psupp K) X) : b ⊆ X := by
  obtain ⟨p, _, rfl⟩ := (mem_clusters D _ X _).mp hb
  exact Finset.filter_subset _ _

theorem exists_cluster {p : Fin 2 ⊕ Piece K} (hp : p ∈ X) : ∃ b ∈ clusters D (psupp K) X, p ∈ b :=
  ⟨cluster D (psupp K) X p, (mem_clusters D _ X _).mpr ⟨p, hp, rfl⟩, Finset.mem_filter.mpr ⟨hp, Relation.ReflTransGen.refl⟩⟩

/-- a piece of `X` that shares a cube with a piece of the cluster `b` lies in `b`. -/
theorem mem_of_share (hb : b ∈ clusters D (psupp K) X) {p q : Fin 2 ⊕ Piece K} (hp : p ∈ b) (hq : q ∈ X) {z : Cube R}
    (hz : z ∈ psupp K p) (hz' : z ∈ psupp K q) : q ∈ b := by
  obtain ⟨b', hb', hq'⟩ := exists_cluster (D := D) hq
  rw [clusters_eq (psupp K) D hb hb' hp hq' (near_of_common D hz hz')]
  exact hq'

theorem cps_sub (hb : b ∈ clusters D (psupp K) X) : cps b ⊆ cps X := fun c hc =>
  (mem_cps X c).mpr (cluster_subset hb ((mem_cps b c).mp hc))
theorem rss_sub (hb : b ∈ clusters D (psupp K) X) : rss b ⊆ rss X := fun c hc =>
  (mem_rss X c).mpr (cluster_subset hb ((mem_rss b c).mp hc))
theorem tis_sub (hb : b ∈ clusters D (psupp K) X) : tis b ⊆ tis X := fun c hc =>
  (mem_tis X c).mpr (cluster_subset hb ((mem_tis b c).mp hc))
theorem dfs_sub (hb : b ∈ clusters D (psupp K) X) : dfs b ⊆ dfs X := fun c hc =>
  (mem_dfs X c).mpr (cluster_subset hb ((mem_dfs b c).mp hc))

/-- a component of `X` whose `S` contains a cube of a piece of `b` is a component of `b`. -/
theorem cps_of_share (hb : b ∈ clusters D (psupp K) X) {p : Fin 2 ⊕ Piece K} (hp : p ∈ b) {c : K.C} (hc : c ∈ cps X) {z : Cube R}
    (hz : z ∈ psupp K p) (hz' : z ∈ K.S c) : c ∈ cps b :=
  (mem_cps b c).mpr (mem_of_share hb hp ((mem_cps X c).mp hc) hz hz')

/-- a cube of a piece of `b` that lies in `𝒲(σ)` lies in the sets `𝒲` of the components of `b`. -/
theorem WW_of_share (hb : b ∈ clusters D (psupp K) X) {p : Fin 2 ⊕ Piece K} (hp : p ∈ b) {z : Cube R}
    (hz : z ∈ psupp K p) (hz' : z ∈ K.WW (cps X)) : z ∈ K.WW (cps b) := by
  obtain ⟨c, hc, hzc⟩ := (mem_WW _ _).mp hz'
  exact (mem_WW _ _).mpr ⟨c, cps_of_share hb hp hc hz (K.W_sub c hzc), hzc⟩

theorem WW_mono {σ τ : Finset K.C} (h : σ ⊆ τ) : K.WW σ ⊆ K.WW τ := Finset.biUnion_subset_biUnion_of_subset_left _ h

theorem body_mono (hb : b ∈ clusters D (psupp K) X) : body b ⊆ body X := by
  intro z hz
  rw [mem_body] at hz ⊢
  rcases hz with ⟨c, hc, h⟩ | ⟨c, hc, h⟩ | ⟨c, hc, h⟩
  · exact Or.inl ⟨c, cps_sub hb hc, h⟩
  · exact Or.inr (Or.inl ⟨c, rss_sub hb hc, h⟩)
  · exact Or.inr (Or.inr ⟨c, tis_sub hb hc, h⟩)

theorem body_of_share (hb : b ∈ clusters D (psupp K) X) {p : Fin 2 ⊕ Piece K} (hp : p ∈ b) {z : Cube R}
    (hz : z ∈ psupp K p) (hz' : z ∈ body X) : z ∈ body b := by
  rw [mem_body] at hz' ⊢
  rcases hz' with ⟨c, hc, h⟩ | ⟨c, hc, h⟩ | ⟨c, hc, h⟩
  · exact Or.inl ⟨c, cps_of_share hb hp hc hz h, h⟩
  · exact Or.inr (Or.inl ⟨c, (mem_rss b c).mpr (mem_of_share hb hp ((mem_rss X c).mp hc) hz h), h⟩)
  · exact Or.inr (Or.inr ⟨c, (mem_tis b c).mpr (mem_of_share hb hp ((mem_tis X c).mp hc) hz h), h⟩)

/-- a cube of the body of `b` belongs to a piece of `b`. -/
theorem body_piece {z : Cube R} (hz : z ∈ body b) : ∃ p ∈ b, z ∈ psupp K p := by
  rcases (mem_body b z).mp hz with ⟨c, hc, h⟩ | ⟨c, hc, h⟩ | ⟨c, hc, h⟩
  · exact ⟨_, (mem_cps b c).mp hc, h⟩
  · exact ⟨_, (mem_rss b c).mp hc, h⟩
  · exact ⟨_, (mem_tis b c).mp hc, h⟩

theorem hit_eq (hb : b ∈ clusters D (psupp K) X)
    {p : {p : Finset (Cube R) × Finset (Cube R) // p.1.Nonempty ∧ 2 ≤ p.1.card + p.2.card}} (hp : p ∈ tis b) :
    K.hit (cps X) p.1.1 = K.hit (cps b) p.1.1 := by
  ext c
  unfold Comps.hit
  rw [Finset.mem_filter, Finset.mem_filter]
  refine ⟨fun h => ⟨?_, h.2⟩, fun h => ⟨cps_sub hb h.1, h.2⟩⟩
  obtain ⟨z, hz, hz'⟩ := Finset.not_disjoint_iff.mp h.2
  exact cps_of_share hb ((mem_tis b p).mp hp) h.1 (Finset.mem_union_left _ hz') (K.W_sub c hz)

theorem legal_of_legal (hb : b ∈ clusters D (psupp K) X) (hX : Legal X) : Legal b := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hX
  refine ⟨fun c hc c' hc' => h1 c (cps_sub hb hc) c' (cps_sub hb hc'), ?_, ?_, ?_, ?_⟩
  · ext i
    rw [mem_mks, Finset.mem_biUnion]
    obtain ⟨z, hz⟩ := K.box_ne i
    constructor
    · intro hi
      have h : i ∈ mks X := (mem_mks X i).mpr (cluster_subset hb hi)
      rw [h2, Finset.mem_biUnion] at h
      obtain ⟨c, hc, hic⟩ := h
      exact ⟨c, cps_of_share hb hi hc hz (K.W_sub c (K.box_sub c i hic hz)), hic⟩
    · rintro ⟨c, hc, hic⟩
      have h : i ∈ mks X := by
        rw [h2, Finset.mem_biUnion]
        exact ⟨c, cps_sub hb hc, hic⟩
      exact mem_of_share (q := Sum.inl i) hb ((mem_cps b c).mp hc) ((mem_mks X i).mp h) (K.W_sub c (K.box_sub c i hic hz)) hz
  · exact fun A hA => Finset.disjoint_of_subset_right (WW_mono (cps_sub hb)) (h3 A (rss_sub hb hA))
  · intro p hp
    obtain ⟨g1, g2, g3, g4, g5⟩ := h4 p (tis_sub hb hp)
    refine ⟨g1, g2, ?_, ?_, Finset.disjoint_of_subset_right (WW_mono (cps_sub hb)) g5⟩
    · exact fun z hz => WW_of_share hb ((mem_tis b p).mp hp) (Finset.mem_union_left _ hz) (g3 hz)
    · rw [← hit_eq hb hp]
      exact g4
  · exact fun u hu h => h5 u (dfs_sub hb hu) (body_mono hb h)

theorem legal_of_clusters (h : ∀ b ∈ clusters D (psupp K) X, Legal b) : Legal X := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro c hc c' hc' hne
    by_contra hs
    obtain ⟨z, hz, hz'⟩ := Finset.not_disjoint_iff.mp (K.share c c' hne hs)
    obtain ⟨b, hb, hcb⟩ := exists_cluster (D := D) ((mem_cps X c).mp hc)
    exact hs ((h b hb).1 c ((mem_cps b c).mpr hcb) c' (cps_of_share hb hcb hc' hz hz') hne)
  · ext i
    rw [mem_mks, Finset.mem_biUnion]
    constructor
    · intro hi
      obtain ⟨b, hb, hib⟩ := exists_cluster (D := D) hi
      have := (mem_mks b i).mpr hib
      rw [(h b hb).2.1, Finset.mem_biUnion] at this
      obtain ⟨c, hc, hic⟩ := this
      exact ⟨c, cps_sub hb hc, hic⟩
    · rintro ⟨c, hc, hic⟩
      obtain ⟨b, hb, hcb⟩ := exists_cluster (D := D) ((mem_cps X c).mp hc)
      have : i ∈ mks b := by
        rw [(h b hb).2.1, Finset.mem_biUnion]
        exact ⟨c, (mem_cps b c).mpr hcb, hic⟩
      exact cluster_subset hb ((mem_mks b i).mp this)
  · intro A hA
    obtain ⟨b, hb, hAb⟩ := exists_cluster (D := D) ((mem_rss X A).mp hA)
    rw [Finset.disjoint_left]
    exact fun z hz hz' => Finset.disjoint_left.mp ((h b hb).2.2.1 A ((mem_rss b A).mpr hAb)) hz (WW_of_share hb hAb hz hz')
  · intro p hp
    obtain ⟨b, hb, hpb⟩ := exists_cluster (D := D) ((mem_tis X p).mp hp)
    obtain ⟨g1, g2, g3, g4, g5⟩ := (h b hb).2.2.2.1 p ((mem_tis b p).mpr hpb)
    refine ⟨g1, g2, g3.trans (WW_mono (cps_sub hb)), ?_, ?_⟩
    · rw [hit_eq hb ((mem_tis b p).mpr hpb)]
      exact g4
    · rw [Finset.disjoint_left]
      exact fun z hz hz' => Finset.disjoint_left.mp g5 hz (WW_of_share hb hpb (Finset.mem_union_right _ hz) hz')
  · intro u hu hub
    obtain ⟨b, hb, hub'⟩ := exists_cluster (D := D) ((mem_dfs X u).mp hu)
    exact (h b hb).2.2.2.2 u ((mem_dfs b u).mpr hub') (body_of_share hb hub' (Finset.mem_singleton_self _) hub)

theorem legal_iff (D : ℕ) (X : Finset (Fin 2 ⊕ Piece K)) : Legal X ↔ ∀ b ∈ clusters D (psupp K) X, Legal b :=
  ⟨fun h _ hb => legal_of_legal hb h, legal_of_clusters⟩

/-- different clusters are disjoint, and so are their sets of components, residues, ties, defects and their bodies. -/
theorem psupp_ne (p : Fin 2 ⊕ Piece K) : (psupp K p).Nonempty := by
  match p with
  | Sum.inl i => exact K.box_ne i
  | Sum.inr (Sum.inl c) => exact (K.W_ne c).mono (K.W_sub c)
  | Sum.inr (Sum.inr (Sum.inl A)) => exact A.2
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl p))) => exact p.2.1.mono Finset.subset_union_left
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr u))) => exact Finset.singleton_nonempty _

theorem clusters_disj (D : ℕ) (X : Finset (Fin 2 ⊕ Piece K)) : ∀ b ∈ clusters D (psupp K) X, ∀ b' ∈ clusters D (psupp K) X, b ≠ b' → Disjoint b b' :=
  clusters_pairwise (psupp K) D psupp_ne X

theorem cps_eq (D : ℕ) (X : Finset (Fin 2 ⊕ Piece K)) : cps X = (clusters D (psupp K) X).biUnion cps := by
  ext c
  rw [Finset.mem_biUnion]
  constructor
  · intro h
    obtain ⟨b, hb, h'⟩ := exists_cluster (D := D) ((mem_cps X c).mp h)
    exact ⟨b, hb, (mem_cps b c).mpr h'⟩
  · rintro ⟨b, hb, h⟩
    exact cps_sub hb h

theorem rss_eq (D : ℕ) (X : Finset (Fin 2 ⊕ Piece K)) : rss X = (clusters D (psupp K) X).biUnion rss := by
  ext c
  rw [Finset.mem_biUnion]
  constructor
  · intro h
    obtain ⟨b, hb, h'⟩ := exists_cluster (D := D) ((mem_rss X c).mp h)
    exact ⟨b, hb, (mem_rss b c).mpr h'⟩
  · rintro ⟨b, hb, h⟩
    exact rss_sub hb h

theorem tis_eq (D : ℕ) (X : Finset (Fin 2 ⊕ Piece K)) : tis X = (clusters D (psupp K) X).biUnion tis := by
  ext c
  rw [Finset.mem_biUnion]
  constructor
  · intro h
    obtain ⟨b, hb, h'⟩ := exists_cluster (D := D) ((mem_tis X c).mp h)
    exact ⟨b, hb, (mem_tis b c).mpr h'⟩
  · rintro ⟨b, hb, h⟩
    exact tis_sub hb h

theorem dfs_eq (D : ℕ) (X : Finset (Fin 2 ⊕ Piece K)) : dfs X = (clusters D (psupp K) X).biUnion dfs := by
  ext c
  rw [Finset.mem_biUnion]
  constructor
  · intro h
    obtain ⟨b, hb, h'⟩ := exists_cluster (D := D) ((mem_dfs X c).mp h)
    exact ⟨b, hb, (mem_dfs b c).mpr h'⟩
  · rintro ⟨b, hb, h⟩
    exact dfs_sub hb h

theorem cps_disj (D : ℕ) (X : Finset (Fin 2 ⊕ Piece K)) :
    ∀ b ∈ clusters D (psupp K) X, ∀ b' ∈ clusters D (psupp K) X, b ≠ b' → Disjoint (cps b) (cps b') := fun b hb b' hb' hne =>
  Finset.disjoint_left.mpr fun c hc hc' => Finset.disjoint_left.mp (clusters_disj D X b hb b' hb' hne) ((mem_cps b c).mp hc) ((mem_cps b' c).mp hc')

theorem rss_disj (D : ℕ) (X : Finset (Fin 2 ⊕ Piece K)) :
    ∀ b ∈ clusters D (psupp K) X, ∀ b' ∈ clusters D (psupp K) X, b ≠ b' → Disjoint (rss b) (rss b') := fun b hb b' hb' hne =>
  Finset.disjoint_left.mpr fun c hc hc' => Finset.disjoint_left.mp (clusters_disj D X b hb b' hb' hne) ((mem_rss b c).mp hc) ((mem_rss b' c).mp hc')

theorem tis_disj (D : ℕ) (X : Finset (Fin 2 ⊕ Piece K)) :
    ∀ b ∈ clusters D (psupp K) X, ∀ b' ∈ clusters D (psupp K) X, b ≠ b' → Disjoint (tis b) (tis b') := fun b hb b' hb' hne =>
  Finset.disjoint_left.mpr fun c hc hc' => Finset.disjoint_left.mp (clusters_disj D X b hb b' hb' hne) ((mem_tis b c).mp hc) ((mem_tis b' c).mp hc')

theorem dfs_disj (D : ℕ) (X : Finset (Fin 2 ⊕ Piece K)) :
    ∀ b ∈ clusters D (psupp K) X, ∀ b' ∈ clusters D (psupp K) X, b ≠ b' → Disjoint (dfs b) (dfs b') := fun b hb b' hb' hne =>
  Finset.disjoint_left.mpr fun c hc hc' => Finset.disjoint_left.mp (clusters_disj D X b hb b' hb' hne) ((mem_dfs b c).mp hc) ((mem_dfs b' c).mp hc')

/-- the labels over the body outside the sets `𝒲`. -/
def wins (b : Finset (Fin 2 ⊕ Piece K)) : Finset (A0Var R) := lab (body b) \ lab (K.WW (cps b))

theorem mem_wins (b : Finset (Fin 2 ⊕ Piece K)) (u : A0Var R) : u ∈ wins b ↔ own u ∈ body b ∧ own u ∉ K.WW (cps b) := by
  unfold wins
  rw [Finset.mem_sdiff, mem_lab, mem_lab]

theorem wins_eq (D : ℕ) (X : Finset (Fin 2 ⊕ Piece K)) : wins X = (clusters D (psupp K) X).biUnion wins := by
  ext u
  rw [Finset.mem_biUnion, mem_wins]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨p, hp, hz⟩ := body_piece h1
    obtain ⟨b, hb, h'⟩ := exists_cluster (D := D) hp
    exact ⟨b, hb, (mem_wins b u).mpr ⟨body_of_share hb h' hz h1, fun h => h2 (WW_mono (cps_sub hb) h)⟩⟩
  · rintro ⟨b, hb, h⟩
    obtain ⟨h1, h2⟩ := (mem_wins b u).mp h
    obtain ⟨p, hp, hz⟩ := body_piece h1
    exact ⟨body_mono hb h1, fun h => h2 (WW_of_share hb hp hz h)⟩

theorem wins_disj (D : ℕ) (X : Finset (Fin 2 ⊕ Piece K)) :
    ∀ b ∈ clusters D (psupp K) X, ∀ b' ∈ clusters D (psupp K) X, b ≠ b' → Disjoint (wins b) (wins b') := by
  intro b hb b' hb' hne
  rw [Finset.disjoint_left]
  intro u hu hu'
  obtain ⟨p, hp, hz⟩ := body_piece ((mem_wins b u).mp hu).1
  obtain ⟨q, hq, hz'⟩ := body_piece ((mem_wins b' u).mp hu').1
  exact hne (clusters_eq (psupp K) D hb hb' hp hq (near_of_common D hz hz'))

/-! ## Step 2: the function of a set of pieces is the product of the functions of its clusters -/

theorem extw_mem {s : Finset K.C} (w : ∀ c : s, K.Om c) {c : K.C} (h : c ∈ s) : K.extw s w c = w ⟨c, h⟩ := by
  unfold Comps.extw
  rw [dite_eq_left h]

/-- the integral of a function of the removed variables over those of the family `s`. -/
def IW (K : Comps R) (s : Finset K.C) (F : (∀ c, K.Om c) → ℂ) : ℂ := ∫ w : (∀ c : s, K.Om c), F (K.extw s w)

theorem IW_union {s t : Finset K.C} (h : Disjoint s t) {F G : (∀ c, K.Om c) → ℂ}
    (hF : ∀ w w', (∀ c ∈ s, w c = w' c) → F w = F w') (hG : ∀ w w', (∀ c ∈ t, w c = w' c) → G w = G w') :
    IW K (s ∪ t) (fun w => F w * G w) = IW K s F * IW K t G := by
  unfold IW
  rw [← integral_prod_mul, ← (volume_preserving_piFinsetUnion K.Om h).integral_comp']
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  obtain ⟨p1, p2⟩ := p
  show F _ * G _ = F _ * G _
  congr 1
  · refine hF _ _ fun c hc => ?_
    rw [extw_mem _ hc, extw_mem _ (Finset.mem_union_left _ hc)]
    exact Equiv.piFinsetUnion_left K.Om h hc _
  · refine hG _ _ fun c hc => ?_
    rw [extw_mem _ hc, extw_mem _ (Finset.mem_union_right _ hc)]
    exact Equiv.piFinsetUnion_right K.Om h hc _

theorem IW_empty (F : (∀ c, K.Om c) → ℂ) (hF : ∀ w, F w = 1) : IW K ∅ F = 1 := by
  unfold IW
  simp only [hF]
  rw [integral_const, Measure.real, volume_pi, Measure.pi_univ]
  simp

theorem IW_biUnion {ι : Type} (J : Finset ι) (s : ι → Finset K.C) (F : ι → (∀ c, K.Om c) → ℂ)
    (hs : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (s i) (s j))
    (hF : ∀ i ∈ J, ∀ w w', (∀ c ∈ s i, w c = w' c) → F i w = F i w') :
    IW K (J.biUnion s) (fun w => ∏ i ∈ J, F i w) = ∏ i ∈ J, IW K (s i) (F i) := by
  induction J using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.biUnion_empty]
    exact IW_empty _ fun w => Finset.prod_empty
  | insert a J ha ih =>
    rw [Finset.prod_insert ha, Finset.biUnion_insert,
      ← ih (fun i hi j hj => hs i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj))
        (fun i hi => hF i (Finset.mem_insert_of_mem hi))]
    rw [← IW_union]
    · congr 1
      funext w
      exact Finset.prod_insert ha
    · rw [Finset.disjoint_biUnion_right]
      intro i hi
      exact hs a (Finset.mem_insert_self _ _) i (Finset.mem_insert_of_mem hi) (fun h => ha (h ▸ hi))
    · exact hF a (Finset.mem_insert_self _ _)
    · intro w w' h
      refine Finset.prod_congr rfl fun i hi => hF i (Finset.mem_insert_of_mem hi) w w' fun c hc => h c ?_
      exact Finset.mem_biUnion.mpr ⟨i, hi, hc⟩

/-- the integrand of (7.2), as a function of the removed variables of all components. -/
def Expo.core (E : Expo K) (b : Finset (Fin 2 ⊕ Piece K)) (x : A0Var R → ℝ) (w : ∀ c, K.Om c) : ℂ :=
  (∏ c ∈ cps b, E.Phi c x (w c) * (Real.exp (-E.gS c x (w c)) : ℂ)) *
    ((∏ A ∈ rss b, (Real.exp (-E.gR A.1 x) - 1) : ℝ) : ℂ) *
    ((∏ p ∈ tis b, (Real.exp (-E.gT p.1.1 p.1.2 (K.hit (cps b) p.1.1) x w) - 1) : ℝ) : ℂ)

theorem core_reads (E : Expo K) (b : Finset (Fin 2 ⊕ Piece K)) (x : A0Var R → ℝ) (w w' : ∀ c, K.Om c)
    (h : ∀ c ∈ cps b, w c = w' c) : E.core b x w = E.core b x w' := by
  unfold Expo.core
  have h1 : ∏ c ∈ cps b, E.Phi c x (w c) * (Real.exp (-E.gS c x (w c)) : ℂ) =
      ∏ c ∈ cps b, E.Phi c x (w' c) * (Real.exp (-E.gS c x (w' c)) : ℂ) :=
    Finset.prod_congr rfl fun c hc => by rw [h c hc]
  have h2 : ∏ p ∈ tis b, (Real.exp (-E.gT p.1.1 p.1.2 (K.hit (cps b) p.1.1) x w) - 1) =
      ∏ p ∈ tis b, (Real.exp (-E.gT p.1.1 p.1.2 (K.hit (cps b) p.1.1) x w') - 1) :=
    Finset.prod_congr rfl fun p _ => by
      rw [E.gT_reads p.1.1 p.1.2 (K.hit (cps b) p.1.1) x x w w' (fun _ _ => rfl) fun c hc => h c (Finset.mem_filter.mp hc).1]
  rw [h1, h2]

theorem phi_eq (E : Expo K) (b : Finset (Fin 2 ⊕ Piece K)) (x : A0Var R → ℝ) :
    E.phi b x = if Legal b then ((∏ u ∈ dfs b, (E.chi x u - 1) : ℝ) : ℂ) * ((∏ u ∈ wins b, E.chi x u : ℝ) : ℂ) *
      IW K (cps b) (E.core b x) else 0 := by
  unfold Expo.phi
  split_ifs with h
  · unfold wins
    refine congrArg _ ?_
    unfold IW
    refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    have h1 : ∏ c : cps b, E.Phi c x (w c) * (Real.exp (-E.gS c x (w c)) : ℂ) =
        ∏ c ∈ cps b, E.Phi c x (K.extw (cps b) w c) * (Real.exp (-E.gS c x (K.extw (cps b) w c)) : ℂ) := by
      rw [← Finset.prod_coe_sort (cps b)]
      exact Finset.prod_congr rfl fun c _ => by rw [extw_mem w c.2]
    unfold Expo.core
    beta_reduce
    rw [h1]
  · rfl

/-- **Step 2.** -/
theorem phi_prod (E : Expo K) (D : ℕ) (X : Finset (Fin 2 ⊕ Piece K)) (x : A0Var R → ℝ) :
    ∏ b ∈ clusters D (psupp K) X, E.phi b x = E.phi X x := by
  by_cases hX : Legal X
  · have hL := (legal_iff D X).mp hX
    rw [phi_eq, ite_eq_left hX]
    have h0 : ∀ b ∈ clusters D (psupp K) X, E.phi b x = ((∏ u ∈ dfs b, (E.chi x u - 1) : ℝ) : ℂ) *
        ((∏ u ∈ wins b, E.chi x u : ℝ) : ℂ) * IW K (cps b) (E.core b x) := fun b hb => by
      rw [phi_eq, ite_eq_left (hL b hb)]
    rw [Finset.prod_congr rfl h0, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    congr 1
    · congr 1
      · rw [dfs_eq D X, Finset.prod_biUnion (dfs_disj D X), Complex.ofReal_prod]
      · rw [wins_eq D X, Finset.prod_biUnion (wins_disj D X), Complex.ofReal_prod]
    · rw [← IW_biUnion _ cps (fun b => E.core b x) (cps_disj D X) fun b _ => core_reads E b x, ← cps_eq D X]
      congr 1
      funext w
      unfold Expo.core
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      congr 1
      · congr 1
        · exact (Finset.prod_biUnion (cps_disj D X)).symm.trans (by rw [← cps_eq D X])
        · rw [rss_eq D X, Finset.prod_biUnion (rss_disj D X), Complex.ofReal_prod]
      · rw [← Complex.ofReal_prod]
        congr 1
        conv_rhs => rw [tis_eq D X, Finset.prod_biUnion (tis_disj D X)]
        refine Finset.prod_congr rfl fun b hb => Finset.prod_congr rfl fun p hp => ?_
        rw [hit_eq hb hp]
  · rw [phi_eq, ite_eq_right hX]
    have : ∃ b ∈ clusters D (psupp K) X, ¬ Legal b := by
      by_contra h
      push Not at h
      exact hX (legal_of_clusters h)
    obtain ⟨b, hb, hbL⟩ := this
    exact Finset.prod_eq_zero hb (by rw [phi_eq, ite_eq_right hbL])

/-! ## Step 3: the weight of a set of pieces -/

theorem pins_eq (X : Finset (Fin 2 ⊕ Piece K)) : pins (prem K) X = K.HH (cps X) := by
  ext u
  unfold pins Comps.HH
  rw [Finset.mem_biUnion, Finset.mem_biUnion]
  constructor
  · rintro ⟨p, hp, hu⟩
    match p, hp, hu with
    | Sum.inr (Sum.inl c), hp, hu => exact ⟨c, (mem_cps X c).mpr hp, hu⟩
    | Sum.inl i, _, hu => exact absurd hu (Finset.notMem_empty u)
    | Sum.inr (Sum.inr (Sum.inl A)), _, hu => exact absurd hu (Finset.notMem_empty u)
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl p))), _, hu => exact absurd hu (Finset.notMem_empty u)
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr v))), _, hu => exact absurd hu (Finset.notMem_empty u)
  · rintro ⟨c, hc, hu⟩
    exact ⟨Sum.inr (Sum.inl c), (mem_cps X c).mp hc, hu⟩

/-- integration over the labels of the full set is integration over all labels. -/
theorem integral_ext_full (O : Finset (A0Var R)) (hO : ∀ u, u ∈ O) (g : (A0Var R → ℝ) → ℂ) :
    ∫ x : (↥O → ℝ), g (PRF1P.ext O x) = ∫ y, g y := by
  let e : ↥O ≃ A0Var R := ⟨Subtype.val, fun u => ⟨u, hO u⟩, fun _ => rfl, fun _ => rfl⟩
  rw [← (volume_measurePreserving_piCongrLeft (fun _ : A0Var R => ℝ) e).integral_comp']
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  show g _ = g _
  congr 1
  funext u
  unfold PRF1P.ext
  rw [dite_eq_left (hO u)]
  exact (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : A0Var R => ℝ) e x ⟨u, hO u⟩).symm

theorem quad_ext (Q : Matrix (A0Var R) (A0Var R) ℝ) (O : Finset (A0Var R)) (x : ↥O → ℝ) :
    x ⬝ᵥ (Q.submatrix Subtype.val Subtype.val *ᵥ x) = PRF1P.ext O x ⬝ᵥ (Q *ᵥ PRF1P.ext O x) := by
  rw [← PRF1P.DataA.ext_quad_P1AS6]

theorem phi_empty (E : Expo K) (x : A0Var R → ℝ) : E.phi ∅ x = 1 := by
  have h1 : cps (∅ : Finset (Fin 2 ⊕ Piece K)) = ∅ := by simp [cps]
  have h2 : rss (∅ : Finset (Fin 2 ⊕ Piece K)) = ∅ := by simp [rss]
  have h3 : tis (∅ : Finset (Fin 2 ⊕ Piece K)) = ∅ := by simp [tis]
  have h4 : dfs (∅ : Finset (Fin 2 ⊕ Piece K)) = ∅ := by simp [dfs]
  have h5 : mks (∅ : Finset (Fin 2 ⊕ Piece K)) = ∅ := by simp [mks]
  have h6 : wins (∅ : Finset (Fin 2 ⊕ Piece K)) = ∅ := by
    ext u
    simp [mem_wins, mem_body, h1, h2, h3]
  have hL : Legal (∅ : Finset (Fin 2 ⊕ Piece K)) := by
    unfold Legal Comps.Sep
    rw [h1, h2, h3, h4, h5]
    refine ⟨fun c hc => absurd hc (Finset.notMem_empty c), Finset.biUnion_empty.symm, fun c hc => absurd hc (Finset.notMem_empty c),
      fun c hc => absurd hc (Finset.notMem_empty c), fun c hc => absurd hc (Finset.notMem_empty c)⟩
  rw [phi_eq, ite_eq_left hL, h4, h6, h1, IW_empty]
  · simp
  · intro w
    unfold Expo.core
    rw [h1, h2, h3]
    simp

/-- **Step 3.** -/
theorem cweight_eq (E : Expo K) (hs : E.Hs.PosDef) (D : ℕ) (X : Finset (Fin 2 ⊕ Piece K)) :
    cweight D E.Hs (psupp K) (prem K) E.phi X = gmom E.Hs (K.HH (cps X)) (E.phi X) := by
  unfold cweight
  split_ifs with hX
  · subst hX
    have h1 : K.HH (cps (∅ : Finset (Fin 2 ⊕ Piece K))) = ∅ := by
      have : cps (∅ : Finset (Fin 2 ⊕ Piece K)) = ∅ := by simp [cps]
      rw [this]
      exact Finset.biUnion_empty
    rw [h1]
    unfold gmom
    simp only [phi_empty, mul_one, quad_ext]
    rw [integral_ext_full (univ \ ∅) (by simp) fun y => (Real.exp (-(1 / 2) * (y ⬝ᵥ (E.Hs *ᵥ y))) : ℂ), integral_complex_ofReal]
    exact (inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (gauss_pos hs).ne')).symm
  · rw [pins_eq]
    congr 1
    funext x
    exact phi_prod E D X x

/-! ## Step 4: the sets of pieces with marks `B` are the quadruples (components, residues, ties, defects) -/

/-- residues and ties, as types. -/
abbrev ResP (R : ℕ) [NeZero R] : Type := {A : Finset (Cube R) // A.Nonempty}
abbrev TieP (R : ℕ) [NeZero R] : Type := {p : Finset (Cube R) × Finset (Cube R) // p.1.Nonempty ∧ 2 ≤ p.1.card + p.2.card}

theorem sum_finset_sum {α β : Type} [Fintype α] [Fintype β] (f : Finset (α ⊕ β) → ℂ) :
    ∑ Γ, f Γ = ∑ s : Finset α, ∑ t : Finset β, f (s.disjSum t) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Finset.sumEquiv (α := α) (β := β)).symm.toEquiv _ _ fun _ => rfl).symm

/-- the set of pieces with given marks, components, residues, ties and defects. -/
def mkX (B : Finset (Fin 2)) (σ : Finset K.C) (ρ : Finset (ResP R)) (τ : Finset (TieP R)) (δ : Finset (A0Var R)) :
    Finset (Fin 2 ⊕ Piece K) := B.disjSum (σ.disjSum (ρ.disjSum (τ.disjSum δ)))

theorem sum_pieces (B : Finset (Fin 2)) (f : Finset (Fin 2 ⊕ Piece K) → ℂ) :
    ∑ Γ : Finset (Piece K), f (B.disjSum Γ) = ∑ σ, ∑ ρ, ∑ τ, ∑ δ, f (mkX B σ ρ τ δ) := by
  rw [sum_finset_sum fun Γ => f (B.disjSum Γ)]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [sum_finset_sum fun Γ => f (B.disjSum (σ.disjSum Γ))]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [sum_finset_sum fun Γ => f (B.disjSum (σ.disjSum (ρ.disjSum Γ)))]
  rfl

section mk
variable (B : Finset (Fin 2)) (σ : Finset K.C) (ρ : Finset (ResP R)) (τ : Finset (TieP R)) (δ : Finset (A0Var R))

theorem mks_mk : mks (mkX B σ ρ τ δ) = B := by ext; simp [mem_mks, mkX]
theorem cps_mk : cps (mkX B σ ρ τ δ) = σ := by ext; simp [mem_cps, mkX]
theorem rss_mk : rss (mkX B σ ρ τ δ) = ρ := by ext; simp [mem_rss, mkX]
theorem tis_mk : tis (mkX B σ ρ τ δ) = τ := by ext; simp [mem_tis, mkX]
theorem dfs_mk : dfs (mkX B σ ρ τ δ) = δ := by ext; simp [mem_dfs, mkX]

/-- the body of the quadruple; it does not depend on marks and defects. -/
def bdy : Finset (Cube R) := σ.biUnion K.S ∪ ρ.biUnion (fun A => A.1) ∪ τ.biUnion (fun p => p.1.1 ∪ p.1.2)

theorem body_mk : body (mkX B σ ρ τ δ) = bdy σ ρ τ := by
  unfold body bdy
  rw [cps_mk, rss_mk, tis_mk]

end mk

/-- the residues and the ties that the structure `σ` allows. -/
def RA (σ : Finset K.C) : Finset (ResP R) := univ.filter fun A => Disjoint A.1 (K.WW σ)
def TA (σ : Finset K.C) : Finset (TieP R) := univ.filter fun p => K.IsTie σ p.1.1 p.1.2

theorem legal_mk (B : Finset (Fin 2)) (σ : Finset K.C) (ρ : Finset (ResP R)) (τ : Finset (TieP R)) (δ : Finset (A0Var R)) :
    Legal (mkX B σ ρ τ δ) ↔ σ ∈ K.fam B ∧ ρ ∈ (RA σ).powerset ∧ τ ∈ (TA σ).powerset ∧ δ ∈ (univ \ lab (bdy σ ρ τ)).powerset := by
  unfold Legal
  rw [body_mk, cps_mk, rss_mk, tis_mk, mks_mk, dfs_mk]
  simp only [Comps.fam, RA, TA, Finset.mem_powerset, Finset.subset_iff, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
    mem_lab, and_assoc]
  exact and_congr_right fun _ => and_congr_left fun _ => eq_comm

/-- the integrand of (7.2) for given components, residues and ties. -/
def Expo.coreS (E : Expo K) (σ : Finset K.C) (ρ : Finset (ResP R)) (τ : Finset (TieP R)) (x : A0Var R → ℝ) (w : ∀ c, K.Om c) : ℂ :=
  (∏ c ∈ σ, E.Phi c x (w c) * (Real.exp (-E.gS c x (w c)) : ℂ)) *
    ((∏ A ∈ ρ, (Real.exp (-E.gR A.1 x) - 1) : ℝ) : ℂ) *
    ((∏ p ∈ τ, (Real.exp (-E.gT p.1.1 p.1.2 (K.hit σ p.1.1) x w) - 1) : ℝ) : ℂ)

/-- the windows over the body outside `𝒲(σ)`. -/
def winS (σ : Finset K.C) (ρ : Finset (ResP R)) (τ : Finset (TieP R)) : Finset (A0Var R) := lab (bdy σ ρ τ) \ lab (K.WW σ)

theorem phi_mk (E : Expo K) (B : Finset (Fin 2)) (σ : Finset K.C) (ρ : Finset (ResP R)) (τ : Finset (TieP R)) (δ : Finset (A0Var R))
    (x : A0Var R → ℝ) :
    E.phi (mkX B σ ρ τ δ) x =
      if σ ∈ K.fam B ∧ ρ ∈ (RA σ).powerset ∧ τ ∈ (TA σ).powerset ∧ δ ∈ (univ \ lab (bdy σ ρ τ)).powerset then
        ((∏ u ∈ δ, (E.chi x u - 1) : ℝ) : ℂ) * ((∏ u ∈ winS σ ρ τ, E.chi x u : ℝ) : ℂ) * IW K σ (E.coreS σ ρ τ x)
      else 0 := by
  have h : E.core (mkX B σ ρ τ δ) x = E.coreS σ ρ τ x := by
    funext w
    unfold Expo.core Expo.coreS
    rw [cps_mk, rss_mk, tis_mk]
  rw [phi_eq, h]
  unfold wins winS
  rw [body_mk, cps_mk, dfs_mk]
  exact if_congr (legal_mk B σ ρ τ δ) rfl rfl

/-! ## Step 5: the sums over the defects, the residues and the ties -/

theorem WW_sub_bdy (σ : Finset K.C) (ρ : Finset (ResP R)) (τ : Finset (TieP R)) : lab (K.WW σ) ⊆ lab (bdy σ ρ τ) := by
  intro u hu
  rw [mem_lab] at hu ⊢
  obtain ⟨c, hc, h⟩ := (mem_WW _ _).mp hu
  exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨c, hc, K.W_sub c h⟩))

/-- the sum over the defects gives the windows of all labels outside `𝒲(σ)`. -/
theorem sum_defects (E : Expo K) (σ : Finset K.C) (ρ : Finset (ResP R)) (τ : Finset (TieP R)) (x : A0Var R → ℝ) :
    ∑ δ ∈ (univ \ lab (bdy σ ρ τ)).powerset, ((∏ u ∈ δ, (E.chi x u - 1) : ℝ) : ℂ) * ((∏ u ∈ winS σ ρ τ, E.chi x u : ℝ) : ℂ) =
      ((∏ u ∈ univ \ lab (K.WW σ), E.chi x u : ℝ) : ℂ) := by
  rw [← Finset.sum_mul, ← Complex.ofReal_sum, ← Finset.prod_one_add, ← Complex.ofReal_mul]
  congr 1
  have h1 : ∀ u ∈ univ \ lab (bdy σ ρ τ), 1 + (E.chi x u - 1) = E.chi x u := fun u _ => by ring
  rw [Finset.prod_congr rfl h1]
  unfold winS
  have hd : Disjoint (univ \ lab (bdy σ ρ τ)) (lab (bdy σ ρ τ) \ lab (K.WW σ)) :=
    Finset.disjoint_of_subset_right Finset.sdiff_subset Finset.sdiff_disjoint
  rw [← Finset.prod_union hd]
  congr 1
  ext u
  have := @WW_sub_bdy R _ K σ ρ τ u
  simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]
  tauto

/-- the product over all allowed residues and ties. -/
def Expo.coreAll (E : Expo K) (σ : Finset K.C) (x : A0Var R → ℝ) (w : ∀ c, K.Om c) : ℂ :=
  (∏ c ∈ σ, E.Phi c x (w c) * (Real.exp (-E.gS c x (w c)) : ℂ)) *
    ((∏ A ∈ RA σ, Real.exp (-E.gR A.1 x) : ℝ) : ℂ) *
    ((∏ p ∈ TA σ, Real.exp (-E.gT p.1.1 p.1.2 (K.hit σ p.1.1) x w) : ℝ) : ℂ)

theorem sum_core (E : Expo K) (σ : Finset K.C) (x : A0Var R → ℝ) (w : ∀ c, K.Om c) :
    ∑ ρ ∈ (RA σ).powerset, ∑ τ ∈ (TA σ).powerset, E.coreS σ ρ τ x w = E.coreAll σ x w := by
  unfold Expo.coreS Expo.coreAll
  simp only [← Finset.mul_sum, ← Finset.sum_mul, ← Complex.ofReal_sum, ← Finset.prod_one_add]
  have h : ∀ t : ℝ, 1 + (Real.exp t - 1) = Real.exp t := fun t => by ring
  simp only [h]

theorem prod_RA (σ : Finset K.C) (f : Finset (Cube R) → ℝ) :
    ∏ A ∈ RA σ, Real.exp (-f A.1) = Real.exp (-∑ A : Finset (Cube R) with A.Nonempty ∧ Disjoint A (K.WW σ), f A) := by
  rw [← Real.exp_sum, Finset.sum_neg_distrib]
  congr 2
  have h : (univ.filter fun A : Finset (Cube R) => A.Nonempty ∧ Disjoint A (K.WW σ)) = (RA σ).map (Function.Embedding.subtype _) := by
    ext A
    simp [RA, and_comm]
  rw [h, Finset.sum_map]
  rfl

theorem prod_TA (σ : Finset K.C) (f : Finset (Cube R) × Finset (Cube R) → ℝ) :
    ∏ p ∈ TA σ, Real.exp (-f p.1) = Real.exp (-∑ p : Finset (Cube R) × Finset (Cube R) with K.IsTie σ p.1 p.2, f p) := by
  rw [← Real.exp_sum, Finset.sum_neg_distrib]
  congr 2
  have h : (univ.filter fun p : Finset (Cube R) × Finset (Cube R) => K.IsTie σ p.1 p.2) = (TA σ).map (Function.Embedding.subtype _) := by
    ext p
    simp only [TA, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Function.Embedding.subtype_apply, Subtype.exists]
    exact ⟨fun h => ⟨p, ⟨h.1, h.2.1⟩, h, rfl⟩, fun ⟨a, _, h, e⟩ => e ▸ h⟩
  rw [h, Finset.sum_map]
  rfl

/-- the density of the structure is the constant `exp(-q₀)` times the Gaussian times all windows, factors, residues and ties. -/
theorem dens_eq (E : Expo K) (σ : Finset K.C) (x : A0Var R → ℝ) (w : ∀ c, K.Om c) :
    E.dens σ x w = (Real.exp (-E.q0) : ℂ) * ((Real.exp (-(1 / 2) * (x ⬝ᵥ (E.Hs *ᵥ x))) : ℂ) *
      (((∏ u ∈ univ \ lab (K.WW σ), E.chi x u : ℝ) : ℂ) * E.coreAll σ x w)) := by
  unfold Expo.dens Expo.coreAll
  rw [prod_RA σ fun A => E.gR A x, prod_TA σ fun p => E.gT p.1 p.2 (K.hit σ p.1) x w, Finset.prod_mul_distrib,
    ← Complex.ofReal_prod (s := σ) (f := fun c => Real.exp (-E.gS c x (w c))), ← Real.exp_sum, Finset.sum_neg_distrib]
  have h : Real.exp (-E.act σ x w) = Real.exp (-E.q0) * Real.exp (-(1 / 2) * (x ⬝ᵥ (E.Hs *ᵥ x))) *
      Real.exp (-∑ c ∈ σ, E.gS c x (w c)) *
      Real.exp (-∑ A : Finset (Cube R) with A.Nonempty ∧ Disjoint A (K.WW σ), E.gR A x) *
      Real.exp (-∑ p : Finset (Cube R) × Finset (Cube R) with K.IsTie σ p.1 p.2, E.gT p.1 p.2 (K.hit σ p.1) x w) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    unfold Expo.act
    ring
  rw [h]
  push_cast
  ring

/-! ## Step 6: bounds and measurability -/

theorem extw_meas (σ : Finset K.C) : Measurable (K.extw σ) := by
  refine measurable_pi_iff.mpr fun c => ?_
  by_cases h : c ∈ σ
  · have : (fun w : (∀ c : σ, K.Om c) => K.extw σ w c) = fun w => w ⟨c, h⟩ := by
      funext w
      exact extw_mem w h
    rw [this]
    exact measurable_pi_apply _
  · have : (fun w : (∀ c : σ, K.Om c) => K.extw σ w c) = fun _ => Classical.arbitrary _ := by
      funext w
      unfold Comps.extw
      rw [dite_eq_right h]
    rw [this]
    exact measurable_const

theorem core_meas (E : Expo K) (σ : Finset K.C) (ρ : Finset (ResP R)) (τ : Finset (TieP R)) :
    Measurable fun p : (A0Var R → ℝ) × (∀ c : σ, K.Om c) => E.coreS σ ρ τ p.1 (K.extw σ p.2) := by
  have hw : ∀ c, Measurable fun p : (A0Var R → ℝ) × (∀ c : σ, K.Om c) => (p.1, K.extw σ p.2 c) := fun c =>
    measurable_fst.prodMk ((measurable_pi_iff.mp (extw_meas σ) c).comp measurable_snd)
  have hW : Measurable fun p : (A0Var R → ℝ) × (∀ c : σ, K.Om c) => (p.1, K.extw σ p.2) :=
    measurable_fst.prodMk ((extw_meas σ).comp measurable_snd)
  unfold Expo.coreS
  refine Measurable.mul (Measurable.mul ?_ ?_) ?_
  · refine Finset.measurable_fun_prod _ fun c _ => ?_
    exact ((E.Phi_meas c).comp (hw c)).mul (Complex.measurable_ofReal.comp (Real.measurable_exp.comp ((E.gS_meas c).comp (hw c)).neg))
  · refine Complex.measurable_ofReal.comp (Finset.measurable_fun_prod _ fun A _ => ?_)
    exact (Real.measurable_exp.comp ((E.gR_meas A.1).comp measurable_fst).neg).sub_const 1
  · refine Complex.measurable_ofReal.comp (Finset.measurable_fun_prod _ fun p _ => ?_)
    exact (Real.measurable_exp.comp ((E.gT_meas p.1.1 p.1.2 (K.hit σ p.1.1)).comp hW).neg).sub_const 1

theorem abs_exp_sub_one_le' {g B : ℝ} (h : |g| ≤ B) : |Real.exp (-g) - 1| ≤ Real.exp B + 1 := by
  have h1 : Real.exp (-g) ≤ Real.exp B := Real.exp_le_exp.mpr ((neg_le_abs g).trans h)
  have h2 := Real.exp_pos (-g)
  rw [abs_le]
  constructor <;> linarith

/-- the integrand has an integrable bound that does not depend on the labels, as long as the labels of its residues and ties are in
    their windows. -/
theorem core_bound (E : Expo K) (hE : E.Conv) (σ : Finset K.C) (ρ : Finset (ResP R)) (τ : Finset (TieP R)) (hσ : K.Sep σ)
    (hτ : ∀ p ∈ τ, K.IsTie σ p.1.1 p.1.2) :
    ∃ M : (∀ c : σ, K.Om c) → ℝ, Integrable M ∧ (∀ w, 0 ≤ M w) ∧
      ∀ x, (∀ A ∈ ρ, ∀ u ∈ lab A.1, |x u| ≤ E.P) → (∀ p ∈ τ, ∀ u ∈ lab p.1.2, |x u| ≤ E.P) →
        ∀ w, ‖E.coreS σ ρ τ x (K.extw σ w)‖ ≤ M w := by
  choose m hm hm' using hE.comp
  choose BR hBR using fun A : ResP R => hE.res A.1 A.2
  have ht : ∀ p : TieP R, ∃ B : ℝ, K.IsTie σ p.1.1 p.1.2 → ∀ x w, (∀ c ∈ σ, E.Phi c x (w c) ≠ 0) → (∀ u ∈ lab p.1.2, |x u| ≤ E.P) →
      |E.gT p.1.1 p.1.2 (K.hit σ p.1.1) x w| ≤ B := by
    intro p
    by_cases h : K.IsTie σ p.1.1 p.1.2
    · obtain ⟨B, hB⟩ := hE.tie σ p.1.1 p.1.2 hσ h
      exact ⟨B, fun _ => hB⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose BT hBT using ht
  have hm0 : ∀ c w, 0 ≤ m c w := fun c w =>
    (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le).trans (hm' c (fun _ => 0) w)
  have hR0 : 0 ≤ ∏ A ∈ ρ, (Real.exp (BR A) + 1) := Finset.prod_nonneg fun _ _ => by positivity
  have hT0 : 0 ≤ ∏ p ∈ τ, (Real.exp (BT p) + 1) := Finset.prod_nonneg fun _ _ => by positivity
  have hP0 : ∀ w : (∀ c : σ, K.Om c), 0 ≤ ∏ c : σ, m c (w c) := fun w => Finset.prod_nonneg fun c _ => hm0 c (w c)
  refine ⟨fun w => (∏ c : σ, m c (w c)) * (∏ A ∈ ρ, (Real.exp (BR A) + 1)) * ∏ p ∈ τ, (Real.exp (BT p) + 1), ?_, ?_, ?_⟩
  · exact ((Integrable.fintype_prod_dep (μ := fun c : σ => (volume : Measure (K.Om c))) (f := fun c : σ => m c)
      fun c => hm c).mul_const _).mul_const _
  · exact fun w => mul_nonneg (mul_nonneg (hP0 w) hR0) hT0
  · intro x hx hx' w
    by_cases h0 : ∀ c ∈ σ, E.Phi c x (K.extw σ w c) ≠ 0
    · unfold Expo.coreS
      rw [norm_mul, norm_mul, norm_prod, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Finset.abs_prod,
        Finset.abs_prod]
      refine mul_le_mul (mul_le_mul ?_ ?_ (Finset.prod_nonneg fun _ _ => abs_nonneg _) (hP0 w)) ?_
        (Finset.prod_nonneg fun _ _ => abs_nonneg _) (mul_nonneg (hP0 w) hR0)
      · rw [← Finset.prod_coe_sort σ]
        refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun c _ => ?_
        rw [extw_mem w c.2, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact hm' c x (w c)
      · exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun A hA => abs_exp_sub_one_le' (hBR A x (hx A hA))
      · exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun p hp => abs_exp_sub_one_le' (hBT p (hτ p hp) x _ h0 (hx' p hp))
    · push Not at h0
      obtain ⟨c, hc, h⟩ := h0
      have : E.coreS σ ρ τ x (K.extw σ w) = 0 := by
        unfold Expo.coreS
        rw [Finset.prod_eq_zero hc (by rw [h, zero_mul]), zero_mul, zero_mul]
      rw [this, norm_zero]
      exact mul_nonneg (mul_nonneg (hP0 w) hR0) hT0

theorem core_integrable (E : Expo K) (hE : E.Conv) (σ : Finset K.C) (ρ : Finset (ResP R)) (τ : Finset (TieP R)) (hσ : K.Sep σ)
    (hτ : ∀ p ∈ τ, K.IsTie σ p.1.1 p.1.2) (x : A0Var R → ℝ) (hx : ∀ A ∈ ρ, ∀ u ∈ lab A.1, |x u| ≤ E.P)
    (hx' : ∀ p ∈ τ, ∀ u ∈ lab p.1.2, |x u| ≤ E.P) : Integrable fun w : (∀ c : σ, K.Om c) => E.coreS σ ρ τ x (K.extw σ w) := by
  obtain ⟨M, hM, _, hb⟩ := core_bound E hE σ ρ τ hσ hτ
  exact hM.mono' ((core_meas E σ ρ τ).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun w => hb x hx hx' w)

theorem chi_meas (E : Expo K) (u : A0Var R) : Measurable fun x : A0Var R → ℝ => E.chi x u := by
  unfold Expo.chi
  exact Measurable.ite (measurableSet_le (continuous_abs.measurable.comp (measurable_pi_apply u)) measurable_const) measurable_const
    measurable_const

theorem chi_abs (E : Expo K) (x : A0Var R → ℝ) (u : A0Var R) : |E.chi x u| ≤ 1 := by
  unfold Expo.chi
  split_ifs <;> simp

theorem chi_sub_abs (E : Expo K) (x : A0Var R → ℝ) (u : A0Var R) : |E.chi x u - 1| ≤ 1 := by
  unfold Expo.chi
  split_ifs <;> simp

theorem chi_win (E : Expo K) (x : A0Var R → ℝ) {s : Finset (A0Var R)} (h : ∏ u ∈ s, E.chi x u ≠ 0) : ∀ u ∈ s, |x u| ≤ E.P := by
  intro u hu
  have := Finset.prod_ne_zero_iff.mp h u hu
  unfold Expo.chi at this
  by_contra h'
  exact this (ite_eq_right h')

/-- the labels of a residue and of the free part of a tie are among the windows over the body. -/
theorem winS_res {σ : Finset K.C} {ρ : Finset (ResP R)} {τ : Finset (TieP R)} (hρ : ρ ⊆ RA σ) : ∀ A ∈ ρ, lab A.1 ⊆ winS σ ρ τ := by
  intro A hA u hu
  unfold winS
  rw [Finset.mem_sdiff, mem_lab, mem_lab]
  have h1 := (mem_lab _ _).mp hu
  exact ⟨Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨A, hA, h1⟩)),
    Finset.disjoint_left.mp (Finset.mem_filter.mp (hρ hA)).2 h1⟩

theorem winS_tie {σ : Finset K.C} {ρ : Finset (ResP R)} {τ : Finset (TieP R)} (hτ : τ ⊆ TA σ) : ∀ p ∈ τ, lab p.1.2 ⊆ winS σ ρ τ := by
  intro A hA u hu
  unfold winS
  rw [Finset.mem_sdiff, mem_lab, mem_lab]
  have h1 := (mem_lab _ _).mp hu
  exact ⟨Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨A, hA, Finset.mem_union_right _ h1⟩),
    Finset.disjoint_left.mp (Finset.mem_filter.mp (hτ hA)).2.2.2.2.2 h1⟩

/-- the function of a set of pieces is measurable and bounded. -/
theorem phi_meas (E : Expo K) (B : Finset (Fin 2)) (σ : Finset K.C) (ρ : Finset (ResP R)) (τ : Finset (TieP R)) (δ : Finset (A0Var R)) :
    Measurable (E.phi (mkX B σ ρ τ δ)) := by
  have h : E.phi (mkX B σ ρ τ δ) = fun x => E.phi (mkX B σ ρ τ δ) x := rfl
  rw [h]
  simp only [phi_mk]
  split_ifs with hL
  · refine Measurable.mul (Measurable.mul ?_ ?_) ?_
    · exact Complex.measurable_ofReal.comp (Finset.measurable_fun_prod _ fun u _ => (chi_meas E u).sub_const 1)
    · exact Complex.measurable_ofReal.comp (Finset.measurable_fun_prod _ fun u _ => chi_meas E u)
    · exact (core_meas E σ ρ τ).stronglyMeasurable.integral_prod_right'.measurable
  · exact measurable_const

theorem phi_bdd (E : Expo K) (hE : E.Conv) (B : Finset (Fin 2)) (σ : Finset K.C) (ρ : Finset (ResP R)) (τ : Finset (TieP R))
    (δ : Finset (A0Var R)) : ∃ C : ℝ, ∀ x, ‖E.phi (mkX B σ ρ τ δ) x‖ ≤ C := by
  by_cases hL : σ ∈ K.fam B ∧ ρ ∈ (RA σ).powerset ∧ τ ∈ (TA σ).powerset ∧ δ ∈ (univ \ lab (bdy σ ρ τ)).powerset
  · obtain ⟨h1, h2, h3, _⟩ := id hL
    obtain ⟨M, hM, hM0, hb⟩ := core_bound E hE σ ρ τ (Finset.mem_filter.mp h1).2.1
      fun p hp => (Finset.mem_filter.mp (Finset.mem_powerset.mp h3 hp)).2
    refine ⟨∫ w, M w, fun x => ?_⟩
    rw [phi_mk, ite_eq_left hL, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    have hI : 0 ≤ ∫ w, M w := integral_nonneg hM0
    by_cases hw : ∏ u ∈ winS σ ρ τ, E.chi x u = 0
    · rw [hw, abs_zero, mul_zero, zero_mul]
      exact hI
    · have hw' := chi_win E x hw
      have a1 : |∏ u ∈ δ, (E.chi x u - 1)| ≤ 1 := by
        rw [Finset.abs_prod]
        exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun u _ => chi_sub_abs E x u
      have a2 : |∏ u ∈ winS σ ρ τ, E.chi x u| ≤ 1 := by
        rw [Finset.abs_prod]
        exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun u _ => chi_abs E x u
      have a3 : ‖IW K σ (E.coreS σ ρ τ x)‖ ≤ ∫ w, M w :=
        norm_integral_le_of_norm_le hM (Filter.Eventually.of_forall fun w =>
          hb x (fun A hA u hu => hw' u (winS_res (Finset.mem_powerset.mp h2) A hA hu))
            (fun p hp u hu => hw' u (winS_tie (Finset.mem_powerset.mp h3) p hp hu)) w)
      calc _ ≤ 1 * 1 * ∫ w, M w := mul_le_mul (mul_le_mul a1 a2 (abs_nonneg _) zero_le_one) a3 (norm_nonneg _) (by norm_num)
        _ = _ := by ring
  · refine ⟨0, fun x => ?_⟩
    rw [phi_mk, ite_eq_right hL, norm_zero]

/-! ## The end: exchange of the finite sums with the integrals -/

theorem sum_phi_defects (E : Expo K) {B : Finset (Fin 2)} {σ : Finset K.C} (hσ : σ ∈ K.fam B) (ρ : Finset (ResP R)) (τ : Finset (TieP R))
    (x : A0Var R → ℝ) :
    ∑ δ, E.phi (mkX B σ ρ τ δ) x = if ρ ∈ (RA σ).powerset then (if τ ∈ (TA σ).powerset then
      ((∏ u ∈ univ \ lab (K.WW σ), E.chi x u : ℝ) : ℂ) * IW K σ (E.coreS σ ρ τ x) else 0) else 0 := by
  by_cases h1 : ρ ∈ (RA σ).powerset
  · by_cases h2 : τ ∈ (TA σ).powerset
    · rw [ite_eq_left h1, ite_eq_left h2, ← sum_defects E σ ρ τ x, Finset.sum_mul]
      refine (Finset.sum_subset (Finset.subset_univ _) fun δ _ hδ => ?_).symm.trans (Finset.sum_congr rfl fun δ hδ => ?_)
      · rw [phi_mk, ite_eq_right fun h => hδ h.2.2.2]
      · rw [phi_mk, ite_eq_left ⟨hσ, h1, h2, hδ⟩]
    · rw [ite_eq_left h1, ite_eq_right h2]
      exact Finset.sum_eq_zero fun δ _ => by rw [phi_mk, ite_eq_right fun h => h2 h.2.2.1]
  · rw [ite_eq_right h1]
    exact Finset.sum_eq_zero fun δ _ => by rw [phi_mk, ite_eq_right fun h => h1 h.2.1]

/-- the sum over all residues, ties and defects of a structure, at fixed labels. -/
theorem sum_phi (E : Expo K) (hE : E.Conv) {B : Finset (Fin 2)} {σ : Finset K.C} (hσ : σ ∈ K.fam B) (x : A0Var R → ℝ) :
    ∑ ρ, ∑ τ, ∑ δ, E.phi (mkX B σ ρ τ δ) x =
      ((∏ u ∈ univ \ lab (K.WW σ), E.chi x u : ℝ) : ℂ) * IW K σ (E.coreAll σ x) := by
  simp only [sum_phi_defects E hσ]
  have h1 : ∀ ρ : Finset (ResP R), (∑ τ, if ρ ∈ (RA σ).powerset then (if τ ∈ (TA σ).powerset then
      ((∏ u ∈ univ \ lab (K.WW σ), E.chi x u : ℝ) : ℂ) * IW K σ (E.coreS σ ρ τ x) else 0) else 0) =
      if ρ ∈ (RA σ).powerset then (∑ τ ∈ (TA σ).powerset,
        ((∏ u ∈ univ \ lab (K.WW σ), E.chi x u : ℝ) : ℂ) * IW K σ (E.coreS σ ρ τ x)) else 0 := by
    intro ρ
    split_ifs with h
    · rw [Finset.sum_ite_mem, Finset.univ_inter]
    · exact Finset.sum_const_zero
  simp only [h1]
  rw [Finset.sum_ite_mem, Finset.univ_inter]
  by_cases hw : ∏ u ∈ univ \ lab (K.WW σ), E.chi x u = 0
  · simp only [hw, Complex.ofReal_zero, zero_mul, Finset.sum_const_zero]
  · have hw' := chi_win E x hw
    simp only [← Finset.mul_sum]
    congr 1
    have hint : ∀ ρ ∈ (RA σ).powerset, ∀ τ ∈ (TA σ).powerset,
        Integrable fun w : (∀ c : σ, K.Om c) => E.coreS σ ρ τ x (K.extw σ w) := by
      intro ρ hρ τ hτ
      refine core_integrable E hE σ ρ τ (Finset.mem_filter.mp hσ).2.1
        (fun p hp => (Finset.mem_filter.mp (Finset.mem_powerset.mp hτ hp)).2) x ?_ ?_
      · exact fun A hA u hu => hw' u (Finset.sdiff_subset_sdiff (Finset.subset_univ _) (Finset.Subset.refl _)
          (winS_res (τ := τ) (Finset.mem_powerset.mp hρ) A hA hu))
      · exact fun A hA u hu => hw' u (Finset.sdiff_subset_sdiff (Finset.subset_univ _) (Finset.Subset.refl _)
          (winS_tie (ρ := ρ) (Finset.mem_powerset.mp hτ) A hA hu))
    unfold IW
    have h2 : ∀ ρ ∈ (RA σ).powerset, ∑ τ ∈ (TA σ).powerset, ∫ w : (∀ c : σ, K.Om c), E.coreS σ ρ τ x (K.extw σ w) =
        ∫ w : (∀ c : σ, K.Om c), ∑ τ ∈ (TA σ).powerset, E.coreS σ ρ τ x (K.extw σ w) := fun ρ hρ =>
      (integral_finsetSum _ (hint ρ hρ)).symm
    rw [Finset.sum_congr rfl h2, ← integral_finsetSum _ fun ρ hρ => integrable_finsetSum _ (hint ρ hρ)]
    simp only [sum_core]

omit [NeZero R] in
/-- the Gaussian of a positive definite form is integrable over any set of labels. -/
theorem gauss_integrable {Q : Matrix (A0Var R) (A0Var R) ℝ} (hQ : Q.PosDef) (O : Finset (A0Var R)) :
    Integrable fun x : (↥O → ℝ) => Real.exp (-(1 / 2) * (x ⬝ᵥ (Q.submatrix Subtype.val Subtype.val *ᵥ x))) := by
  have hS : (Q.submatrix (Subtype.val : ↥O → A0Var R) Subtype.val).PosDef := hQ.submatrix Subtype.val_injective
  have h1 := PRF1P.pdens_integral_P1AS5 ((Q.submatrix (Subtype.val : ↥O → A0Var R) Subtype.val)⁻¹) hS.inv
  have h2 : ((Q.submatrix (Subtype.val : ↥O → A0Var R) Subtype.val)⁻¹)⁻¹ = Q.submatrix Subtype.val Subtype.val :=
    Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hS.isUnit)
  unfold PRF1P.pdens at h1
  rw [h2, integral_const_mul] at h1
  exact Integrable.of_integral_ne_zero (right_ne_zero_of_mul (h1.symm ▸ one_ne_zero))

omit [NeZero R] in
theorem ext_meas (O : Finset (A0Var R)) : Measurable (PRF1P.ext O) := by
  refine measurable_pi_iff.mpr fun u => ?_
  unfold PRF1P.ext
  by_cases h : u ∈ O
  · simp only [h, dite_true]
    exact measurable_pi_apply _
  · simp only [h, dite_false]
    exact measurable_const

/-- the Gaussian moment of a finite sum of measurable bounded functions. -/
theorem gmom_sum {ι : Type} (s : Finset ι) {Q : Matrix (A0Var R) (A0Var R) ℝ} (hQ : Q.PosDef) (H : Finset (A0Var R))
    (f : ι → (A0Var R → ℝ) → ℂ) (hm : ∀ i, Measurable (f i)) (hb : ∀ i, ∃ C : ℝ, ∀ x, ‖f i x‖ ≤ C) :
    ∑ i ∈ s, gmom Q H (f i) = gmom Q H fun x => ∑ i ∈ s, f i x := by
  unfold gmom
  rw [← Finset.mul_sum]
  congr 1
  simp only [Finset.mul_sum]
  refine (integral_finsetSum _ fun i _ => ?_).symm
  obtain ⟨C, hC⟩ := hb i
  exact (gauss_integrable hQ (univ \ H)).ofReal.mul_bdd ((hm i).comp (ext_meas _)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => hC _)

/-- the integral of one structure is the sum over its residues, ties and defects. -/
theorem intStr_eq (E : Expo K) (hE : E.Conv) (hs : E.Hs.PosDef) {B : Finset (Fin 2)} {σ : Finset K.C} (hσ : σ ∈ K.fam B) :
    E.intStr σ = ((Real.exp (-E.q0) * ∫ x : A0Var R → ℝ, Real.exp (-(1 / 2) * (x ⬝ᵥ (E.Hs *ᵥ x))) : ℝ) : ℂ) *
      ∑ ρ, ∑ τ, ∑ δ, gmom E.Hs (K.HH σ) (E.phi (mkX B σ ρ τ δ)) := by
  have h1 : ∑ ρ, ∑ τ, ∑ δ, gmom E.Hs (K.HH σ) (E.phi (mkX B σ ρ τ δ)) =
      gmom E.Hs (K.HH σ) fun x => ∑ ρ, ∑ τ, ∑ δ, E.phi (mkX B σ ρ τ δ) x := by
    have h := gmom_sum (univ : Finset (Finset (ResP R) × Finset (TieP R) × Finset (A0Var R))) hs (K.HH σ)
      (fun t => E.phi (mkX B σ t.1 t.2.1 t.2.2)) (fun t => phi_meas E B σ _ _ _) fun t => phi_bdd E hE B σ _ _ _
    simp only [Fintype.sum_prod_type] at h
    exact h
  have hG := (gauss_pos hs).ne'
  rw [h1]
  simp only [sum_phi E hE hσ]
  unfold gmom Expo.intStr
  rw [Complex.ofReal_mul, mul_assoc, mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr hG), ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  show ∫ w : (∀ c : σ, K.Om c), E.dens σ _ _ = _
  simp only [dens_eq, integral_const_mul, quad_ext]
  rfl

/-- **Theorem B** (Section 7.3). -/
theorem theoremB : TheoremB := by
  intro R _ K E hE hs D B
  unfold ZB
  rw [sum_pieces B fun X => cweight D E.Hs (psupp K) (prem K) E.phi X, Finset.mul_sum]
  refine (Finset.sum_congr rfl fun σ hσ => ?_).trans (Finset.sum_subset (Finset.subset_univ (K.fam B)) fun σ _ hσ => ?_)
  · rw [intStr_eq E hE hs hσ]
    simp only [cweight_eq E hs, cps_mk]
  · have h0 : ∀ ρ τ δ, cweight D E.Hs (psupp K) (prem K) E.phi (mkX B σ ρ τ δ) = 0 := by
      intro ρ τ δ
      rw [cweight_eq E hs]
      have : ∀ x, E.phi (mkX B σ ρ τ δ) x = 0 := fun x => by rw [phi_mk, ite_eq_right fun h => hσ h.1]
      unfold gmom
      simp only [this, mul_zero, integral_zero]
    simp only [h0, Finset.sum_const_zero, mul_zero]

end

end PaperLean

#print axioms PaperLean.theoremB
