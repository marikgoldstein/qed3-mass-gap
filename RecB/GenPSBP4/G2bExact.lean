import ShipBase.B2
import RecB.GenPK111.G405M
import RecB.GenPK111.G4E
import RecB.GenPK112.GTiG4
import RecB.GenPK124.G4C4
import RecB.GenPK80.GB3v4
import RecB.GenPSBP3.GGFrameK

set_option autoImplicit false

set_option linter.unusedSectionVars false

set_option linter.deprecated false

noncomputable section

namespace RecB.GenPSBP4.G2bExact

open Finset MeasureTheory

open scoped Classical

open RecB.GenPK80.GTiIface

open RecB.Def.K112StepZeroG RecB.Def.K112StepZeroG2

open RecB.GenPSBP3.GGFrameK

open RecB.GenPK111.G405

section Frame

variable {V : Type} [Fintype V] [DecidableEq V] {n : ℕ} (Fr : GGFrameK V n)

lemma mem_piecesG_inl {c : Fr.F.G.ConfigG} {P : Fr.F.G.base.Piece} :
    (Sum.inl P : Fr.F.G.PieceG) ∈ Fr.F.G.piecesG c ↔ P ∈ Fr.F.G.base.pieces c.1 := by
  simp [GasFrameG.piecesG, GasFrameG.newPieces]

lemma mem_piecesG_carr {c : Fr.F.G.ConfigG} {Y : Fr.F.G.Carr} :
    (Sum.inr (Sum.inl Y) : Fr.F.G.PieceG) ∈ Fr.F.G.piecesG c ↔ Y ∈ c.2.1 := by
  simp [GasFrameG.piecesG, GasFrameG.newPieces]

lemma mem_piecesG_tail {c : Fr.F.G.ConfigG} {T : Fr.F.G.Tail} :
    (Sum.inr (Sum.inr (Sum.inl T)) : Fr.F.G.PieceG) ∈ Fr.F.G.piecesG c ↔ T ∈ c.2.2.1 := by
  simp [GasFrameG.piecesG, GasFrameG.newPieces]

lemma mem_piecesG_lin {c : Fr.F.G.ConfigG} {z : V} :
    (Sum.inr (Sum.inr (Sum.inr (Sum.inl z))) : Fr.F.G.PieceG) ∈ Fr.F.G.piecesG c ↔ z ∈ c.2.2.2.1 := by
  simp [GasFrameG.piecesG, GasFrameG.newPieces]

lemma mem_piecesG_comp {c : Fr.F.G.ConfigG} {K : Fr.F.G.Comp} :
    (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl K)))) : Fr.F.G.PieceG) ∈ Fr.F.G.piecesG c ↔ K ∈ c.2.2.2.2.1 := by
  simp [GasFrameG.piecesG, GasFrameG.newPieces]

lemma mem_piecesG_hole {c : Fr.F.G.ConfigG} {H : Fr.F.G.Hole} :
    (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr H)))) : Fr.F.G.PieceG) ∈ Fr.F.G.piecesG c ↔ H ∈ c.2.2.2.2.2 := by
  simp [GasFrameG.piecesG, GasFrameG.newPieces]

lemma mem_newPieces_iff {c : Fr.F.G.ConfigG} {Q : Fr.F.G.PieceG} :
    Q ∈ Fr.F.G.newPieces c ↔ Q ∈ Fr.F.G.piecesG c ∧ ∀ P, Q ≠ Sum.inl P := by
  rcases Q with P | Y | T | z | K | H
  · constructor
    · intro h; simp [GasFrameG.newPieces] at h
    · rintro ⟨_, h⟩; exact absurd rfl (h P)
  all_goals
    constructor
    · intro h
      exact ⟨by unfold GasFrameG.piecesG; exact mem_union_right _ h, fun P hP => by cases hP⟩
    · rintro ⟨h, _⟩
      unfold GasFrameG.piecesG at h
      rcases mem_union.1 h with h | h
      · obtain ⟨_, _, hP⟩ := mem_image.1 h; cases hP
      · exact h

def cfgOfG (s : Finset Fr.F.G.PieceG) : Fr.F.G.ConfigG :=
  (RecB.GenPK111.G405M.cfgOf Fr.F.G.base s.toLeft,
   univ.filter (fun Y => (Sum.inr (Sum.inl Y) : Fr.F.G.PieceG) ∈ s),
   univ.filter (fun T => (Sum.inr (Sum.inr (Sum.inl T)) : Fr.F.G.PieceG) ∈ s),
   univ.filter (fun z => (Sum.inr (Sum.inr (Sum.inr (Sum.inl z))) : Fr.F.G.PieceG) ∈ s),
   univ.filter (fun K => (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl K)))) : Fr.F.G.PieceG) ∈ s),
   univ.filter (fun H => (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr H)))) : Fr.F.G.PieceG) ∈ s))

lemma piecesG_cfgOfG (s : Finset Fr.F.G.PieceG) : Fr.F.G.piecesG (cfgOfG Fr s) = s := by
  ext Q
  rcases Q with P | Y | T | z | K | H
  · rw [mem_piecesG_inl]
    show P ∈ Fr.F.G.base.pieces (RecB.GenPK111.G405M.cfgOf Fr.F.G.base s.toLeft) ↔ _
    rw [RecB.GenPK111.G405M.pieces_cfgOf, Finset.mem_toLeft]
  · rw [mem_piecesG_carr]; simp [cfgOfG]
  · rw [mem_piecesG_tail]; simp [cfgOfG]
  · rw [mem_piecesG_lin]; simp [cfgOfG]
  · rw [mem_piecesG_comp]; simp [cfgOfG]
  · rw [mem_piecesG_hole]; simp [cfgOfG]

lemma toLeft_piecesG (c : Fr.F.G.ConfigG) : (Fr.F.G.piecesG c).toLeft = Fr.F.G.base.pieces c.1 := by
  ext P
  rw [Finset.mem_toLeft, mem_piecesG_inl]

lemma cfgOfG_piecesG (c : Fr.F.G.ConfigG) : cfgOfG Fr (Fr.F.G.piecesG c) = c := by
  obtain ⟨c1, Yc, Tc, Zc, Kc, Hc⟩ := c
  unfold cfgOfG
  rw [toLeft_piecesG, RecB.GenPK111.G405M.cfgOf_pieces]
  refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))))
  · ext Y; simp only [mem_filter, mem_univ, true_and]; exact mem_piecesG_carr Fr
  · ext T; simp only [mem_filter, mem_univ, true_and]; exact mem_piecesG_tail Fr
  · ext z; simp only [mem_filter, mem_univ, true_and]; exact mem_piecesG_lin Fr
  · ext K; simp only [mem_filter, mem_univ, true_and]; exact mem_piecesG_comp Fr
  · ext H; simp only [mem_filter, mem_univ, true_and]; exact mem_piecesG_hole Fr

lemma piecesG_injective : Function.Injective (Fr.F.G.piecesG) := by
  intro c c' h
  rw [← cfgOfG_piecesG Fr c, ← cfgOfG_piecesG Fr c', h]

lemma mem_defect_cfgOfG {s : Finset Fr.F.G.PieceG} {u : V} :
    u ∈ (cfgOfG Fr s).1.2.2.1 ↔ (Sum.inl (Sum.inr (Sum.inr (Sum.inl u))) : Fr.F.G.PieceG) ∈ s := by
  show u ∈ (RecB.GenPK111.G405M.cfgOf Fr.F.G.base s.toLeft).2.2.1 ↔ _
  rw [RecB.GenPK111.G405M.mem_cfgOf_3, Finset.mem_toLeft]

lemma mem_lin_cfgOfG {s : Finset Fr.F.G.PieceG} {z : V} :
    z ∈ (cfgOfG Fr s).2.2.2.1 ↔ (Sum.inr (Sum.inr (Sum.inr (Sum.inl z))) : Fr.F.G.PieceG) ∈ s := by
  simp [cfgOfG]

lemma mem_newSupp_cfgOfG {s : Finset Fr.F.G.PieceG} {u : V} :
    u ∈ Fr.F.G.newSupp (cfgOfG Fr s) ↔ ∃ Q ∈ s, (∀ P, Q ≠ Sum.inl P) ∧ u ∈ Fr.F.G.psuppG Q := by
  unfold GasFrameG.newSupp
  rw [mem_biUnion]
  constructor
  · rintro ⟨Q, hQ, hu⟩
    rw [mem_newPieces_iff, piecesG_cfgOfG] at hQ
    exact ⟨Q, hQ.1, hQ.2, hu⟩
  · rintro ⟨Q, hQ, hnew, hu⟩
    refine ⟨Q, ?_, hu⟩
    rw [mem_newPieces_iff, piecesG_cfgOfG]
    exact ⟨hQ, hnew⟩

lemma validG_mono {s s' : Finset Fr.F.G.PieceG} (hs : s' ⊆ s) (h : Fr.F.G.ValidG (cfgOfG Fr s)) :
    Fr.F.G.ValidG (cfgOfG Fr s') := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · exact RecB.GenPK111.G405M.valid_mono Fr.F.G.base (Finset.toLeft_subset_toLeft hs) h1
  · intro z hz
    apply h2
    rw [mem_lin_cfgOfG] at hz ⊢
    exact hs hz
  · rw [Finset.disjoint_left] at h3 ⊢
    intro u hu hu'
    apply h3 ((mem_defect_cfgOfG Fr).2 (hs ((mem_defect_cfgOfG Fr).1 hu)))
    rcases mem_union.1 hu' with h | h
    · obtain ⟨Q, hQ, hnew, huQ⟩ := (mem_newSupp_cfgOfG Fr).1 h
      exact mem_union_left _ ((mem_newSupp_cfgOfG Fr).2 ⟨Q, hs hQ, hnew, huQ⟩)
    · exact mem_union_right _ h

end Frame

end RecB.GenPSBP4.G2bExact

end
