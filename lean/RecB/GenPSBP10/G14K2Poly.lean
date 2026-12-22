import ShipBase.B2
import RecB.GenPK124.G4F
import RecB.GenPSBP11.GGFrameK2

set_option autoImplicit false

noncomputable section

open Finset

open scoped Classical

namespace RecB.GenPSBP10.G14K2Poly

open RecB.GenPK80.GTiIface RecB.Def.K112StepZeroG RecB.Def.K112StepZeroG2 RecB.GenPSBP11.GGFrameK2

section PolyG

variable {V : Type} [Fintype V] [DecidableEq V] {n : ℕ} (Gf : GasFrameG V n)

theorem rtg_symm {α : Type*} {r : α → α → Prop} (hr : ∀ a b, r a b → r b a) {a b : α}
    (h : Relation.ReflTransGen r a b) : Relation.ReflTransGen r b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head (hr _ _ hbc) ih

theorem WofG_nonempty (hpsne : ∀ A : Gf.PieceG, (Gf.psuppG A).Nonempty) {K : Finset Gf.PieceG}
    (hK : K.Nonempty) : (Gf.WofG K).Nonempty := by
  obtain ⟨A, hA⟩ := hK
  obtain ⟨u, hu⟩ := hpsne A
  exact ⟨u, by unfold GasFrameG.WofG; exact mem_biUnion.2 ⟨A, hA, hu⟩⟩

theorem mem_piecesG_reg {c : Gf.ConfigG} {i : Fin n} (h : i ∈ c.1.1) :
    (Sum.inl (Sum.inl i) : Gf.PieceG) ∈ Gf.piecesG c := by
  unfold GasFrameG.piecesG
  apply mem_union_left
  apply mem_image_of_mem
  simp [GasFrame.pieces, h]

theorem reg_of_mem_piecesG {c : Gf.ConfigG} {i : Fin n} (h : (Sum.inl (Sum.inl i) : Gf.PieceG) ∈ Gf.piecesG c) :
    i ∈ c.1.1 := by
  unfold GasFrameG.piecesG at h
  rcases mem_union.1 h with h | h
  · obtain ⟨p, hp, hpe⟩ := mem_image.1 h
    have hpi : p = Sum.inl i := Sum.inl_injective hpe
    subst hpi
    simpa [GasFrame.pieces] using hp
  · exfalso
    simp [GasFrameG.newPieces] at h

end PolyG

section FrameK

variable {V : Type} [Fintype V] [DecidableEq V] {n : ℕ} (Fr : GGFrameK2 V n)

theorem card_piecesG_le (c : Fr.F.G.ConfigG) : (Fr.F.G.piecesG c).card ≤ c.1.1.card + (Fr.nonReg c).card := by
  have hsplit := Finset.card_filter_add_card_filter_not (s := Fr.F.G.piecesG c) (fun P => Fr.IsReg P)
  have hsub : (Fr.F.G.piecesG c).filter (fun P => Fr.IsReg P) ⊆
      c.1.1.image (fun i => (Sum.inl (Sum.inl i) : Fr.F.G.PieceG)) := by
    intro P hP
    rw [mem_filter] at hP
    obtain ⟨hPc, hReg⟩ := hP
    rcases P with P' | Q'
    · rcases P' with i | P''
      · exact mem_image_of_mem _ (reg_of_mem_piecesG Fr.F.G hPc)
      · exact absurd hReg (fun h => h)
    · exact absurd hReg (fun h => h)
  have h1 := card_le_card hsub
  have h2 := card_image_le (s := c.1.1) (f := fun i => (Sum.inl (Sum.inl i) : Fr.F.G.PieceG))
  unfold GGFrameK2.nonReg
  omega

theorem sum_card_IXK_le {k : ℕ} (X : Fin k → Fr.PolyK2) (hX : Fr.RegOnce X) :
    ∑ j, (Fr.IX (X j)).card ≤ n := by
  have hdisj : ((univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint (fun j => Fr.IX (X j)) := by
    intro j _ j' _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro i hi hi'
    obtain ⟨j0, -, huniq⟩ := hX i
    exact hne ((huniq j hi).trans (huniq j' hi').symm)
  rw [← card_biUnion hdisj]
  exact (card_le_univ _).trans (by rw [Fintype.card_fin])

end FrameK

end RecB.GenPSBP10.G14K2Poly

end
