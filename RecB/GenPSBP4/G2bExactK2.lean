import ShipBase.B2
import RecB.GenPSBP11.GGFrameK2
import RecB.GenPSBP4.G2bExact

set_option autoImplicit false

set_option linter.unusedSectionVars false

set_option linter.deprecated false

noncomputable section

namespace RecB.GenPSBP4.G2bExactK2

open Finset MeasureTheory

open scoped Classical

open RecB.GenPK80.GTiIface

open RecB.Def.K112StepZeroG RecB.Def.K112StepZeroG2

open RecB.GenPSBP11.GGFrameK2

open RecB.GenPK111.G405

section Frame

variable {V : Type} [Fintype V] [DecidableEq V] {n : ℕ} (Fr : GGFrameK2 V n)

abbrev toK : RecB.GenPSBP3.GGFrameK.GGFrameK V n := ⟨Fr.F, Fr.dI, Fr.aP, Fr.wP, Fr.lenP⟩

abbrev cfg (s : Finset Fr.F.G.PieceG) : Fr.F.G.ConfigG := RecB.GenPSBP4.G2bExact.cfgOfG (toK Fr) s

theorem piecesG_cfg (s : Finset Fr.F.G.PieceG) : Fr.F.G.piecesG (cfg Fr s) = s :=
  RecB.GenPSBP4.G2bExact.piecesG_cfgOfG (toK Fr) s

theorem cfg_piecesG (c : Fr.F.G.ConfigG) : cfg Fr (Fr.F.G.piecesG c) = c :=
  RecB.GenPSBP4.G2bExact.cfgOfG_piecesG (toK Fr) c

theorem piecesG_inj : Function.Injective (Fr.F.G.piecesG) :=
  RecB.GenPSBP4.G2bExact.piecesG_injective (toK Fr)

theorem mem_cores_cfg {s : Finset Fr.F.G.PieceG} {Y : Fr.F.G.base.Core} :
    Y ∈ (cfg Fr s).1.2.2.2 ↔ (Sum.inl (Sum.inr (Sum.inr (Sum.inr Y))) : Fr.F.G.PieceG) ∈ s := by
  show Y ∈ (RecB.GenPK111.G405M.cfgOf Fr.F.G.base s.toLeft).2.2.2 ↔ _
  rw [RecB.GenPK111.G405M.mem_cfgOf_4, Finset.mem_toLeft]

theorem mem_newPieces_cfg {s : Finset Fr.F.G.PieceG} {P : Fr.F.G.PieceG} :
    P ∈ Fr.F.G.newPieces (cfg Fr s) ↔ P ∈ s ∧ ∀ Q, P ≠ Sum.inl Q := by
  have h := RecB.GenPSBP4.G2bExact.mem_newPieces_iff (toK Fr) (c := cfg Fr s) (Q := P)
  rw [RecB.GenPSBP4.G2bExact.piecesG_cfgOfG] at h
  exact h

theorem joined_of_meet (D₀ : ℕ) {P Q : Fr.F.G.PieceG} (h : (Fr.F.G.psuppG P ∩ Fr.F.G.psuppG Q).Nonempty) :
    Fr.F.G.JoinedG D₀ P Q := by
  obtain ⟨x, hx⟩ := h
  rw [mem_inter] at hx
  unfold GasFrameG.JoinedG
  have := RecB.GenPK111.G405M.setDist_le_of_mem Fr.F.G.base.d hx.1 hx.2
  rw [Fr.F.G.base.d_self] at this
  omega

theorem validK2_comps (D₀ : ℕ) {S : Finset Fr.F.G.PieceG} (hS : Fr.ValidK2 (cfg Fr S))
    {B : Finset (Finset Fr.F.G.PieceG)} (hB : B ⊆ compsS (Fr.F.G.JoinedG D₀) S) :
    Fr.ValidK2 (cfg Fr (B.biUnion id)) := by
  have hsub : B.biUnion id ⊆ S := by
    intro p hp
    obtain ⟨b, hb, hpb⟩ := mem_biUnion.1 hp
    exact subset_of_mem_compsS (hB hb) hpb
  refine ⟨RecB.GenPSBP4.G2bExact.validG_mono (toK Fr) hsub hS.1, fun P hP => ?_⟩
  have hP' := (mem_newPieces_cfg Fr).1 hP
  have hPS : P ∈ Fr.F.G.newPieces (cfg Fr S) := (mem_newPieces_cfg Fr).2 ⟨hsub hP'.1, hP'.2⟩
  rw [hS.2 P hPS]
  ext Y
  simp only [mem_filter]
  constructor
  · rintro ⟨hY, hmeet⟩
    refine ⟨?_, hmeet⟩
    rw [mem_cores_cfg] at hY ⊢
    obtain ⟨K, hK, hPK⟩ := mem_biUnion.1 hP'.1
    obtain ⟨i, hi, rfl⟩ := mem_image.1 (hB hK)
    have hPc := mem_cls.1 hPK
    have hJ : Fr.F.G.JoinedG D₀ P (Sum.inl (Sum.inr (Sum.inr (Sum.inr Y)))) := by
      apply joined_of_meet Fr D₀
      rw [inter_comm]
      exact hmeet
    have hYc : (Sum.inl (Sum.inr (Sum.inr (Sum.inr Y))) : Fr.F.G.PieceG) ∈ cls (Fr.F.G.JoinedG D₀) S i :=
      mem_cls.2 ⟨hY, hPc.2.tail ⟨hPc.1, hY, hJ⟩⟩
    exact mem_biUnion.2 ⟨cls (Fr.F.G.JoinedG D₀) S i, hK, hYc⟩
  · rintro ⟨hY, hmeet⟩
    exact ⟨(mem_cores_cfg Fr).2 (hsub ((mem_cores_cfg Fr).1 hY)), hmeet⟩

end Frame

end RecB.GenPSBP4.G2bExactK2

end
