import PaperThCG
import PaperGeoProof
import PaperThreeProof

/-!
# The energies along the tower add up: proof of `Unroll`
-/

set_option autoImplicit false

open Finset MeasureTheory
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

open NewLeanP5 ShipGas

namespace UnR

variable {M κ : ℕ} [NeZero M] {g : Geom M κ}

theorem RR_lt (σ : Fam g) {h : ℕ} (hh : h < g.N) : RR σ h = (HO σ h).image (bl (n := side M h)) := by
  unfold RR HO
  rw [Str.R, if_pos hh]
  rfl

/-- the held set is a union of blocks. -/
theorem mem_HO_iff (σ : Fam g) {h : ℕ} (hh : h < g.N) (x : Si (side M (h + 1))) : x ∈ HO σ h ↔ bl (n := side M h) x ∈ RR σ h := by
  rw [RR_lt σ hh]
  constructor
  · intro hx; exact mem_image_of_mem _ hx
  · intro hx
    obtain ⟨x', hx', e⟩ := mem_image.1 hx
    have h1 := (GeP.mem_HO σ h x').1 hx'
    refine (GeP.mem_HO σ h x).2 ?_
    rw [(g.p h).blk x x' e.symm]
    exact h1

/-- the removed sites of the height `h+1` are held. -/
theorem RR_sub_HO (σ : Fam g) (h : ℕ) : RR σ (h + 1) ⊆ HO σ h := by
  intro x hx
  refine (SbP.mem_hold _ _ _ _).2 (ThP.AA_sub_rem _ _ _ _ (mem_union_left _ ?_))
  exact mem_image_of_mem _ hx

/-- the sum over the sites outside the removed set, over the fine sites of the live blocks. -/
theorem sum_split (σ : Fam g) {h : ℕ} (hh : h < g.N) (f : Si (side M (h + 1)) → ℝ) :
    ∑ q ∈ univ \ RR σ h, ∑ t : Offs, f (pt (n := side M h) q t) + ∑ x ∈ HO σ h \ RR σ (h + 1), f x = ∑ x ∈ univ \ RR σ (h + 1), f x := by
  have h1 : ∑ q ∈ univ \ RR σ h, ∑ t : Offs, f (pt (n := side M h) q t) = ∑ x ∈ univ \ HO σ h, f x := by
    rw [← sum_product']
    refine sum_nbij' (fun p => pt (n := side M h) p.1 p.2) (fun x => (bl (n := side M h) x, off (n := side M h) x)) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨q, t⟩ hq
      have hq' := (mem_product.1 hq).1
      refine mem_sdiff.2 ⟨mem_univ _, fun hx => (mem_sdiff.1 hq').2 ?_⟩
      have := (mem_HO_iff σ hh _).1 hx
      rwa [AvP.bl_pt] at this
    · intro x hx
      refine mem_product.2 ⟨mem_sdiff.2 ⟨mem_univ _, fun hq => (mem_sdiff.1 hx).2 ((mem_HO_iff σ hh x).2 hq)⟩, mem_univ _⟩
    · rintro ⟨q, t⟩ _
      exact Prod.ext (AvP.bl_pt q t) (AvP.off_pt q t)
    · intro x _; exact AvP.pt_bl_off x
    · intro p _; rfl
  rw [h1]
  have h2 : univ \ RR σ (h + 1) = (univ \ HO σ h) ∪ (HO σ h \ RR σ (h + 1)) := by
    ext x
    have h3 : x ∈ RR σ (h + 1) → x ∈ HO σ h := fun h' => RR_sub_HO σ h h'
    simp only [mem_sdiff, mem_univ, true_and, mem_union]
    tauto
  rw [h2, sum_union]
  exact disjoint_left.2 fun x hx hx' => (mem_sdiff.1 hx).2 (mem_sdiff.1 hx').1

variable (P : RPar g)

theorem Fh_lt [LamR] {h : ℕ} (hh : h < g.N) : P.Fh h = P.stepF h (P.Fh (h + 1)) := by
  unfold RPar.Fh
  rw [show g.N - h = (g.N - (h + 1)) + 1 by omega]
  rfl

variable (σ : Fam g) (w : Wd M) (y₀ : Yy (side M 0))

theorem mS_lt [LamR] {h : ℕ} (hh : h < g.N) (q : Si (side M h)) : (P.Fh h).mS σ (P.tow σ w y₀ h) w q =
    ∑ t : Offs, (P.Fh (h + 1)).mS σ (P.tow σ w y₀ (h + 1)) w (pt (n := side M h) q t) + kerX (P.tow σ w y₀ h) (P.tow σ w y₀ (h + 1)) q := by
  rw [Fh_lt P hh]; rfl

/-- the terms that were taken out are the energies and the interactions along the tower. -/
theorem tS_eq [LamR] : ∀ (n h : ℕ), h + n = g.N → ∀ i, h ≤ i → i < g.N → ∀ q, (P.Fh h).tS σ (P.tow σ w y₀ h) w i q =
    (P.Fh (i + 1)).mS σ (P.tow σ w y₀ (i + 1)) w q + (P.Fh (i + 1)).WS σ (P.tow σ w y₀ (i + 1)) w q := by
  intro n
  induction n with
  | zero => intro h hn i h1 h2; omega
  | succ n ih =>
    intro h hn i h1 h2 q
    have hh : h < g.N := by omega
    rw [Fh_lt P hh]
    rcases Nat.eq_or_lt_of_le h1 with e | e
    · subst e
      show (if e : h = h then _ else _) = _
      rw [dif_pos rfl]
      rfl
    · show (if e : i = h then _ else _) = _
      rw [dif_neg (by omega)]
      exact ih (h + 1) (by omega) i e h2 q

theorem mS_sum [LamR] : ∀ (n h : ℕ), h + n = g.N → ∑ q ∈ univ \ RR σ h, (P.Fh h).mS σ (P.tow σ w y₀ h) w q + ∑ i ∈ Ico h g.N, ∑ q ∈ HO σ i \ RR σ (i + 1), (P.Fh (i + 1)).mS σ (P.tow σ w y₀ (i + 1)) w q =
    ∑ q ∈ univ \ RR σ g.N, (P.Fh g.N).mS σ (P.tow σ w y₀ g.N) w q + ∑ i ∈ Ico h g.N, ∑ y₁ ∈ univ \ RR σ i, kerX (P.tow σ w y₀ i) (P.tow σ w y₀ (i + 1)) y₁ := by
  intro n
  induction n with
  | zero =>
    intro h hn
    have e : h = g.N := by omega
    subst e
    simp
  | succ n ih =>
    intro h hn
    have hh : h < g.N := by omega
    have h1 := ih (h + 1) (by omega)
    have h2 := sum_split σ hh fun x => (P.Fh (h + 1)).mS σ (P.tow σ w y₀ (h + 1)) w x
    rw [Finset.sum_eq_sum_Ico_succ_bot hh, Finset.sum_eq_sum_Ico_succ_bot hh, sum_congr rfl fun q _ => mS_lt P σ w y₀ hh q, sum_add_distrib]
    linarith

end UnR

/-- **T10 (i).** -/
theorem unroll [LamR] : Unroll := by
  intro M κ _ g P σ _ w y₀
  have h1 := UnR.mS_sum P σ w y₀ g.N 0 (by omega)
  have h2 : ∑ i ∈ range g.N, ∑ q ∈ HO σ i \ RR σ (i + 1), (P.Fh 0).tS σ y₀ w i q =
      ∑ i ∈ range g.N, ∑ q ∈ HO σ i \ RR σ (i + 1), ((P.Fh (i + 1)).mS σ (P.tow σ w y₀ (i + 1)) w q + (P.Fh (i + 1)).WS σ (P.tow σ w y₀ (i + 1)) w q) :=
    sum_congr rfl fun i hi => sum_congr rfl fun q _ => UnR.tS_eq P σ w y₀ g.N 0 (by omega) i (Nat.zero_le _) (mem_range.1 hi) q
  rw [h2]
  simp only [sum_add_distrib, Finset.range_eq_Ico]
  unfold RPar.Etw
  rw [Finset.range_eq_Ico]
  have h3 : P.tow σ w y₀ 0 = y₀ := rfl
  rw [h3] at h1
  linarith

end

end PaperLean

#print axioms PaperLean.unroll
