import PaperIndF
import PaperAvProof

/-!
# Geometry of the pavings and distances

Proofs of `PavEx`, `GeoDist`, `FamUnion` (module `PaperPavF`) and of `Geo1`, `Geo2` (module `PaperIndF`).
-/

set_option autoImplicit false

open Finset
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

namespace GeP

open NewLeanP5 (cd dT)

/-! ## A. distances on the tori -/

theorem cd_le {m : ℕ} [NeZero m] {a b : ZMod m} {j : ℕ} (h : b = a + j) : cd a b ≤ j := by
  have h1 : b - a = (j : ZMod m) := by rw [h]; ring
  unfold NewLeanP5.cd
  rw [h1]
  exact (min_le_right _ _).trans (by rw [ZMod.val_natCast]; exact Nat.mod_le _ _)

theorem cd_symm {m : ℕ} (a b : ZMod m) : cd a b = cd b a := NewLeanP5.cd_comm_P6 a b

theorem cd_ex {m : ℕ} [NeZero m] (a b : ZMod m) : b = a + (cd a b : ZMod m) ∨ a = b + (cd a b : ZMod m) := by
  unfold NewLeanP5.cd
  rcases min_choice (a - b).val (b - a).val with h | h
  · right; rw [h, ZMod.natCast_zmod_val]; ring
  · left; rw [h, ZMod.natCast_zmod_val]; ring

theorem cd_le_dT {m : ℕ} (z y : Si m) (i : Fin 3) : cd (z i) (y i) ≤ dT z y := Finset.le_sup (f := fun i => cd (z i) (y i)) (mem_univ i)

theorem dT_tri {m : ℕ} [NeZero m] (x y z : Si m) : dT x z ≤ dT x y + dT y z := Finset.sup_le fun i _ =>
  (RecB.GenPK12.SpLettersV3b.cd_triangle _ (y i) _).trans (Nat.add_le_add (cd_le_dT _ _ i) (cd_le_dT _ _ i))

theorem dT_comm {m : ℕ} (x y : Si m) : dT x y = dT y x := NewLeanP5.dT_comm_P6 x y

theorem dT_zero {m : ℕ} [NeZero m] {x y : Si m} (h : dT x y ≤ 0) : x = y := by
  funext i
  have h1 : cd (x i) (y i) = 0 := Nat.le_zero.1 ((cd_le_dT x y i).trans h)
  rcases cd_ex (x i) (y i) with h2 | h2 <;> rw [h1, Nat.cast_zero, add_zero] at h2
  · exact h2.symm
  · exact h2

section blocks

variable {n : ℕ} [NeZero n]

omit [NeZero n] in
theorem dv_cast (X : ℕ) : ((((X : ZMod (5 * n))).val / 5 : ℕ) : ZMod n) = ((X / 5 : ℕ) : ZMod n) := by
  rw [ZMod.val_natCast, Nat.mod_mul_right_div_self, ZMod.natCast_mod]

theorem cd_down (a b : ZMod (5 * n)) : 5 * cd ((a.val / 5 : ℕ) : ZMod n) ((b.val / 5 : ℕ) : ZMod n) ≤ cd a b + 4 := by
  have key : ∀ (a b : ZMod (5 * n)) (j : ℕ), b = a + j → 5 * cd ((a.val / 5 : ℕ) : ZMod n) ((b.val / 5 : ℕ) : ZMod n) ≤ j + 4 := by
    intro a b j h
    have h1 : b = ((a.val + j : ℕ) : ZMod (5 * n)) := by rw [h]; push_cast; rw [ZMod.natCast_zmod_val]
    have h2 : ((b.val / 5 : ℕ) : ZMod n) = ((a.val / 5 : ℕ) : ZMod n) + (((a.val + j) / 5 - a.val / 5 : ℕ) : ZMod n) := by
      rw [h1, dv_cast, ← Nat.cast_add]; congr 1; omega
    have h3 := cd_le h2
    omega
  rcases cd_ex a b with h | h
  · exact key a b _ h
  · rw [cd_symm ((a.val / 5 : ℕ) : ZMod n)]
    exact key b a _ h

theorem cd_up (a b : ZMod (5 * n)) : cd a b ≤ 5 * cd ((a.val / 5 : ℕ) : ZMod n) ((b.val / 5 : ℕ) : ZMod n) + 4 := by
  have key : ∀ (a b : ZMod (5 * n)) (d : ℕ), ((b.val / 5 : ℕ) : ZMod n) = ((a.val / 5 : ℕ) : ZMod n) + d → cd a b ≤ 5 * d + 4 := by
    intro a b d h
    have h1 : ((5 * (b.val / 5) : ℕ) : ZMod (5 * n)) = ((5 * (a.val / 5 + d) : ℕ) : ZMod (5 * n)) := by
      rw [← Nat.cast_add] at h
      rw [ZMod.natCast_eq_natCast_iff] at h ⊢
      exact Nat.ModEq.mul_left' 5 h
    have ha : a = ((5 * (a.val / 5) + a.val % 5 : ℕ) : ZMod (5 * n)) := by rw [Nat.div_add_mod, ZMod.natCast_zmod_val]
    have hb : b = ((5 * (b.val / 5) + b.val % 5 : ℕ) : ZMod (5 * n)) := by rw [Nat.div_add_mod, ZMod.natCast_zmod_val]
    have hb' : b = ((5 * (a.val / 5 + d) + b.val % 5 : ℕ) : ZMod (5 * n)) := by rw [Nat.cast_add, ← h1, ← Nat.cast_add]; exact hb
    by_cases hc : a.val % 5 ≤ 5 * d + b.val % 5
    · have h2 : b = a + ((5 * d + b.val % 5 - a.val % 5 : ℕ) : ZMod (5 * n)) := by
        calc b = ((5 * (a.val / 5) + a.val % 5 : ℕ) : ZMod (5 * n)) + ((5 * d + b.val % 5 - a.val % 5 : ℕ) : ZMod (5 * n)) := by
              rw [← Nat.cast_add]; exact hb'.trans (congrArg _ (by omega))
          _ = _ := by rw [← ha]
      exact (cd_le h2).trans (by omega)
    · have h2 : a = b + ((a.val % 5 - (5 * d + b.val % 5) : ℕ) : ZMod (5 * n)) := by
        calc a = ((5 * (a.val / 5 + d) + b.val % 5 : ℕ) : ZMod (5 * n)) + ((a.val % 5 - (5 * d + b.val % 5) : ℕ) : ZMod (5 * n)) := by
              rw [← Nat.cast_add]; exact ha.trans (congrArg _ (by omega))
          _ = _ := by rw [← hb']
      rw [cd_symm]
      exact (cd_le h2).trans (by omega)
  rcases cd_ex ((a.val / 5 : ℕ) : ZMod n) ((b.val / 5 : ℕ) : ZMod n) with h | h
  · exact key a b _ h
  · rw [cd_symm, cd_symm ((a.val / 5 : ℕ) : ZMod n)]
    rw [cd_symm ((a.val / 5 : ℕ) : ZMod n)] at h
    exact key b a _ h

/-- the distance of the blocks and the distance of the sites. -/
theorem dT_down (x x' : Si (5 * n)) : 5 * dT (bl x) (bl x') ≤ dT x x' + 4 := by
  have : dT (bl x) (bl x') ≤ (dT x x' + 4) / 5 := Finset.sup_le fun i _ => by
    have h1 := cd_down (x i) (x' i)
    have h2 := cd_le_dT x x' i
    show cd (bl x i) (bl x' i) ≤ _
    simp only [bl]; omega
  omega

theorem dT_up (x x' : Si (5 * n)) : dT x x' ≤ 5 * dT (bl x) (bl x') + 4 := Finset.sup_le fun i _ => by
  have h1 := cd_up (x i) (x' i)
  have h2 := cd_le_dT (bl x) (bl x') i
  simp only [bl] at h2; omega

end blocks

/-- seen from the unit lattice. -/
theorem dT_unit {M : ℕ} [NeZero M] : ∀ (h : ℕ) (x x' : Si (side M h)), 5 ^ h * dT (up M h x) (up M h x') + 1 ≤ dT x x' + 5 ^ h := by
  intro h
  induction h with
  | zero => intro x x'; show 5 ^ 0 * dT x x' + 1 ≤ _; simp
  | succ h ih =>
    intro x x'
    have h1 := ih (bl x) (bl x')
    have h2 : 5 * dT (bl (n := side M h) x) (bl (n := side M h) x') ≤ dT (M := side M (h + 1)) x x' + 4 := dT_down (n := side M h) x x'
    have h3 : 5 ^ (h + 1) * dT (up M (h + 1) x) (up M (h + 1) x') = 5 * (5 ^ h * dT (up M h (bl x)) (up M h (bl x'))) := by
      show 5 ^ (h + 1) * dT (up M h (bl x)) (up M h (bl x')) = _
      rw [pow_succ]; ring
    rw [h3, pow_succ]
    omega

/-- a site between two sites. -/
theorem dT_split {m : ℕ} [NeZero m] : ∀ (a b : ℕ) (x z : Si m), dT x z ≤ a + b → ∃ w, dT x w ≤ a ∧ dT w z ≤ b := by
  intro a
  induction a with
  | zero => intro b x z h; exact ⟨x, by rw [SbP.dT_self], by simpa using h⟩
  | succ a ih =>
    intro b x z h
    obtain ⟨w, h1, h2⟩ := ih (b + 1) x z (by omega)
    obtain ⟨w', h3, h4⟩ := SbP.dT_step w z b h2
    refine ⟨w', ?_, h3⟩
    have := dT_tri x w w'
    rw [dT_comm w w'] at this
    omega

/-! ## B. layers of cubes and distances -/

variable {M κ : ℕ} [NeZero M]

/-- a site at distance `≤ i ρ` of a site whose cube lies in `j` layers around `S` has its cube in `i + j` layers around `S`. -/
theorem dil_walk {h : ℕ} {p : Paving M h κ} {ρ : ℕ} (hp : PavM p ρ) (G : Geo (El (side M h)) p.Q) (hG : G.nb = p.nb) (S : Finset p.Q) (j : ℕ) :
    ∀ (i : ℕ) (x z : Si (side M (h + 1))), dT x z ≤ i * ρ → p.pav z ∈ G.dil j S → p.pav x ∈ G.dil (i + j) S := by
  intro i
  induction i with
  | zero =>
    intro x z h1 h2
    rw [Nat.zero_mul] at h1
    rw [dT_zero h1, Nat.zero_add]
    exact h2
  | succ i ih =>
    intro x z h1 h2
    obtain ⟨w, h3, h4⟩ := dT_split ρ (i * ρ) x z (by rw [Nat.succ_mul] at h1; omega)
    have h5 := ih w z h4 h2
    rw [show i + 1 + j = (i + j) + 1 by omega]
    rcases hp.far x w h3 with h6 | h6
    · rw [h6]; exact ThP.dil_succ_sub G _ _ h5
    · exact ThP.nb_mem_dil G h5 (by rw [hG]; exact p.nb_symm _ _ h6)

variable {g : Geom M κ}

theorem mem_HO (σ : Fam g) (h : ℕ) (x : Si (side M (h + 1))) : x ∈ HO σ h ↔ (g.p h).pav x ∈ SbP.Rq g (Str.joinF σ) h := SbP.mem_hold _ _ _ _

theorem mem_layA (σ : Fam g) (h j : ℕ) (x : Si (side M (h + 1))) :
    x ∈ layA σ h j ↔ (g.p h).pav x ∈ ((g.p h).geo (RR σ (h + 1))).dil j (((g.p h).geo (RR σ (h + 1))).AA ((Str.joinF σ).t h).1) := by
  simp [layA]

theorem mem_outS (σ : Fam g) (h : ℕ) (x : Si (side M (h + 1))) : x ∈ outS σ h ↔ (g.p h).pav x ∈ (SbP.Gg g (Str.joinF σ) h).outer (SbP.Rq g (Str.joinF σ) h) := by
  simp only [outS, mem_filter, mem_univ, true_and]
  rfl

theorem RR_image (σ : Fam g) {h : ℕ} (hh : h < g.N) : RR σ h = (HO σ h).image (bl (n := side M h)) := SbP.R_lt _ _ _ hh

theorem HO_blk (σ : Fam g) (h : ℕ) (x x' : Si (side M (h + 1))) (hx : bl (n := side M h) x = bl (n := side M h) x') : x ∈ HO σ h ↔ x' ∈ HO σ h := by
  rw [mem_HO, mem_HO, (g.p h).blk x x' hx]

theorem RR_sub (σ : Fam g) (h : ℕ) : RR σ (h + 1) ⊆ HO σ h := fun x hx => (mem_HO σ h x).2 (SbP.R0_mem hx)

/-- (a), the cubes of the violated elements with their layers. -/
theorem far_lay {σ : Fam g} {h ρ : ℕ} (hp : PavM (g.p h) ρ) {x : Si (side M (h + 1))} (hx : x ∉ HO σ h) {j : ℕ} (hj : j ≤ 11) {z : Si (side M (h + 1))} (hz : z ∈ layA σ h j) :
    (11 - j) * ρ < dT x z := by
  by_contra hn
  refine hx ((mem_HO σ h x).2 (ThP.dil11_sub_rem _ _ _ _ ?_))
  have h1 := dil_walk hp ((g.p h).geo (RR σ (h + 1))) rfl _ j (11 - j) x z (not_lt.1 hn) ((mem_layA σ h j z).1 hz)
  rwa [Nat.sub_add_cancel hj] at h1

theorem RR_lay (σ : Fam g) (h : ℕ) : RR σ (h + 1) ⊆ layA σ h 0 := fun x hx =>
  (mem_layA σ h 0 x).2 (mem_union_left _ (Finset.mem_image_of_mem _ hx))

theorem far_RR {σ : Fam g} {h ρ : ℕ} (hp : PavM (g.p h) ρ) {x : Si (side M (h + 1))} (hx : x ∉ HO σ h) {z : Si (side M (h + 1))} (hz : z ∈ RR σ (h + 1)) : 11 * ρ < dT x z :=
  far_lay hp hx (j := 0) (Nat.zero_le _) (RR_lay σ h hz)

/-- (b), with a free radius. -/
theorem far_deep {σ : Fam g} {h ρ r : ℕ} (hp : PavM (g.p h) ρ) (hh : h < g.N) (hr : r ≤ ρ) (hρ : 1 ≤ ρ) {y : Si (side M h)} (hy : y ∉ RR σ h) {z : Si (side M h)} (hz : z ∈ deepS σ h) : r < dT y z := by
  by_contra hn
  obtain ⟨z', hz', rfl⟩ := Finset.mem_image.1 hz
  have h0 : bl (n := side M h) (pt y fun _ => 0) = y := AvP.bl_pt y _
  have h1 : (pt y fun _ => 0 : Si (side M (h + 1))) ∉ HO σ h := by
    intro h2
    apply hy
    rw [RR_image σ hh]
    exact Finset.mem_image.2 ⟨_, h2, h0⟩
  have h2 := far_lay hp h1 (j := 1) (by norm_num) hz'
  have h3 : dT (M := side M (h + 1)) (pt y fun _ => 0) z' ≤ 5 * dT (bl (n := side M h) (pt y fun _ => 0)) (bl (n := side M h) z') + 4 := dT_up (n := side M h) _ _
  rw [h0] at h3
  omega

theorem joinF_single (c : Str g.p) : Str.joinF ({c} : Finset (Str g.p)) = c := by
  refine SbP.str_ext (fun h => ?_) ?_ ?_ <;> simp [Str.joinF]

theorem RR_single (c : Str g.p) (h : ℕ) : RR {c} h = SbP.Rr g c h := by
  unfold RR; rw [joinF_single]

theorem HO_single_WW (c : Str g.p) {h : ℕ} (hh : h < g.N) {x : Si (side M (h + 1))} (hx : x ∈ HO {c} h) : up M (h + 1) x ∈ c.WW g := by
  rw [mem_HO, joinF_single] at hx
  exact SbP.Rq_WW c hh hx

/-- two components are far from each other at every height. -/
theorem far_comp {σ : Fam g} (hσ : IsFam g σ) {h : ℕ} (hh : h < g.N) {c c' : Str g.p} (hc : c ∈ σ) (hc' : c' ∈ σ) (hn : c ≠ c') {x x' : Si (side M (h + 1))} (hx : x ∈ HO {c} h) (hx' : x' ∈ HO {c'} h) :
    5 ^ (h + 1) * g.r < dT x x' := by
  have h1 := hσ.2 c hc c' hc' hn _ (HO_single_WW c hh hx) _ (HO_single_WW c' hh hx')
  have h2 := dT_unit (h + 1) x x'
  have h3 : 5 ^ (h + 1) * (g.r + 1) ≤ 5 ^ (h + 1) * dT (up M (h + 1) x) (up M (h + 1) x') := Nat.mul_le_mul_left _ h1
  rw [Nat.mul_add, Nat.mul_one] at h3
  omega

end GeP

open GeP in
theorem geoDist : GeoDist := by
  intro M κ _ g rh hP hm h25 σ hσ h hh
  have hp := hP h hh
  have hρ := h25 (h + 1)
  refine ⟨RR_image σ hh, HO_blk σ h, RR_sub σ h, fun x hx => ⟨fun z hz => far_RR hp hx hz, fun j hj z hz => far_lay hp hx (by omega) hz⟩,
    fun y hy z hz => far_deep hp hh (hm h) (by omega) hy hz, ?_, ?_, ?_, ?_⟩
  · intro i hi y hy z hz
    by_contra hn
    have h1 := far_RR (hP i (by omega)) hn hy
    rw [dT_comm] at h1
    omega
  · intro x _ z hz h1 h2
    have h3 := far_lay hp hz (by norm_num) h2
    rw [dT_comm] at h3
    omega
  · intro x hx
    exact SbP.R_zero _ (h + 1 - 1) (by omega) (bl (n := side M h) x) (by show _ ∈ RR σ h; rw [RR_image σ hh]; exact Finset.mem_image_of_mem _ hx)
  · intro c hc c' hc' hn x hx x' hx'
    have h1 := far_comp hσ hh hc hc' hn hx hx'
    have h2 : 5 ^ (h + 1) * (g.r - 1) ≤ 5 ^ (h + 1) * g.r := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    omega

namespace GeP

/-! ## C. families and their components -/

variable {M κ : ℕ} [NeZero M] {g : Geom M κ}

theorem dil_biUnion {E Q ι : Type} [Fintype E] [LinearOrder E] [Fintype Q] (G : Geo E Q) (j : ℕ) (S : Finset ι) (f : ι → Finset Q) : G.dil j (S.biUnion f) = S.biUnion fun i => G.dil j (f i) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    ext q
    rw [ThP.mem_dil_succ, ih]
    simp only [mem_biUnion, ThP.mem_dil_succ]
    constructor
    · rintro ⟨q', ⟨i, hi, h1⟩, h2⟩
      exact ⟨i, hi, q', h1, h2⟩
    · rintro ⟨i, hi, q', h1, h2⟩
      exact ⟨q', ⟨i, hi, h1⟩, h2⟩

theorem image_union {α β ι : Type} [DecidableEq α] [DecidableEq β] (f : α → β) {σ : Finset ι} {S : Finset α} {T : ι → Finset α} (h : S = σ.biUnion T) : S.image f = σ.biUnion fun c => (T c).image f := by
  rw [h, Finset.biUnion_image]

theorem RR_union {σ : Fam g} (hσ : IsFam g σ) {h : ℕ} (hh : h ≤ g.N) : RR σ h = σ.biUnion fun c => RR {c} h := by
  refine ((SbP.fam_all σ hσ).2.1 h hh).trans ?_
  exact Finset.biUnion_congr rfl fun c _ => (RR_single c h).symm

theorem Rq_single (c : Str g.p) (h : ℕ) : SbP.Rq g (Str.joinF {c}) h = SbP.Rq g c h := by rw [joinF_single]

theorem HO_union {σ : Fam g} (hσ : IsFam g σ) {h : ℕ} (hh : h < g.N) : HO σ h = σ.biUnion fun c => HO {c} h := by
  ext x
  rw [mem_HO, (SbP.fam_step σ hh hσ).1]
  simp only [mem_biUnion, mem_HO, Rq_single]

theorem AA_union {σ : Fam g} (hσ : IsFam g σ) {h : ℕ} (hh : h < g.N) : ((g.p h).geo (RR σ (h + 1))).AA ((Str.joinF σ).t h).1 =
    σ.biUnion fun c => ((g.p h).geo (RR {c} (h + 1))).AA ((Str.joinF {c}).t h).1 := by
  ext q
  simp only [Geo.AA, mem_union, mem_biUnion]
  have e : q ∈ ((g.p h).geo (RR σ (h + 1))).R0 ↔ ∃ c ∈ σ, q ∈ ((g.p h).geo (RR {c} (h + 1))).R0 := by
    show q ∈ (RR σ (h + 1)).image (g.p h).pav ↔ ∃ c ∈ σ, q ∈ (RR {c} (h + 1)).image (g.p h).pav
    have h1 := image_union (g.p h).pav (RR_union hσ (Nat.succ_le_of_lt hh))
    exact (Finset.ext_iff.1 h1 q).trans mem_biUnion
  rw [e]
  constructor
  · rintro (⟨c, hc, h1⟩ | ⟨e, he, h1⟩)
    · exact ⟨c, hc, Or.inl h1⟩
    · obtain ⟨c, hc, h2⟩ := mem_biUnion.1 he
      exact ⟨c, hc, Or.inr ⟨e, by rw [joinF_single]; exact h2, h1⟩⟩
  · rintro ⟨c, hc, h1 | ⟨e, he, h1⟩⟩
    · exact Or.inl ⟨c, hc, h1⟩
    · rw [joinF_single] at he
      exact Or.inr ⟨e, mem_biUnion.2 ⟨c, hc, he⟩, h1⟩

theorem layA_union {σ : Fam g} (hσ : IsFam g σ) {h : ℕ} (hh : h < g.N) (j : ℕ) : layA σ h j = σ.biUnion fun c => layA {c} h j := by
  ext x
  rw [mem_layA, AA_union hσ hh, dil_biUnion]
  simp only [mem_biUnion, mem_layA]
  refine exists_congr fun c => and_congr_right fun _ => ?_
  rw [ThP.dil_congr (g := (g.p h).geo (RR {c} (h + 1))) (g₁ := (g.p h).geo (RR σ (h + 1))) rfl]

theorem outS_union {σ : Fam g} (hσ : IsFam g σ) {h : ℕ} (hh : h < g.N) : outS σ h = σ.biUnion fun c => outS {c} h := by
  ext x
  simp only [mem_biUnion, mem_outS, ThP.mem_outer, Rq_single]
  rw [(SbP.fam_step σ hh hσ).1]
  simp only [mem_biUnion, not_exists, not_and]
  constructor
  · rintro ⟨⟨c, hc, h1⟩, q', h2, h3⟩
    exact ⟨c, hc, h1, q', h2 c hc, h3⟩
  · rintro ⟨c, hc, h1, q', h2, h3⟩
    refine ⟨⟨c, hc, h1⟩, q', fun c' hc' h4 => ?_, h3⟩
    by_cases hn : c = c'
    · subst hn; exact h2 h4
    · exact (SbP.apart_two (hσ.2 c hc c' hc' hn) hh (RR σ (h + 1)) _ h1 _ h4).2 h3

theorem deepS_union {σ : Fam g} (hσ : IsFam g σ) {h : ℕ} (hh : h < g.N) : deepS σ h = σ.biUnion fun c => deepS {c} h :=
  image_union (bl (n := side M h)) (layA_union hσ hh 1)

end GeP

open GeP in
theorem famUnion : FamUnion := fun _ _ _ _ _ hσ => ⟨fun _ hh => RR_union hσ hh, fun _ hh =>
  ⟨HO_union hσ hh, rfl, fun j => layA_union hσ hh j, deepS_union hσ hh, outS_union hσ hh⟩⟩

namespace GeP

open NewLeanP5 (cd dT)

/-! ## D. pavings exist -/

/-- a division of `0, ..., n-1` into `K` intervals of length `ρ` to `ρ + 25`, with end points divisible by 5. -/
structure Cut (n ρ K : ℕ) where
  s : ℕ → ℕ
  s0 : s 0 = 0
  sK : s K = n
  lo : ∀ i, s i + ρ ≤ s (i + 1)
  hi : ∀ i, s (i + 1) ≤ s i + (ρ + 25)
  dv : ∀ i, 5 ∣ s i

theorem cut_ex {n ρ : ℕ} (hn : 25 ∣ n) (hρ : 25 ∣ ρ) (h0 : 0 < ρ) (h1 : ρ * (ρ + 25) ≤ n) (h2 : 4 * (ρ + 25) ≤ n) : ∃ K, 4 ≤ K ∧ Nonempty (Cut n ρ K) := by
  obtain ⟨m, rfl⟩ := hn
  obtain ⟨q, rfl⟩ := hρ
  have hq : 0 < q := by omega
  have h3 : q * (q + 1) ≤ m := by nlinarith
  have h4 : q + 1 ≤ m / q := (Nat.le_div_iff_mul_le hq).2 (by rw [Nat.mul_comm]; exact h3)
  have h5 : m % q < q := Nat.mod_lt _ hq
  have h6 : q * (m / q) + m % q = m := Nat.div_add_mod m q
  refine ⟨m / q, (Nat.le_div_iff_mul_le hq).2 (by omega), ⟨⟨fun i => i * (25 * q) + 25 * (i - (m / q - m % q)), by simp, ?_, fun i => ?_, fun i => ?_, fun i => ?_⟩⟩⟩
  · have e1 : m / q - (m / q - m % q) = m % q := by omega
    show m / q * (25 * q) + 25 * (m / q - (m / q - m % q)) = 25 * m
    rw [e1]
    calc m / q * (25 * q) + 25 * (m % q) = 25 * (q * (m / q) + m % q) := by ring
      _ = 25 * m := by rw [h6]
  · show i * (25 * q) + 25 * (i - (m / q - m % q)) + 25 * q ≤ (i + 1) * (25 * q) + 25 * (i + 1 - (m / q - m % q))
    rw [Nat.succ_mul i]; omega
  · show (i + 1) * (25 * q) + 25 * (i + 1 - (m / q - m % q)) ≤ i * (25 * q) + 25 * (i - (m / q - m % q)) + (25 * q + 25)
    rw [Nat.succ_mul i]; omega
  · show 5 ∣ i * (25 * q) + 25 * (i - (m / q - m % q))
    exact Dvd.dvd.add (Dvd.dvd.mul_left ⟨5 * q, by ring⟩ i) (Dvd.dvd.mul_right ⟨5, rfl⟩ _)

namespace Cut

variable {n ρ K : ℕ} (c : Cut n ρ K)

theorem mono : Monotone c.s := monotone_nat_of_le_succ fun i => (Nat.le_add_right _ _).trans (c.lo i)

/-- the interval of a number. -/
def idx (v : ℕ) : ℕ := Nat.findGreatest (fun i => c.s i ≤ v) K

theorem idx_lo (v : ℕ) : c.s (c.idx v) ≤ v :=
  Nat.findGreatest_spec (P := fun i => c.s i ≤ v) (Nat.zero_le K) (by show c.s 0 ≤ v; rw [c.s0]; exact Nat.zero_le _)

theorem idx_lt {v : ℕ} (hv : v < n) : c.idx v < K := by
  refine lt_of_le_of_ne (Nat.findGreatest_le _) fun h => ?_
  have h1 := c.idx_lo v
  rw [h, c.sK] at h1
  omega

theorem idx_hi {v : ℕ} (hv : v < n) : v < c.s (c.idx v + 1) := by
  have h1 := Nat.findGreatest_is_greatest (P := fun i => c.s i ≤ v) (n := K) (k := c.idx v + 1) (Nat.lt_succ_self _) (c.idx_lt hv)
  exact not_le.1 h1

theorem idx_eq {v i : ℕ} (hv : v < n) (h1 : c.s i ≤ v) (h2 : v < c.s (i + 1)) : c.idx v = i := by
  have h3 := c.idx_lo v
  have h4 := c.idx_hi hv
  rcases lt_trichotomy (c.idx v) i with h | h | h
  · have := c.mono (Nat.succ_le_of_lt h)
    simp only [Nat.succ_eq_add_one] at this; omega
  · exact h
  · have := c.mono (Nat.succ_le_of_lt h)
    simp only [Nat.succ_eq_add_one] at this; omega

end Cut

/-- equal or neighbours on the circle of `K` intervals. -/
def nr1 (K i j : ℕ) : Prop := i = j ∨ i + 1 = j ∨ j + 1 = i ∨ (i = 0 ∧ j + 1 = K) ∨ (j = 0 ∧ i + 1 = K)

theorem nr1_symm {K i j : ℕ} (h : nr1 K i j) : nr1 K j i := by unfold nr1 at *; omega

theorem nr1_card {K : ℕ} (i : Fin K) : (univ.filter fun j : Fin K => nr1 K i j).card ≤ 3 := by
  have h1 : (univ.filter fun j : Fin K => nr1 K i j).image Fin.val ⊆ ({(i : ℕ), (if (i : ℕ) + 1 = K then 0 else (i : ℕ) + 1), (if (i : ℕ) = 0 then K - 1 else (i : ℕ) - 1)} : Finset ℕ) := by
    intro j' hj'
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hj'
    have h2 : nr1 K i j := (mem_filter.1 hj).2
    have h3 := i.2
    have h4 := j.2
    unfold nr1 at h2
    simp only [mem_insert, mem_singleton]
    split_ifs <;> omega
  calc _ = ((univ.filter fun j : Fin K => nr1 K i j).image Fin.val).card := (card_image_of_injective _ Fin.val_injective).symm
    _ ≤ _ := card_le_card h1
    _ ≤ 3 := Finset.card_le_three

section one

variable {n ρ K : ℕ} [NeZero n] (c : Cut n ρ K)

theorem val_add (a : ZMod n) (j : ℕ) (hj : j ≤ n) : (a + (j : ZMod n)).val = if a.val + j < n then a.val + j else a.val + j - n := by
  have h1 : a + (j : ZMod n) = ((a.val + j : ℕ) : ZMod n) := by push_cast; rw [ZMod.natCast_zmod_val]
  have h2 := ZMod.val_lt a
  rw [h1, ZMod.val_natCast]
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rcases Nat.lt_or_ge (a.val + j - n) n with h3 | h3
    · rw [Nat.mod_eq_sub_mod (not_lt.1 h), Nat.mod_eq_of_lt h3]
    · omega

theorem nr1_of_cd (hK : 1 ≤ K) (a b : ZMod n) (h : cd a b ≤ ρ) : nr1 K (c.idx a.val) (c.idx b.val) := by
  have hρn : ρ ≤ n := by
    have h1 := c.lo 0
    have h2 := c.mono hK
    rw [c.s0] at h1; rw [c.sK] at h2; simp only [Nat.zero_add] at h1; omega
  have key : ∀ (a b : ZMod n) (j : ℕ), j ≤ ρ → b = a + j → nr1 K (c.idx a.val) (c.idx b.val) := by
    intro a b j hj hb
    have h1 := val_add a j (hj.trans hρn)
    rw [← hb] at h1
    have ha := ZMod.val_lt a
    have hb' := ZMod.val_lt b
    have h2 := c.idx_lo a.val
    have h3 := c.idx_hi ha
    split_ifs at h1 with h4
    · by_cases h5 : b.val < c.s (c.idx a.val + 1)
      · left; exact (c.idx_eq hb' (by omega) h5).symm
      · right; left
        have h6 := c.lo (c.idx a.val + 1)
        exact (c.idx_eq hb' (not_lt.1 h5) (by omega)).symm
    · obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
      have h5 := c.lo k
      have h6 := c.lo 0
      have h7 := c.s0
      rw [c.sK] at h5
      have h8 : c.idx a.val = k := c.idx_eq ha (by omega) (by rw [c.sK]; exact ha)
      have h9 : c.idx b.val = 0 := c.idx_eq hb' (by omega) (by omega)
      rw [h8, h9]
      right; right; right; right
      exact ⟨rfl, rfl⟩
  rcases cd_ex a b with h1 | h1
  · exact key a b _ h h1
  · exact nr1_symm (key b a _ h h1)

theorem cd_abs {a b : ZMod n} {t : ℕ} (h : b.val ≤ a.val + t) (h' : a.val ≤ b.val + t) : cd a b ≤ t := by
  rcases le_total a.val b.val with h1 | h1
  · have h2 : b = a + ((b.val - a.val : ℕ) : ZMod n) := by rw [Nat.cast_sub h1, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; ring
    exact (cd_le h2).trans (by omega)
  · have h2 : a = b + ((a.val - b.val : ℕ) : ZMod n) := by rw [Nat.cast_sub h1, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; ring
    rw [cd_symm]
    exact (cd_le h2).trans (by omega)

theorem cd_wrap {a b : ZMod n} {t : ℕ} (h : a.val + n ≤ b.val + t) : cd a b ≤ t := by
  have h1 := ZMod.val_lt b
  have h2 : a = b + ((a.val + n - b.val : ℕ) : ZMod n) := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_self]; ring
  rw [cd_symm]
  exact (cd_le h2).trans (by omega)

theorem cd_of_nr1 (a b : ZMod n) (h : nr1 K (c.idx a.val) (c.idx b.val)) : cd a b ≤ 2 * (ρ + 25) := by
  have ha := ZMod.val_lt a
  have hb := ZMod.val_lt b
  have a1 := c.idx_lo a.val
  have a2 := c.idx_hi ha
  have a3 := c.hi (c.idx a.val)
  have b1 := c.idx_lo b.val
  have b2 := c.idx_hi hb
  have b3 := c.hi (c.idx b.val)
  have s0 := c.s0
  have sK := c.sK
  rcases h with h | h | h | ⟨h, h'⟩ | ⟨h, h'⟩
  · rw [← h] at b1 b2
    exact cd_abs (by omega) (by omega)
  · rw [← h] at b1 b2 b3
    exact cd_abs (by omega) (by omega)
  · rw [← h] at a1 a2 a3
    exact cd_abs (by omega) (by omega)
  · rw [h] at a1 a2 a3
    rw [h', sK] at b2 b3
    exact cd_wrap (by omega)
  · rw [h] at b1 b2 b3
    rw [h', sK] at a2 a3
    rw [cd_symm]
    exact cd_wrap (by omega)

end one

theorem dvd_side (M : ℕ) : ∀ h, M ∣ side M h
  | 0 => dvd_refl M
  | h + 1 => Dvd.dvd.mul_left (dvd_side M h) 5

/-- the cube of a site. -/
def pvC {n ρ K : ℕ} [NeZero n] (c : Cut n ρ K) (x : Si n) : Fin 3 → Fin K := fun i => ⟨c.idx (x i).val, c.idx_lt (ZMod.val_lt (x i))⟩

def nbC (K : ℕ) (q q' : Fin 3 → Fin K) : Prop := q ≠ q' ∧ ∀ i, nr1 K (q i) (q' i)

theorem eq_or_nbC {K : ℕ} (q q' : Fin 3 → Fin K) : (q = q' ∨ nbC K q q') ↔ ∀ i, nr1 K (q i) (q' i) := by
  constructor
  · rintro (rfl | h) i
    · exact Or.inl rfl
    · exact h.2 i
  · intro h
    by_cases h1 : q = q'
    · exact Or.inl h1
    · exact Or.inr ⟨h1, h⟩

section three

variable {n ρ K : ℕ} [NeZero n] (c : Cut n ρ K)

theorem pvC_far (hK : 1 ≤ K) (x x' : Si n) (h : dT x x' ≤ ρ) : pvC c x = pvC c x' ∨ nbC K (pvC c x) (pvC c x') :=
  (eq_or_nbC _ _).2 fun i => nr1_of_cd c hK (x i) (x' i) ((cd_le_dT x x' i).trans h)

theorem pvC_near (x x' : Si n) (h : pvC c x = pvC c x' ∨ nbC K (pvC c x) (pvC c x')) : dT x x' ≤ 2 * (ρ + 25) :=
  Finset.sup_le fun i _ => cd_of_nr1 c (x i) (x' i) ((eq_or_nbC _ _).1 h i)

theorem pvC_surj (hρ : 0 < ρ) : Function.Surjective (pvC c) := by
  intro q
  refine ⟨fun i => ((c.s (q i) : ℕ) : ZMod n), funext fun i => Fin.ext ?_⟩
  have h1 := c.lo (q i)
  have h2 : c.s (q i + 1) ≤ n := (c.mono (Nat.succ_le_of_lt (q i).2)).trans c.sK.le
  have h3 : ((c.s (q i) : ℕ) : ZMod n).val = c.s (q i) := by rw [ZMod.val_natCast]; exact Nat.mod_eq_of_lt (by omega)
  show c.idx ((c.s (q i) : ℕ) : ZMod n).val = q i
  rw [h3]
  exact c.idx_eq (by omega) le_rfl (by omega)

theorem nbC_card (q : Fin 3 → Fin K) (S : Finset (Fin 3 → Fin K)) (hS : ∀ q' ∈ S, q' = q ∨ nbC K q q') : S.card ≤ 27 := by
  have h1 : S ⊆ Fintype.piFinset fun i => univ.filter fun j : Fin K => nr1 K (q i) j := by
    intro q' hq'
    rw [Fintype.mem_piFinset]
    intro i
    refine mem_filter.2 ⟨mem_univ _, (eq_or_nbC q q').1 ?_ i⟩
    rcases hS q' hq' with h | h
    · exact Or.inl h.symm
    · exact Or.inr h
  refine (card_le_card h1).trans ?_
  rw [Fintype.card_piFinset, Fin.prod_univ_three]
  have h2 := nr1_card (q 0)
  have h3 := nr1_card (q 1)
  have h4 := nr1_card (q 2)
  calc _ ≤ 3 * 3 * 3 := Nat.mul_le_mul (Nat.mul_le_mul h2 h3) h4
    _ = 27 := rfl

end three

theorem pvC_blk {m ρ K : ℕ} [NeZero m] (c : Cut (5 * m) ρ K) (x x' : Si (5 * m)) (h : bl x = bl x') : pvC c x = pvC c x' := by
  refine funext fun i => Fin.ext ?_
  show c.idx (x i).val = c.idx (x' i).val
  have h1 : (((x i).val / 5 : ℕ) : ZMod m) = (((x' i).val / 5 : ℕ) : ZMod m) := congrFun h i
  have h2 := ZMod.val_lt (x i)
  have h3 := ZMod.val_lt (x' i)
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
  have h4 := c.idx_lo (x' i).val
  have h5 := c.idx_hi h3
  obtain ⟨k, hk⟩ := c.dv (c.idx (x' i).val)
  obtain ⟨l, hl⟩ := c.dv (c.idx (x' i).val + 1)
  exact c.idx_eq h2 (by omega) (by omega)

theorem diam_le {M : ℕ} [NeZero M] (h D κ : ℕ) (hκ : D / 5 ^ h + 2 ≤ κ) (x x' : Si (side M h)) (hx : dT x x' ≤ D) : dT (up M h x) (up M h x') ≤ κ := by
  by_contra hn
  have h1 := dT_unit h x x'
  have h2 : 5 ^ h * (D / 5 ^ h + 2) ≤ 5 ^ h * dT (up M h x) (up M h x') := Nat.mul_le_mul_left _ (by omega)
  have h3 : D < 5 ^ h * (D / 5 ^ h + 1) := Nat.lt_mul_div_succ D (by positivity)
  rw [Nat.mul_add] at h2 h3
  omega

end GeP

open GeP in
theorem pavEx : PavEx := by
  intro M h ρ κ _ hM hρ h0 h1 h2 h3
  obtain ⟨K, hK, ⟨c⟩⟩ := cut_ex (hM.trans (dvd_side M (h + 1))) hρ h0 h1 h2
  have h4 : ∀ x x' : Si (side M (h + 1)), (pvC c x = pvC c x' ∨ nbC K (pvC c x) (pvC c x')) → NewLeanP5.dT x x' ≤ 2 * (ρ + 25) := pvC_near c
  refine ⟨{ Q := Fin 3 → Fin K
            fQ := inferInstance
            pav := pvC (n := side M (h + 1)) c
            surj := pvC_surj c h0
            nb := nbC K
            nb_symm := fun q q' hq => ⟨hq.1.symm, fun i => nr1_symm (hq.2 i)⟩
            blk := pvC_blk (m := side M h) c
            near := fun x x' hx => pvC_far c (by omega) x x' (hx.trans h0)
            diam := fun x x' hx => diam_le (h + 1) _ κ h3 x x' (h4 x x' hx) }, ⟨fun x x' hx => pvC_far c (by omega) x x' hx, h4, fun q => nbC_card q _ fun q' hq' => ((@Finset.mem_filter _ _ (_) _ _).1 hq').2⟩⟩

namespace GeP

open NewLeanP5 (cd dT)

/-! ## E. the distances for good parameters -/

/-- the constants that these two claims need: `K ≥ 1`, `η = 1`. -/
theorem rlem_of [LamR] (C : ∀ (_A : RBase) (_K _cR : ℝ) {M κ : ℕ} [NeZero M] {g : Geom M κ} (_P : RPar g), Prop)
    (H : ∀ (A : RBase) (K cR : ℝ) (M κ : ℕ) [NeZero M] (g : Geom M κ) (P : RPar g), 1 ≤ K → P.Good A K cR 1 → C A K cR P) : RLem C := by
  intro δ Mc gM k _ _ _ _ _ _ _
  exact ⟨1, 1, 1, one_pos, le_rfl, le_rfl, one_pos, 1, one_pos, fun A _ _ _ _ _ _ κ₁ ε _ _ => ⟨1, 1, le_rfl, le_rfl, fun K hK => ⟨1, one_pos, fun cR _ _ => ⟨1, one_pos, fun M κ _ g P hP => H A K cR M κ g P hK hP⟩⟩⟩⟩

variable [LamR]
variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {A : RBase} {K cR : ℝ}

theorem LL_ge (hP : P.Good A K cR 1) {i : ℕ} (hi : i ≤ g.N) : 1 ≤ P.LL i := by simpa using hP.L_large i hi

theorem log_sqrt5 : Real.log (Real.sqrt 5) ≤ 1 := by
  have h1 : Real.sqrt 5 ≤ Real.exp 1 := by
    have h2 : Real.sqrt 5 ≤ 2.5 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have h3 := Real.exp_one_gt_d9
    linarith
  have h2 : 0 < Real.sqrt 5 := Real.sqrt_pos.2 (by norm_num)
  calc _ ≤ Real.log (Real.exp 1) := Real.log_le_log h2 h1
    _ = 1 := Real.log_exp 1

theorem LL_eq (hP : P.Good A K cR 1) (i : ℕ) : P.LL i = -Real.log P.p.e₀ - ((g.N - i : ℕ) : ℝ) * Real.log (Real.sqrt 5) := by
  have h2 : 0 < Real.sqrt 5 := Real.sqrt_pos.2 (by norm_num)
  unfold RPar.LL Par.eh
  rw [Real.log_mul hP.e_pos.ne' (pow_pos h2 _).ne', Real.log_pow]
  ring

theorem LL_le (hP : P.Good A K cR 1) {i : ℕ} (h1 : 1 ≤ i) (hi : i ≤ g.N) : P.LL i ≤ i * P.LL 1 := by
  have h2 := LL_ge hP (i := 1) (h1.trans hi)
  have h3 : P.LL i = P.LL 1 + ((i - 1 : ℕ) : ℝ) * Real.log (Real.sqrt 5) := by
    rw [LL_eq hP i, LL_eq hP 1, show g.N - 1 = (g.N - i) + (i - 1) by omega, Nat.cast_add]; ring
  have h4 : ((i - 1 : ℕ) : ℝ) = i - 1 := by rw [Nat.cast_sub h1, Nat.cast_one]
  have h5 : (1 : ℝ) ≤ i := by exact_mod_cast h1
  rw [h3, h4]
  nlinarith [log_sqrt5]

theorem rh_ge (hK : 1 ≤ K) (hP : P.Good A K cR 1) {i : ℕ} (h1 : 1 ≤ i) (hi : i ≤ g.N) : 25 ≤ P.rh i := by
  have h2 := hP.rh_low i h1 hi
  have h3 := LL_ge hP hi
  have h4 : (0 : ℝ) < P.rh i := lt_of_lt_of_le (mul_pos (by linarith) (by linarith)) h2
  exact Nat.le_of_dvd (by exact_mod_cast h4) (hP.rh_dvd i)

theorem rh_le (hK : 1 ≤ K) (hP : P.Good A K cR 1) {i : ℕ} (h1 : 1 ≤ i) (hi : i ≤ g.N) : P.rh i ≤ 2 * (i * g.r) := by
  have h2 := hP.rh_up i h1 hi
  have h3 := hP.rh_low 1 le_rfl (h1.trans hi)
  have h4 := LL_le hP h1 hi
  rw [hP.rh_zero.2]
  have h5 : (P.rh i : ℝ) ≤ 2 * (i * P.rh 1) := by
    calc (P.rh i : ℝ) ≤ 2 * K * P.LL i := h2
      _ ≤ 2 * K * (i * P.LL 1) := mul_le_mul_of_nonneg_left h4 (by linarith)
      _ = 2 * (i * (K * P.LL 1)) := by ring
      _ ≤ 2 * (i * P.rh 1) := by gcongr
  exact_mod_cast h5

theorem ro_le (hK : 1 ≤ K) (hP : P.Good A K cR 1) : ∀ h, h ≤ g.N → P.ro h + (h + 1) * g.r ≤ 5 ^ h * g.r := by
  intro h
  induction h with
  | zero => intro _; simp [RPar.ro]
  | succ h ih =>
    intro hh
    have h1 := ih (by omega)
    have h2 := rh_ge hK hP (Nat.succ_pos h) hh
    have h3 := rh_le hK hP (Nat.succ_pos h) hh
    have h4 := hP.s_eq h
    simp only [Nat.succ_eq_add_one] at h2 h3
    have h5 : 5 * (P.s h + 2) ≤ (h + 1) * g.r := by omega
    have h6 : (h + 1 + 1) * g.r = (h + 1) * g.r + g.r := by ring
    have h7 : (h + 1) * g.r = h * g.r + g.r := by ring
    rw [h6, pow_succ, show 5 ^ h * 5 * g.r = 5 * (5 ^ h * g.r) by ring]
    have h8 : P.ro (h + 1) = max (5 * (P.ro h + P.s h + 2)) (P.rh (h + 1) / 3) := rfl
    rw [h8]
    rcases max_cases (5 * (P.ro h + P.s h + 2)) (P.rh (h + 1) / 3) with ⟨h9, _⟩ | ⟨h9, _⟩ <;> rw [h9] <;> omega

/-- the range of a region together with one large cube is less than the enlargement `4 r` on the unit lattice. -/
theorem ro_rh (hK : 1 ≤ K) (hP : P.Good A K cR 1) {h : ℕ} (hh : h ≤ g.N) : P.ro h + P.rh h ≤ 4 * (5 ^ h * g.r) := by
  have h1 := ro_le hK hP h hh
  rcases Nat.eq_zero_or_pos h with rfl | h0
  · have h2 := hP.rh_zero
    rw [pow_zero] at h1 ⊢
    omega
  · have h2 := rh_le hK hP h0 hh
    have h7 : (h + 1) * g.r = h * g.r + g.r := by ring
    omega

end GeP

open GeP in
theorem geo1 [LamR] : Geo1 := by
  refine rlem_of _ ?_
  intro A K cR M κ _ g P hK hP h hh c _ q hq x hx z hz
  have h1 : up M h z ∈ c.RN g.N g.bx g.ρf := (mem_filter.1 hz).2
  have h2 : 4 * g.r < NewLeanP5.dT (up M h q) (up M h z) := by
    by_contra hn
    refine hq (mem_filter.2 ⟨mem_univ _, (SbP.mem_enl _ _ _).2 ⟨_, h1, ?_⟩⟩)
    rw [hP.ρw_eq]
    exact not_lt.1 hn
  have h3 := dT_unit h q z
  have h4 : 5 ^ h * (4 * g.r + 1) ≤ 5 ^ h * NewLeanP5.dT (up M h q) (up M h z) := Nat.mul_le_mul_left _ h2
  rw [show 5 ^ h * (4 * g.r + 1) = 4 * (5 ^ h * g.r) + 5 ^ h by ring] at h4
  have h5 := ro_rh hK hP hh
  have h6 := dT_tri q x z
  rw [GeP.dT_comm q x] at h6
  omega

open GeP in
theorem geo2 [LamR] : Geo2 := by
  refine rlem_of _ ?_
  intro A K cR M κ _ g P hK hP h hh σ hσ x hx
  obtain ⟨y, hy, hxy⟩ := hx
  have hp := hP.pav h hh
  have h1 := rh_ge hK hP (Nat.succ_pos h) hh
  simp only [Nat.succ_eq_add_one] at h1
  have h2 := hP.rh_mono h
  refine ⟨fun y' hy' hd => ?_, fun z hz hl => ?_⟩
  · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hd
    have h3 := far_lay hp hy (j := 1) (by norm_num) hz
    have h4 : NewLeanP5.dT (M := side M (h + 1)) z x ≤ 5 * NewLeanP5.dT (bl (n := side M h) z) (bl (n := side M h) x) + 4 := dT_up (n := side M h) _ _
    have h5 := dT_tri y x z
    rw [GeP.dT_comm y x, GeP.dT_comm x z] at h5
    omega
  · have h3 := far_lay hp hy (j := 2) (by norm_num) hl
    have h5 := dT_tri y x z
    rw [GeP.dT_comm y x, GeP.dT_comm x z] at h5
    omega

end

end PaperLean

#print axioms PaperLean.pavEx
#print axioms PaperLean.geoDist
#print axioms PaperLean.famUnion
#print axioms PaperLean.geo1
#print axioms PaperLean.geo2
