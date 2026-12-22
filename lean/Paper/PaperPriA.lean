import PaperThCG
import PaperDatProof
import PaperShpProof
import PaperGeoProof
import PaperFactProof
import PaperPinF

/-!
# Prices of the components (`PriceC`), part A: the sizes of the footprints
-/

set_option autoImplicit false

open Finset
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

namespace PrP

open NewLeanP5 (dT)
open DaP

variable {M κ : ℕ} [NeZero M] {g : Geom M κ}

/-- all sites of `S` are within `D` of `Z`. -/
def Nr {n : ℕ} (D : ℕ) (S Z : Finset (Si n)) : Prop := ∀ x ∈ S, ∃ z ∈ Z, dT x z ≤ D

/-- **one step down**: the sites under the cubes within 11 layers. -/
theorem Nr_sq {h j ρ D : ℕ} (hP : PavM (g.p h) ρ) (hj : j ≤ 11) {S Z : Finset (Si (side M (h + 1)))} (hS : Nr D S Z) {D' : ℕ} (hD : D + 24 * (ρ + 25) + 4 ≤ 5 * D') : Nr D' (sq g h j (cub g h S)) (Z.image (bl (n := side M h))) := by
  have key : ∀ i, ∀ x : Si (side M (h + 1)), (g.p h).pav x ∈ (G0 g h).dil i (cub g h S) → ∃ s ∈ S, dT x s ≤ (i + 1) * (2 * (ρ + 25)) := by
    intro i
    induction i with
    | zero =>
      intro x hx
      obtain ⟨s, hs, e⟩ := mem_cub.1 (show (g.p h).pav x ∈ cub g h S from hx)
      exact ⟨s, hs, by rw [zero_add, one_mul]; exact hP.near x s (Or.inl e.symm)⟩
    | succ i ih =>
      intro x hx
      obtain ⟨q', hq', hn⟩ := (ThP.mem_dil_succ _ _ _ _).1 hx
      obtain ⟨x', rfl⟩ := (g.p h).surj q'
      obtain ⟨s, hs, hp⟩ := ih x' hq'
      refine ⟨s, hs, ?_⟩
      have h1 : dT x x' ≤ 2 * (ρ + 25) := hP.near x x' (by
        rcases hn with e | e
        · exact Or.inl e
        · exact Or.inr ((g.p h).nb_symm _ _ e))
      calc dT x s ≤ dT x x' + dT x' s := MiP.dT_tri x x' s
        _ ≤ 2 * (ρ + 25) + (i + 1) * (2 * (ρ + 25)) := add_le_add h1 hp
        _ = _ := by ring
  intro y hy
  obtain ⟨x, hx, rfl⟩ := mem_sq.1 hy
  obtain ⟨s, hs, h1⟩ := key j x hx
  obtain ⟨z, hz, h2⟩ := hS s hs
  refine ⟨bl (n := side M h) z, mem_image_of_mem _ hz, ?_⟩
  have h3 := GeP.dT_down (n := side M h) x z
  have h4 : dT x z ≤ dT x s + dT s z := MiP.dT_tri x s z
  have h5 : (j + 1) * (2 * (ρ + 25)) ≤ 12 * (2 * (ρ + 25)) := Nat.mul_le_mul_right _ (by omega)
  have h6 : dT (bl (n := side M h) x) (bl (n := side M h) z) * 5 ≤ 5 * D' := by
    have : 5 * dT (bl (n := side M h) x) (bl (n := side M h) z) ≤ dT (M := side M (h + 1)) x z + 4 := h3
    omega
  omega

theorem Nr_mono {n D D' : ℕ} {S S' Z : Finset (Si n)} (h : Nr D S Z) (hS : S' ⊆ S) (hD : D ≤ D') : Nr D' S' Z := fun x hx => by
  obtain ⟨z, hz, h1⟩ := h x (hS hx)
  exact ⟨z, hz, h1.trans hD⟩

theorem Nr_union {n D : ℕ} {S S' Z : Finset (Si n)} (h : Nr D S Z) (h' : Nr D S' Z) : Nr D (S ∪ S') Z := fun x hx => (mem_union.1 hx).elim (h x) (h' x)

/-- a set near `Z` has at most `|Z| (2 D + 1)³` sites. -/
theorem Nr_card {n D : ℕ} [NeZero n] {S Z : Finset (Si n)} (h : Nr D S Z) : S.card ≤ Z.card * (2 * D + 1) ^ 3 := by
  have h1 : S ⊆ Z.biUnion fun z => univ.filter fun x => dT z x ≤ D := fun x hx => by
    obtain ⟨z, hz, h2⟩ := h x hx
    exact mem_biUnion.2 ⟨z, hz, mem_flt.2 ⟨mem_univ _, by rw [MiP.dT_comm]; exact h2⟩⟩
  refine (card_le_card h1).trans (card_biUnion_le.trans ?_)
  rw [← smul_eq_mul, ← sum_const]
  exact sum_le_sum fun z _ => (cubesD n).ball z D

/-- enlarging. -/
theorem Nr_enl {D : ℕ} {S Z : Finset (Si M)} (h : Nr D S Z) (j : ℕ) : Nr (D + j) (enl S j) Z := fun x hx => by
  obtain ⟨y, hy, h1⟩ := (SbP.mem_enl _ _ _).1 hx
  obtain ⟨z, hz, h2⟩ := h y hy
  exact ⟨z, hz, (MiP.dT_tri x y z).trans (by omega)⟩

/-- one site of an element. -/
def eSit {h : ℕ} : El (side M h) → Si (side M (h + 1))
  | Sum.inl x => x
  | Sum.inr (Sum.inl y) => pt (n := side M h) y (fun _ => 0)
  | Sum.inr (Sum.inr (Sum.inl b)) => b.1
  | Sum.inr (Sum.inr (Sum.inr q)) => q.1

/-- the sites of an element are close to it. -/
theorem Nr_ste {h : ℕ} (e : El (side M h)) : Nr 4 (steH (M := M) e) {eSit e} := by
  have hs : ∀ x : Si (side M (h + 1)), dT x x ≤ 4 := fun x => by rw [MiP.dT_self]; norm_num
  have h1 : ∀ (x : Si (side M (h + 1))) μ, dT (x + ev _ μ) x ≤ 1 := fun x μ => by rw [MiP.dT_comm]; exact MiP.dT_ev1 x μ
  rcases e with x | y | b | q
  · exact fun x' hx' => ⟨x, mem_singleton_self _, by rw [mem_singleton.1 hx']; exact hs x⟩
  · refine fun x' hx' => ⟨_, mem_singleton_self _, ?_⟩
    exact AdS.dT_blk (h := h) ((mem_flt.1 hx').2.trans (AvP.bl_pt _ _).symm)
  · refine fun x' hx' => ⟨b.1, mem_singleton_self _, ?_⟩
    rcases mem_insert.1 hx' with rfl | hx'
    · exact hs _
    · rw [mem_singleton.1 hx']; exact (h1 _ _).trans (by norm_num)
  · refine fun x' hx' => ⟨q.1, mem_singleton_self _, ?_⟩
    rcases mem_insert.1 hx' with rfl | hx'
    · exact hs _
    rcases mem_insert.1 hx' with rfl | hx'
    · exact (h1 _ _).trans (by norm_num)
    rcases mem_insert.1 hx' with rfl | hx'
    · exact (h1 _ _).trans (by norm_num)
    · rw [mem_singleton.1 hx']
      exact (MiP.dT_tri _ (q.1 + ev _ q.2.1.1) _).trans ((add_le_add (h1 _ _) (h1 _ _)).trans (by norm_num))

/-! ## the footprints of the data -/

section Foot

variable [LamR]
variable {P : RPar g} {A : RBase} {K cR η : ℝ}

/-- the numbers that are used here. -/
structure Rn (P : RPar g) : Prop where
  pav : ∀ h, h < g.N → PavM (g.p h) (P.rh (h + 1))
  big : ∀ h, 100 ≤ P.rh h
  rat : ∀ h, 1 ≤ h → h + 1 ≤ g.N → P.rh (h + 1) ≤ 4 * P.rh h

/-- the radius at the height `h`. -/
def Rd (P : RPar g) (h : ℕ) : ℕ := 60 * P.rh (h + 1)

/-- one step for the radii. -/
theorem Rd_step (H : Rn P) {h : ℕ} (hh : h + 1 < g.N) : Rd P (h + 1) + 24 * (P.rh (h + 1) + 25) + 4 ≤ 5 * Rd P h := by
  unfold Rd
  have h1 := H.rat (h + 1) (by omega) (by omega)
  have h2 := H.big (h + 1)
  have h3 : P.rh (h + 1 + 1) ≤ 4 * P.rh (h + 1) := h1
  omega

theorem Rd_first (H : Rn P) (h : ℕ) : 4 + 24 * (P.rh (h + 1) + 25) + 4 ≤ 5 * Rd P h := by
  unfold Rd
  have h2 := H.big (h + 1)
  omega

/-- the site of a datum of a step. -/
def tSit (g : Geom M κ) (h : ℕ) (t : StD g h) : Si (side M (h + 1)) := match (show El (side M h) ⊕ El (side M h) ⊕ (g.p h).Q from t) with
  | Sum.inl e => eSit e
  | Sum.inr (Sum.inl e) => eSit e
  | Sum.inr (Sum.inr q) => Classical.choose ((g.p h).surj q)

theorem bth_nr (H : Rn P) {h : ℕ} (hh : h < g.N) (t : StD g h) : Nr (Rd P h) (bth g h t) {bl (n := side M h) (tSit g h t)} := by
  have hi : ∀ x : Si (side M (h + 1)), ({x} : Finset (Si (side M (h + 1)))).image (bl (n := side M h)) = {bl (n := side M h) x} := fun x => image_singleton _ _
  rcases std_cases t with ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨q, rfl⟩
  · rw [bth_V, ← hi]
    exact Nr_sq (H.pav h hh) le_rfl (Nr_ste e) (Rd_first H h)
  · rw [bth_L, ← hi]
    exact Nr_sq (H.pav h hh) (by norm_num) (Nr_ste e) (Rd_first H h)
  · have hx : (g.p h).pav (tSit g h (tD q)) = q := Classical.choose_spec ((g.p h).surj q)
    have h2 : ({q} : Finset (g.p h).Q) = cub g h {tSit g h (tD q)} := ((image_singleton _ _).trans (congrArg _ hx)).symm
    have h3 : Nr 4 ({tSit g h (tD q)} : Finset (Si (side M (h + 1)))) {tSit g h (tD q)} := fun x' hx' => ⟨_, mem_singleton_self _, by rw [mem_singleton.1 hx', MiP.dT_self]; exact Nat.zero_le _⟩
    rw [bth_D, h2, ← hi]
    exact Nr_sq (H.pav h hh) (by norm_num) h3 (Rd_first H h)

/-- **the footprint of a datum of the step `b`** at the height `b - m`: near the site under its element. -/
theorem fT_nr (H : Rn P) (b : Fin g.N) (t : StD g b) (x : Si (side M ((b : ℕ) + 1))) (hx : Nr (Rd P b) (bth g b t) {bl (n := side M b) x}) :
    ∀ m, m ≤ (b : ℕ) → ∃ c : Si (side M ((b : ℕ) - m)), up M ((b : ℕ) - m) c = up M ((b : ℕ) + 1) x ∧ Nr (Rd P ((b : ℕ) - m)) (fT (dS b t) (g.N - ((b : ℕ) - m)) ((b : ℕ) - m)) {c} := by
  intro m
  induction m with
  | zero =>
    intro _
    refine ⟨bl (n := side M b) x, rfl, ?_⟩
    have e : g.N - ((b : ℕ) - 0) = (g.N - ((b : ℕ) - 0) - 1) + 1 := by have := b.2; omega
    rw [e]
    show Nr _ (fT (dS b t) _ (b : ℕ)) _
    rw [fT_at]
    exact hx
  | succ m ih =>
    intro hm
    obtain ⟨c, h1, h2⟩ := ih (by omega)
    obtain ⟨k, hk⟩ : ∃ k, (b : ℕ) - m = k + 1 := ⟨(b : ℕ) - m - 1, by omega⟩
    have hk' : (b : ℕ) - (m + 1) = k := by omega
    rw [hk'] at *
    revert c h2 h1
    rw [hk]
    intro c h1 h2
    refine ⟨bl (n := side M k) c, h1, ?_⟩
    have hb := b.2
    have e : g.N - k = (g.N - (k + 1)) + 1 := by omega
    rw [e, fT_up _ _ _ (fun b' t' he => by have h3 := dS_inj he; omega)]
    have h3 : ({c} : Finset (Si (side M (k + 1)))).image (bl (n := side M k)) = {bl (n := side M k) c} := image_singleton _ _
    rw [← h3]
    exact Nr_sq (H.pav k (by omega)) le_rfl h2 (Rd_step H (by omega))

/-- **the footprint of a box** at the height `N - m`: near the sites over the cubes that it meets. -/
theorem fT_nr_box (H : Rn P) (i : Fin 2) (T : Finset (Si M)) (hT : ∀ x ∈ g.bx i g.N, up M g.N x ∈ T) :
    ∀ m, m ≤ g.N → Nr (Rd P (g.N - m)) (fT (dB g i) m (g.N - m)) (univ.filter fun y : Si (side M (g.N - m)) => up M (g.N - m) y ∈ T) := by
  intro m
  induction m with
  | zero =>
    intro _ x hx
    refine ⟨x, mem_flt.2 ⟨mem_univ _, ?_⟩, by rw [MiP.dT_self]; exact Nat.zero_le _⟩
    exact hT x hx
  | succ m ih =>
    intro hm
    have h2 := ih (by omega)
    obtain ⟨k, hk⟩ : ∃ k, g.N - m = k + 1 := ⟨g.N - m - 1, by omega⟩
    have hk' : g.N - (m + 1) = k := by omega
    rw [hk']
    rw [hk] at h2
    rw [fT_up _ _ _ (fun b' t' he => by cases he)]
    have h4 : (univ.filter fun y : Si (side M (k + 1)) => up M (k + 1) y ∈ T).image (bl (n := side M k)) ⊆ univ.filter fun y : Si (side M k) => up M k y ∈ T := fun y hy => by
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
      exact mem_flt.2 ⟨mem_univ _, (mem_flt.1 hx).2⟩
    have h5 : Nr (Rd P k) (sq g k 11 (cub g k (fT (dB g i) m (k + 1)))) ((univ.filter fun y : Si (side M (k + 1)) => up M (k + 1) y ∈ T).image (bl (n := side M k))) := by
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · subst h0
        have hbx : Nr 0 (fT (dB g i) 0 (k + 1)) (univ.filter fun y : Si (side M (k + 1)) => up M (k + 1) y ∈ T) := by
          have e : g.N = k + 1 := by omega
          have h6 : ∀ (N : ℕ), g.N = N → ∀ x ∈ fT (dB g i) 0 N, up M N x ∈ T := fun N hN x hx => by subst hN; exact hT x hx
          exact fun x hx => ⟨x, mem_flt.2 ⟨mem_univ _, h6 (k + 1) e x hx⟩, by rw [MiP.dT_self]⟩
        exact Nr_sq (H.pav k (by omega)) le_rfl hbx (le_trans (by omega) (Rd_first H k))
      · exact Nr_sq (H.pav k (by omega)) le_rfl h2 (Rd_step H (by omega))
    exact fun y hy => by
      obtain ⟨z, hz, h6⟩ := h5 y hy
      exact ⟨z, h4 hz, h6⟩

/-! ## counting -/

/-- a block has 125 sites. -/
theorem card_blk {n : ℕ} [NeZero n] (S : Finset (Si n)) : (univ.filter fun x : Si (5 * n) => bl x ∈ S).card = 125 * S.card := by
  have h1 : ∀ y ∈ S, (univ.filter fun x : Si (5 * n) => bl x = y).card = 125 := fun y _ => by
    have h2 : (univ.filter fun x : Si (5 * n) => bl x = y).card = (univ : Finset Offs).card := by
      refine Finset.card_nbij' (fun x => off x) (fun t => pt y t) (fun _ _ => mem_univ _) (fun t _ => ?_) (fun x hx => ?_) (fun t _ => AvP.off_pt y t)
      · exact mem_coe.2 (mem_flt.2 ⟨mem_univ _, AvP.bl_pt _ _⟩)
      · rw [← (mem_flt.1 (mem_coe.1 hx)).2]; exact AvP.pt_bl_off x
    rw [h2]; simp
  have h3 : (univ.filter fun x : Si (5 * n) => bl x ∈ S) = S.biUnion fun y => univ.filter fun x : Si (5 * n) => bl x = y := by
    ext x; simp
  rw [h3, card_biUnion fun y _ y' _ hn => disjoint_left.2 fun x hx hx' => hn ((mem_flt.1 hx).2.symm.trans (mem_flt.1 hx').2), sum_congr rfl h1, sum_const, smul_eq_mul, mul_comm]

/-- the sites over a set of unit cubes. -/
theorem card_up (T : Finset (Si M)) : ∀ h, (univ.filter fun y : Si (side M h) => up M h y ∈ T).card = 125 ^ h * T.card := by
  intro h
  induction h with
  | zero =>
    rw [pow_zero, one_mul]
    exact congrArg card (by ext x; exact mem_flt.trans (and_iff_right (mem_univ _)))
  | succ h ih =>
    have h1 : (univ.filter fun y : Si (side M (h + 1)) => up M (h + 1) y ∈ T) = univ.filter fun x : Si (5 * side M h) => bl x ∈ univ.filter fun y : Si (side M h) => up M h y ∈ T := by
      ext x
      exact mem_flt.trans ⟨fun h' => mem_flt.2 ⟨mem_univ _, mem_flt.2 ⟨mem_univ _, h'.2⟩⟩, fun h' => ⟨mem_univ _, (mem_flt.1 (mem_flt.1 h').2).2⟩⟩
    refine (congrArg card h1).trans ((card_blk (n := side M h) _).trans ?_)
    rw [ih, pow_succ]
    ring

/-- the kind of a datum of a step. -/
abbrev Kd : Type := (Bool × (Unit ⊕ Unit ⊕ Fin 3 ⊕ {p : Fin 3 × Fin 3 // p.1 < p.2})) ⊕ Unit
def eK {n : ℕ} : El n → Unit ⊕ Unit ⊕ Fin 3 ⊕ {p : Fin 3 × Fin 3 // p.1 < p.2}
  | Sum.inl _ => Sum.inl ()
  | Sum.inr (Sum.inl _) => Sum.inr (Sum.inl ())
  | Sum.inr (Sum.inr (Sum.inl b)) => Sum.inr (Sum.inr (Sum.inl b.2))
  | Sum.inr (Sum.inr (Sum.inr q)) => Sum.inr (Sum.inr (Sum.inr q.2))

theorem el_inj {h : ℕ} {e e' : El (side M h)} (h1 : eSit e = eSit e') (h2 : eK e = eK e') : e = e' := by
  rcases e with x | y | b | q <;> rcases e' with x' | y' | b' | q' <;> first | (exfalso; simp [eK] at h2; done) | skip
  · exact congrArg _ h1
  · have h3 : y = y' := by
      have h4 := congrArg (bl (n := side M h)) h1
      exact (AvP.bl_pt (n := side M h) y _).symm.trans (h4.trans (AvP.bl_pt (n := side M h) y' _))
    rw [h3]
  · have h3 : b = b' := Prod.ext h1 (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj h2)))
    rw [h3]
  · have h3 : q = q' := Prod.ext h1 (Sum.inr.inj (Sum.inr.inj (Sum.inr.inj h2)))
    rw [h3]

def tK (g : Geom M κ) (h : ℕ) (t : StD g h) : Kd := match (show El (side M h) ⊕ El (side M h) ⊕ (g.p h).Q from t) with
  | Sum.inl e => Sum.inl (true, eK e)
  | Sum.inr (Sum.inl e) => Sum.inl (false, eK e)
  | Sum.inr (Sum.inr _) => Sum.inr ()

/-- a datum of a step is given by its site and its kind. -/
theorem t_inj (h : ℕ) : Function.Injective fun t : StD g h => (tSit g h t, tK g h t) := by
  intro t t' hh
  have h1 : tSit g h t = tSit g h t' := congrArg Prod.fst hh
  have h2 : tK g h t = tK g h t' := congrArg Prod.snd hh
  rcases std_cases t with ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨q, rfl⟩ <;> rcases std_cases t' with ⟨e', rfl⟩ | ⟨e', rfl⟩ | ⟨q', rfl⟩
  · rw [el_inj (e := e) (e' := e') h1 (congrArg Prod.snd (Sum.inl.inj h2))]
  · exact Bool.noConfusion (show true = false from congrArg Prod.fst (Sum.inl.inj h2))
  · cases h2
  · exact Bool.noConfusion (show false = true from congrArg Prod.fst (Sum.inl.inj h2))
  · rw [el_inj (e := e) (e' := e') h1 (congrArg Prod.snd (Sum.inl.inj h2))]
  · cases h2
  · cases h2
  · cases h2
  · have h3 : (g.p h).pav (tSit g h (tD q)) = q := Classical.choose_spec ((g.p h).surj q)
    have h4 : (g.p h).pav (tSit g h (tD q')) = q' := Classical.choose_spec ((g.p h).surj q')
    rw [← h3, ← h4, h1]

/-- the data of a step whose site lies over a set of cubes. -/
theorem card_t (h : ℕ) (B : Finset (Si M)) : (univ.filter fun t : StD g h => up M (h + 1) (tSit g h t) ∈ B).card ≤ 17 * (125 ^ (h + 1) * B.card) := by
  have h1 : (univ.filter fun t : StD g h => up M (h + 1) (tSit g h t) ∈ B).card ≤ ((univ.filter fun y : Si (side M (h + 1)) => up M (h + 1) y ∈ B) ×ˢ (univ : Finset Kd)).card :=
    card_le_card_of_injOn (fun t => (tSit g h t, tK g h t)) (fun t ht => mem_coe.2 (mem_product.2 ⟨mem_flt.2 ⟨mem_univ _, (mem_flt.1 (mem_coe.1 ht)).2⟩, mem_univ _⟩)) fun t _ t' _ hh => t_inj h hh
  refine h1.trans (le_of_eq ?_)
  rw [card_product, card_up, card_univ, show Fintype.card Kd = 17 by decide, mul_comm]

end Foot

end PrP

end

end PaperLean
