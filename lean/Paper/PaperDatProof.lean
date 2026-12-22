import PaperDatF
import PaperStrcProof
import PaperThreeProof

/-!
# The data of a component and their footprints: proof of `DatLaw`
-/

set_option autoImplicit false

open Finset
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

namespace DaP

/-! ## layers of cubes -/

section Dil

variable {E Q : Type} [Fintype E] [LinearOrder E] [Fintype Q]

theorem dil_nb (G G' : Geo E Q) (h : G.nb = G'.nb) (j : ℕ) (S : Finset Q) : G.dil j S = G'.dil j S := by
  induction j with
  | zero => rfl
  | succ j ih =>
    ext q
    rw [ThP.mem_dil_succ, ThP.mem_dil_succ, ih, h]

theorem dil_empty (G : Geo E Q) (j : ℕ) : G.dil j ∅ = ∅ := by
  induction j with
  | zero => rfl
  | succ j ih =>
    ext q
    rw [ThP.mem_dil_succ, ih]
    simp

theorem dil_biUnion {ι : Type} (G : Geo E Q) (j : ℕ) (I : Finset ι) (S : ι → Finset Q) : G.dil j (I.biUnion S) = I.biUnion fun i => G.dil j (S i) := by
  induction I using Finset.induction_on with
  | empty => rw [biUnion_empty, biUnion_empty, dil_empty]
  | @insert a I _ ih => rw [biUnion_insert, biUnion_insert, ThP.dil_union, ih]

end Dil

variable {M κ : ℕ} [NeZero M] (g : Geom M κ)

/-- the geometry of a step without older removed sites. -/
abbrev G0 (h : ℕ) : Geo (El (side M h)) (g.p h).Q := (g.p h).geo (∅ : Finset (Si (side M (h + 1))))

/-- the sites under the cubes within `j` layers of the cubes in `S`. -/
def sq (h j : ℕ) (S : Finset (g.p h).Q) : Finset (Si (side M h)) := (univ.filter fun x : Si (side M (h + 1)) => (g.p h).pav x ∈ (G0 g h).dil j S).image (bl (n := side M h))

theorem mem_flt {α : Type} {s : Finset α} {p : α → Prop} {_ : DecidablePred p} {a : α} : a ∈ s.filter p ↔ a ∈ s ∧ p a := Finset.mem_filter

variable {g}

theorem mem_sq {h j : ℕ} {S : Finset (g.p h).Q} {y : Si (side M h)} : y ∈ sq g h j S ↔ ∃ x : Si (side M (h + 1)), (g.p h).pav x ∈ (G0 g h).dil j S ∧ bl (n := side M h) x = y := by
  constructor
  · intro hy
    obtain ⟨x, hx, hxy⟩ := Finset.mem_image.1 hy
    exact ⟨x, (mem_flt.1 hx).2, hxy⟩
  · rintro ⟨x, hx, hxy⟩
    exact Finset.mem_image.2 ⟨x, mem_flt.2 ⟨mem_univ _, hx⟩, hxy⟩

theorem sq_empty (h j : ℕ) : sq g h j ∅ = ∅ := by
  ext y; rw [mem_sq, dil_empty]; simp

/-- the cubes that meet a set of sites. -/
def cub (g : Geom M κ) (h : ℕ) (S : Finset (Si (side M (h + 1)))) : Finset (g.p h).Q := S.image (g.p h).pav
theorem mem_cub {h : ℕ} {S : Finset (Si (side M (h + 1)))} {q : (g.p h).Q} : q ∈ cub g h S ↔ ∃ x ∈ S, (g.p h).pav x = q := Finset.mem_image
theorem cub_empty (h : ℕ) : cub g h ∅ = ∅ := Finset.image_empty _
theorem cub_biUnion {ι : Type} (h : ℕ) (I : Finset ι) (S : ι → Finset (Si (side M (h + 1)))) : cub g h (I.biUnion S) = I.biUnion fun i => cub g h (S i) := by
  ext q
  rw [mem_cub]
  simp only [mem_biUnion, mem_cub]
  constructor
  · rintro ⟨x, ⟨i, hi, hx⟩, hq⟩; exact ⟨i, hi, x, hx, hq⟩
  · rintro ⟨i, hi, x, hx, hq⟩; exact ⟨x, ⟨i, hi, hx⟩, hq⟩

/-- the three kinds of data. -/
def dS (b : Fin g.N) (t : StD g b) : Dat g := Sum.inl ⟨b, t⟩
def dL (g : Geom M κ) (u : NewLeanP5.A0Var M) : Dat g := Sum.inr (Sum.inl u)
def dB (g : Geom M κ) (i : Fin 2) : Dat g := Sum.inr (Sum.inr i)
def tV {h : ℕ} (e : El (side M h)) : StD g h := Sum.inl e
def tL {h : ℕ} (e : El (side M h)) : StD g h := Sum.inr (Sum.inl e)
def tD {h : ℕ} (q : (g.p h).Q) : StD g h := Sum.inr (Sum.inr q)

theorem dat_cases (d : Dat g) : (∃ b t, d = dS b t) ∨ (∃ u, d = dL g u) ∨ ∃ i, d = dB g i := by
  rcases d with ⟨b, t⟩ | u | i
  · exact Or.inl ⟨b, t, rfl⟩
  · exact Or.inr (Or.inl ⟨u, rfl⟩)
  · exact Or.inr (Or.inr ⟨i, rfl⟩)
theorem std_cases {h : ℕ} (t : StD g h) : (∃ e, t = tV e) ∨ (∃ e, t = tL e) ∨ ∃ q, t = tD q := by
  rcases t with e | e | q
  · exact Or.inl ⟨e, rfl⟩
  · exact Or.inr (Or.inl ⟨e, rfl⟩)
  · exact Or.inr (Or.inr ⟨q, rfl⟩)
theorem dS_inj {b b' : Fin g.N} {t : StD g b} {t' : StD g b'} (h : dS b t = dS b' t') : (b : ℕ) = b' := by
  have h1 : (⟨b, t⟩ : Σ h : Fin g.N, StD g h) = ⟨b', t'⟩ := Sum.inl.inj h
  exact congrArg (fun q : (Σ h : Fin g.N, StD g h) => (q.1 : ℕ)) h1

/-- the sites of an element, as sites of the height `h+1`. -/
def steH {h : ℕ} (e : El (side M h)) : Finset (Si (side M (h + 1))) := ste e

/-- the footprint of a datum at the step where it is born. -/
def bth (g : Geom M κ) (h : ℕ) (t : StD g h) : Finset (Si (side M h)) := match (show El (side M h) ⊕ El (side M h) ⊕ (g.p h).Q from t) with
  | Sum.inl e' => sq g h 11 (cub g h (steH e'))
  | Sum.inr (Sum.inl e') => sq g h 2 (cub g h (steH e'))
  | Sum.inr (Sum.inr q) => sq g h 2 {q}
theorem bth_V {h : ℕ} (e : El (side M h)) : bth g h (tV e) = sq g h 11 (cub g h (steH e)) := rfl
theorem bth_L {h : ℕ} (e : El (side M h)) : bth g h (tL e) = sq g h 2 (cub g h (steH e)) := rfl
theorem bth_D {h : ℕ} (q : (g.p h).Q) : bth g h (tD q) = sq g h 2 {q} := rfl

/-- the footprint of a datum with the sites typed by the height. -/
def fT (d : Dat g) (n h : ℕ) : Finset (Si (side M h)) := ft g d n h

theorem fT_up (d : Dat g) (n h : ℕ) (hd : ∀ b t, d = dS b t → (b : ℕ) ≠ h) : fT d (n + 1) h = sq g h 11 (cub g h (fT d n (h + 1))) := by
  rcases d with ⟨b, t⟩ | u | i
  · have h1 := hd b t rfl
    show ftUp g h (ft g (Sum.inl ⟨b, t⟩) n (h + 1)) ∪ (if e : (b : ℕ) = h then _ else ∅) = ftUp g h (ft g (Sum.inl ⟨b, t⟩) n (h + 1))
    rw [dif_neg h1]; exact union_empty _
  · show ftUp g h (ft g (Sum.inr (Sum.inl u)) n (h + 1)) ∪ ∅ = ftUp g h (ft g (Sum.inr (Sum.inl u)) n (h + 1))
    exact union_empty _
  · show ftUp g h (ft g (Sum.inr (Sum.inr i)) n (h + 1)) ∪ ∅ = ftUp g h (ft g (Sum.inr (Sum.inr i)) n (h + 1))
    exact union_empty _

theorem fT_bth (b : Fin g.N) (t : StD g b) (n : ℕ) : fT (dS b t) (n + 1) b = sq g b 11 (cub g b (fT (dS b t) n (b + 1))) ∪ bth g (b : ℕ) t := by
  show ftUp g b (ft g (Sum.inl ⟨b, t⟩) n (b + 1)) ∪ (if e : (b : ℕ) = b then _ else ∅) = ftUp g b (ft g (Sum.inl ⟨b, t⟩) n (b + 1)) ∪ _
  rw [dif_pos rfl]
  congr 1
  rcases t with e | e | q <;> rfl

theorem fT_sub (d : Dat g) (n h : ℕ) : sq g h 11 (cub g h (fT d n (h + 1))) ⊆ fT d (n + 1) h := by
  rcases d with ⟨b, t⟩ | u | i <;> exact subset_union_left

theorem sq_none (h j : ℕ) : sq g h j (cub g h ∅) = ∅ := by rw [cub_empty, sq_empty]

/-- above its birth a datum of a step has no footprint. -/
theorem fT_above (b : Fin g.N) (t : StD g b) : ∀ n h, (b : ℕ) < h → fT (dS b t) n h = ∅ := by
  intro n
  induction n with
  | zero => intro h _; rfl
  | succ n ih =>
    intro h hh
    rw [fT_up (dS b t) n h (fun b' t' e => by have := dS_inj e; omega), ih (h + 1) (by omega), sq_none]

theorem fT_lab (u : NewLeanP5.A0Var M) : ∀ n h, fT (dL g u) n h = ∅ := by
  intro n
  induction n with
  | zero => intro h; rfl
  | succ n ih =>
    intro h
    rw [fT_up (dL g u) n h (fun b' t' e => absurd e (by intro h'; exact Sum.inr_ne_inl h')), ih (h + 1), sq_none]

theorem fT_at (b : Fin g.N) (t : StD g b) (n : ℕ) : fT (dS b t) (n + 1) b = bth g (b : ℕ) t := by
  rw [fT_bth, fT_above b t n _ (Nat.lt_succ_self _), sq_none, empty_union]

/-! ## the removed sets are the unions of the footprints -/

theorem mem_datV {s : Str g.p} {h : Fin g.N} {e : El (side M h)} : dS h (tV e) ∈ datS g s ↔ e ∈ (s.t h).1 := by
  unfold datS; exact ⟨fun h' => (mem_flt.1 h').2, fun h' => mem_flt.2 ⟨mem_univ _, h'⟩⟩
theorem mem_datL {s : Str g.p} {h : Fin g.N} {e : El (side M h)} : dS h (tL e) ∈ datS g s ↔ e ∈ (s.t h).2.1 := by
  unfold datS; exact ⟨fun h' => (mem_flt.1 h').2, fun h' => mem_flt.2 ⟨mem_univ _, h'⟩⟩
theorem mem_datD {s : Str g.p} {h : Fin g.N} {q : (g.p h).Q} : dS h (tD q) ∈ datS g s ↔ q ∈ (s.t h).2.2 := by
  unfold datS; exact ⟨fun h' => (mem_flt.1 h').2, fun h' => mem_flt.2 ⟨mem_univ _, h'⟩⟩
theorem mem_datF {s : Str g.p} {u : NewLeanP5.A0Var M} : dL g u ∈ datS g s ↔ u ∈ s.fl := by
  unfold datS; exact ⟨fun h' => (mem_flt.1 h').2, fun h' => mem_flt.2 ⟨mem_univ _, h'⟩⟩
theorem mem_datB {s : Str g.p} {i : Fin 2} : dB g i ∈ datS g s ↔ i ∈ s.mks := by
  unfold datS; exact ⟨fun h' => (mem_flt.1 h').2, fun h' => mem_flt.2 ⟨mem_univ _, h'⟩⟩

/-- one step of the removed set. -/
theorem mem_step {s : Str g.p} (hs : s.Valid g.N g.bx) {h : ℕ} (hh : h < g.N) (y : Si (side M h)) : y ∈ s.R g.N g.bx h ↔
    y ∈ sq g h 11 (cub g h (s.R g.N g.bx (h + 1))) ∨ (∃ e ∈ (s.t h).1, y ∈ sq g h 11 (cub g h (steH e))) ∨ (∃ e ∈ (s.t h).2.1, y ∈ sq g h 2 (cub g h (steH e))) ∨ ∃ q ∈ (s.t h).2.2, y ∈ sq g h 2 {q} := by
  have hE := (Geo.edge (El (side M h)) (g.p h).Q ((g.p h).geo (s.R g.N g.bx (h + 1))) ⟨fun _ => 0, fun _ _ => 0, fun _ _ => 0, fun _ => 0⟩ (s.t h) (hs.1 h hh)).2.2.2.2.2
  have hd : ∀ j S, ((g.p h).geo (s.R g.N g.bx (h + 1))).dil j S = (G0 g h).dil j S := fun j S => dil_nb ((g.p h).geo (s.R g.N g.bx (h + 1))) (G0 g h) rfl j S
  have h1 : ∀ q : (g.p h).Q, q ∈ ((g.p h).geo (s.R g.N g.bx (h + 1))).rem' (s.t h).1 (s.t h).2.1 (s.t h).2.2 ↔
      q ∈ (G0 g h).dil 11 (cub g h (s.R g.N g.bx (h + 1))) ∨ (∃ e ∈ (s.t h).1, q ∈ (G0 g h).dil 11 (cub g h (steH e))) ∨ (∃ e ∈ (s.t h).2.1, q ∈ (G0 g h).dil 2 (cub g h (steH e))) ∨ ∃ q' ∈ (s.t h).2.2, q ∈ (G0 g h).dil 2 {q'} := by
    intro q
    rw [hE, hd, hd, hd]
    have a1 : (G0 g h).dil 11 (((g.p h).geo (s.R g.N g.bx (h + 1))).AA (s.t h).1) = (G0 g h).dil 11 (cub g h (s.R g.N g.bx (h + 1))) ∪ (s.t h).1.biUnion fun e => (G0 g h).dil 11 (cub g h (steH e)) := by
      rw [← dil_biUnion]; exact ThP.dil_union _ _ _ _
    have a2 : (G0 g h).dil 2 (((g.p h).geo (s.R g.N g.bx (h + 1))).UU (s.t h).2.1) = (s.t h).2.1.biUnion fun e => (G0 g h).dil 2 (cub g h (steH e)) := by
      rw [← dil_biUnion]; rfl
    have a3 : (G0 g h).dil 2 (s.t h).2.2 = (s.t h).2.2.biUnion fun q' => (G0 g h).dil 2 {q'} := by
      rw [← dil_biUnion, biUnion_singleton_eq_self]
    rw [a1, a2, a3]
    simp only [mem_union, mem_biUnion]
    exact or_assoc.trans or_assoc
  rw [SbP.R_lt s g.N g.bx hh]
  refine (SbP.mem_nextR _ _ _ y).trans ?_
  constructor
  · rintro ⟨x, h2, h3⟩
    rcases (h1 _).1 h2 with h2 | ⟨e, he, h2⟩ | ⟨e, he, h2⟩ | ⟨q, hq, h2⟩
    · exact Or.inl (mem_sq.2 ⟨x, h2, h3⟩)
    · exact Or.inr (Or.inl ⟨e, he, mem_sq.2 ⟨x, h2, h3⟩⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨e, he, mem_sq.2 ⟨x, h2, h3⟩⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨q, hq, mem_sq.2 ⟨x, h2, h3⟩⟩))
  · rintro (h2 | ⟨e, he, h2⟩ | ⟨e, he, h2⟩ | ⟨q, hq, h2⟩) <;> obtain ⟨x, h2, h3⟩ := mem_sq.1 h2
    · exact ⟨x, (h1 _).2 (Or.inl h2), h3⟩
    · exact ⟨x, (h1 _).2 (Or.inr (Or.inl ⟨e, he, h2⟩)), h3⟩
    · exact ⟨x, (h1 _).2 (Or.inr (Or.inr (Or.inl ⟨e, he, h2⟩))), h3⟩
    · exact ⟨x, (h1 _).2 (Or.inr (Or.inr (Or.inr ⟨q, hq, h2⟩))), h3⟩

theorem mem_sq_biUnion {ι : Type} {h j : ℕ} (I : Finset ι) (S : ι → Finset (Si (side M (h + 1)))) (y : Si (side M h)) :
    y ∈ sq g h j (cub g h (I.biUnion S)) ↔ ∃ i ∈ I, y ∈ sq g h j (cub g h (S i)) := by
  rw [mem_sq, cub_biUnion, dil_biUnion]
  simp only [mem_biUnion, mem_sq]
  constructor
  · rintro ⟨x, ⟨i, hi, h1⟩, h2⟩; exact ⟨i, hi, x, h1, h2⟩
  · rintro ⟨i, hi, x, h1, h2⟩; exact ⟨x, ⟨i, hi, h1⟩, h2⟩

/-- **the removed sets are the unions of the footprints.** -/
theorem R_eq {s : Str g.p} (hs : s.Valid g.N g.bx) : ∀ n h, h + n = g.N → s.R g.N g.bx h = (datS g s).biUnion fun d => fT d n h := by
  intro n
  induction n with
  | zero =>
    intro h hn
    have e : h = g.N := by omega
    subst e
    rw [SbP.R_top]
    ext y
    simp only [mem_biUnion]
    constructor
    · rintro ⟨i, hi, hy⟩; exact ⟨dB g i, mem_datB.2 hi, hy⟩
    · rintro ⟨d, hd, hy⟩
      rcases dat_cases d with ⟨b, t, rfl⟩ | ⟨u, rfl⟩ | ⟨i, rfl⟩
      · exact absurd hy (notMem_empty _)
      · exact absurd hy (notMem_empty _)
      · exact ⟨i, mem_datB.1 hd, hy⟩
  | succ n ih =>
    intro h hn
    have hh : h < g.N := by omega
    have h1 := ih (h + 1) (by omega)
    ext y
    rw [mem_step hs hh, h1, mem_sq_biUnion, mem_biUnion]
    constructor
    · rintro (⟨d, hd, hy⟩ | ⟨e, he, hy⟩ | ⟨e, he, hy⟩ | ⟨q, hq, hy⟩)
      · exact ⟨d, hd, fT_sub d n h hy⟩
      · refine ⟨dS ⟨h, hh⟩ (tV e), mem_datV.2 he, ?_⟩
        exact (fT_at (g := g) ⟨h, hh⟩ (tV e) n) ▸ hy
      · refine ⟨dS ⟨h, hh⟩ (tL e), mem_datL.2 he, ?_⟩
        exact (fT_at (g := g) ⟨h, hh⟩ (tL e) n) ▸ hy
      · refine ⟨dS ⟨h, hh⟩ (tD q), mem_datD.2 hq, ?_⟩
        exact (fT_at (g := g) ⟨h, hh⟩ (tD q) n) ▸ hy
    · rintro ⟨d, hd, hy⟩
      by_cases hb : ∀ b t, d = dS b t → (b : ℕ) ≠ h
      · rw [fT_up d n h hb] at hy
        exact Or.inl ⟨d, hd, hy⟩
      · push Not at hb
        obtain ⟨b, t, rfl, rfl⟩ := hb
        rw [fT_at b t n] at hy
        rcases std_cases t with ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨q, rfl⟩
        · exact Or.inr (Or.inl ⟨e, mem_datV.1 hd, hy⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨e, mem_datL.1 hd, hy⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨q, mem_datD.1 hd, hy⟩))

/-- the footprint on the unit lattice, before the enlargement. -/
def f0 (d : Dat g) : Finset (Si M) := fT d g.N 0

theorem footD_step (b : Fin g.N) (t : StD g b) : footD g (dS b t) = enl (f0 (dS b t)) g.ρw := congrArg (fun S : Finset (Si M) => enl S g.ρw) (union_empty _)
theorem footD_box (i : Fin 2) : footD g (dB g i) = enl (f0 (dB g i)) g.ρw := congrArg (fun S : Finset (Si M) => enl S g.ρw) (union_empty _)
theorem footD_lab (u : NewLeanP5.A0Var M) : footD g (dL g u) = enl (enl {NewLeanP5.own u} g.ρf) g.ρw := by
  have h1 : (f0 (dL g u) : Finset (Si M)) = ∅ := fT_lab u g.N 0
  show enl ((f0 (dL g u) : Finset (Si M)) ∪ enl {NewLeanP5.own u} g.ρf) g.ρw = _
  rw [h1, empty_union]

theorem WW_eq {s : Str g.p} (hs : s.Valid g.N g.bx) : s.WW g = (datS g s).biUnion (footD g) := by
  have h1 : ∀ y : Si M, y ∈ (s.R g.N g.bx 0 : Finset (Si M)) ↔ ∃ d ∈ datS g s, y ∈ (f0 d : Finset (Si M)) := fun y => by
    have h2 := R_eq hs g.N 0 (by omega)
    constructor
    · intro hy; exact mem_biUnion.1 (h2 ▸ hy)
    · intro hy; exact h2 ▸ (mem_biUnion (t := fun d => fT d g.N 0)).2 hy
  ext z
  constructor
  · intro hz
    obtain ⟨y, hy, hzy⟩ := (SbP.mem_enl _ _ _).1 hz
    rcases mem_union.1 hy with hy | hy
    · obtain ⟨d, hd, hy⟩ := (h1 y).1 hy
      refine mem_biUnion.2 ⟨d, hd, ?_⟩
      rcases dat_cases d with ⟨b, t, rfl⟩ | ⟨u, rfl⟩ | ⟨i, rfl⟩
      · rw [footD_step]; exact (SbP.mem_enl _ _ _).2 ⟨y, hy, hzy⟩
      · have h3 : (f0 (dL g u) : Finset (Si M)) = ∅ := fT_lab u g.N 0
        rw [h3] at hy
        exact absurd hy (notMem_empty _)
      · rw [footD_box]; exact (SbP.mem_enl _ _ _).2 ⟨y, hy, hzy⟩
    · obtain ⟨v, hv, hyv⟩ := (SbP.mem_enl _ _ _).1 hy
      obtain ⟨u, hu, rfl⟩ := mem_image.1 hv
      refine mem_biUnion.2 ⟨dL g u, mem_datF.2 hu, ?_⟩
      rw [footD_lab]
      exact (SbP.mem_enl _ _ _).2 ⟨y, (SbP.mem_enl _ _ _).2 ⟨_, mem_singleton_self _, hyv⟩, hzy⟩
  · intro hz
    obtain ⟨d, hd, hz⟩ := mem_biUnion.1 hz
    refine (SbP.mem_enl _ _ _).2 ?_
    rcases dat_cases d with ⟨b, t, rfl⟩ | ⟨u, rfl⟩ | ⟨i, rfl⟩
    · rw [footD_step] at hz
      obtain ⟨y, hy, h2⟩ := (SbP.mem_enl _ _ _).1 hz
      exact ⟨y, mem_union_left _ ((h1 y).2 ⟨_, hd, hy⟩), h2⟩
    · rw [footD_lab] at hz
      obtain ⟨y, hy, h2⟩ := (SbP.mem_enl _ _ _).1 hz
      obtain ⟨v, hv, h3⟩ := (SbP.mem_enl _ _ _).1 hy
      rw [mem_singleton] at hv
      subst hv
      exact ⟨y, mem_union_right _ ((SbP.mem_enl _ _ _).2 ⟨_, mem_image_of_mem _ (mem_datF.1 hd), h3⟩), h2⟩
    · rw [footD_box] at hz
      obtain ⟨y, hy, h2⟩ := (SbP.mem_enl _ _ _).1 hz
      exact ⟨y, mem_union_left _ ((h1 y).2 ⟨_, hd, hy⟩), h2⟩

/-! ## footprints are connected -/

/-- the image of a set of sites on the unit lattice is connected in steps of length `≤ r`. -/
def Rc (g : Geom M κ) (h : ℕ) (S : Finset (Si (side M h))) : Prop := ∀ x ∈ S, ∀ y ∈ S, Relation.ReflTransGen (fun u v : Si (side M h) => u ∈ S ∧ v ∈ S ∧ NewLeanP5.dT (up M h u) (up M h v) ≤ g.r) x y

theorem rel_symm {h : ℕ} {S : Finset (Si (side M h))} {x y : Si (side M h)} (hp : Relation.ReflTransGen (fun u v : Si (side M h) => u ∈ S ∧ v ∈ S ∧ NewLeanP5.dT (up M h u) (up M h v) ≤ g.r) x y) :
    Relation.ReflTransGen (fun u v : Si (side M h) => u ∈ S ∧ v ∈ S ∧ NewLeanP5.dT (up M h u) (up M h v) ≤ g.r) y x := by
  induction hp with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ h3 ih => exact Relation.ReflTransGen.head ⟨h3.2.1, h3.1, by rw [SbP.dT_comm]; exact h3.2.2⟩ ih

theorem dil_mono' {h j j' : ℕ} (hj : j ≤ j') (S : Finset (g.p h).Q) : (G0 g h).dil j S ⊆ (G0 g h).dil j' S := ThP.dil_le _ hj S

/-- **going down one height**: the sites under the cubes within `j` layers of a connected set are connected. -/
theorem Rc_sq {h j : ℕ} {S : Finset (Si (side M (h + 1)))} (hS : Rc g (h + 1) S) : Rc g h (sq g h j (cub g h S)) := by
  let T : Finset (Si (side M (h + 1))) := univ.filter fun x => (g.p h).pav x ∈ (G0 g h).dil j (cub g h S)
  have hT : ∀ x, x ∈ T ↔ (g.p h).pav x ∈ (G0 g h).dil j (cub g h S) := fun x => ⟨fun h' => (mem_flt.1 h').2, fun h' => mem_flt.2 ⟨mem_univ _, h'⟩⟩
  have hST : ∀ x ∈ S, x ∈ T := fun x hx => (hT x).2 (ThP.sub_dil _ _ _ (mem_cub.2 ⟨x, hx, rfl⟩))
  -- every point of `T` is joined to a point of `S`
  have key : ∀ i, i ≤ j → ∀ x : Si (side M (h + 1)), (g.p h).pav x ∈ (G0 g h).dil i (cub g h S) → ∃ s ∈ S, Relation.ReflTransGen (fun u v : Si (side M (h + 1)) => u ∈ T ∧ v ∈ T ∧ NewLeanP5.dT (up M (h + 1) u) (up M (h + 1) v) ≤ g.r) x s := by
    intro i
    induction i with
    | zero =>
      intro _ x hx
      obtain ⟨s, hs, e⟩ := mem_cub.1 (show (g.p h).pav x ∈ cub g h S from hx)
      refine ⟨s, hs, Relation.ReflTransGen.single ⟨(hT x).2 (dil_mono' (Nat.zero_le _) _ hx), hST s hs, ?_⟩⟩
      exact ((g.p h).diam x s (Or.inl e.symm)).trans g.κ_le
    | succ i ih =>
      intro hi x hx
      obtain ⟨q', hq', hn⟩ := (ThP.mem_dil_succ _ _ _ _).1 hx
      obtain ⟨x', rfl⟩ := (g.p h).surj q'
      obtain ⟨s, hs, hp⟩ := ih (by omega) x' hq'
      refine ⟨s, hs, Relation.ReflTransGen.head ⟨(hT x).2 (dil_mono' hi _ hx), (hT x').2 (dil_mono' (by omega) _ hq'), ?_⟩ hp⟩
      refine ((g.p h).diam x x' ?_).trans g.κ_le
      rcases hn with e | e
      · exact Or.inl e
      · exact Or.inr ((g.p h).nb_symm _ _ e)
  have hRT : Rc g (h + 1) T := by
    intro x hx y hy
    obtain ⟨s, hs, h1⟩ := key j le_rfl x ((hT x).1 hx)
    obtain ⟨s', hs', h2⟩ := key j le_rfl y ((hT y).1 hy)
    refine h1.trans (Relation.ReflTransGen.trans ?_ (rel_symm h2))
    exact Relation.ReflTransGen.mono (r := fun u v : Si (side M (h + 1)) => u ∈ S ∧ v ∈ S ∧ NewLeanP5.dT (up M (h + 1) u) (up M (h + 1) v) ≤ g.r) (fun u v h' => ⟨hST u h'.1, hST v h'.2.1, h'.2.2⟩) s s' (hS s hs s' hs')
  -- the image under `bl`
  intro y₁ h1 y₂ h2
  obtain ⟨x₁, hx₁, rfl⟩ := mem_sq.1 h1
  obtain ⟨x₂, hx₂, rfl⟩ := mem_sq.1 h2
  exact Relation.ReflTransGen.lift (r := fun u v : Si (side M (h + 1)) => u ∈ T ∧ v ∈ T ∧ NewLeanP5.dT (up M (h + 1) u) (up M (h + 1) v) ≤ g.r) (bl (n := side M h))
    (fun u v h' => ⟨mem_sq.2 ⟨u, (hT u).1 h'.1, rfl⟩, mem_sq.2 ⟨v, (hT v).1 h'.2.1, rfl⟩, h'.2.2⟩) x₁ x₂ (hRT x₁ ((hT x₁).2 hx₁) x₂ ((hT x₂).2 hx₂))

theorem sq_ne {h j : ℕ} {S : Finset (g.p h).Q} (hS : S.Nonempty) : (sq g h j S).Nonempty := by
  obtain ⟨q, hq⟩ := hS
  obtain ⟨x, rfl⟩ := (g.p h).surj q
  exact ⟨_, mem_sq.2 ⟨x, ThP.sub_dil _ _ _ hq, rfl⟩⟩

theorem cub_ne {h : ℕ} {S : Finset (Si (side M (h + 1)))} (hS : S.Nonempty) : (cub g h S).Nonempty := by
  obtain ⟨x, hx⟩ := hS
  exact ⟨_, mem_cub.2 ⟨x, hx, rfl⟩⟩

theorem Rc_ste {h : ℕ} (e : El (side M h)) : Rc g (h + 1) (steH e) := by
  intro x hx y hy
  refine Relation.ReflTransGen.single ⟨hx, hy, ?_⟩
  refine ((g.p h).diam x y ?_).trans g.κ_le
  rcases ste_near e x y hx hy with h1 | h1
  · exact Or.inl ((g.p h).blk x y h1)
  · exact (g.p h).near x y h1

theorem bth_ok (h : ℕ) (t : StD g h) : (bth g h t).Nonempty ∧ Rc g h (bth g h t) := by
  rcases std_cases t with ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨q, rfl⟩
  · rw [bth_V]; exact ⟨sq_ne (cub_ne (ste_ne e)), Rc_sq (Rc_ste e)⟩
  · rw [bth_L]; exact ⟨sq_ne (cub_ne (ste_ne e)), Rc_sq (Rc_ste e)⟩
  · rw [bth_D]
    refine ⟨sq_ne (singleton_nonempty q), ?_⟩
    obtain ⟨x, rfl⟩ := (g.p h).surj q
    have h1 : ({(g.p h).pav x} : Finset (g.p h).Q) = cub g h {x} := by
      ext q
      rw [mem_singleton, mem_cub]
      constructor
      · intro e; exact ⟨x, mem_singleton_self x, e.symm⟩
      · rintro ⟨x', hx', e⟩
        have hx'' : x' = x := Finset.mem_singleton.1 hx'
        rw [← e, hx'']
    rw [h1]
    refine Rc_sq fun a ha b hb => ?_
    have ha' : a = x := Finset.mem_singleton.1 ha
    have hb' : b = x := Finset.mem_singleton.1 hb
    rw [ha', hb']
    exact Relation.ReflTransGen.refl

/-- the footprints of the data of a step, below their birth. -/
theorem fT_ok (b : Fin g.N) (t : StD g b) : ∀ m, m ≤ (b : ℕ) → (fT (dS b t) (g.N - ((b : ℕ) - m)) ((b : ℕ) - m)).Nonempty ∧ Rc g ((b : ℕ) - m) (fT (dS b t) (g.N - ((b : ℕ) - m)) ((b : ℕ) - m)) := by
  intro m
  induction m with
  | zero =>
    intro _
    have h1 : g.N - ((b : ℕ) - 0) = (g.N - (b : ℕ) - 1) + 1 := by have := b.2; omega
    rw [h1]
    show (fT (dS b t) ((g.N - (b : ℕ) - 1) + 1) (b : ℕ)).Nonempty ∧ Rc g (b : ℕ) (fT (dS b t) ((g.N - (b : ℕ) - 1) + 1) (b : ℕ))
    rw [fT_at]
    exact bth_ok _ t
  | succ m ih =>
    intro hm
    have h1 := ih (by omega)
    obtain ⟨h, hh⟩ : ∃ h, (b : ℕ) - m = h + 1 := ⟨(b : ℕ) - m - 1, by omega⟩
    have h2 : (b : ℕ) - (m + 1) = h := by omega
    rw [hh] at h1
    rw [h2]
    have h3 : g.N - h = (g.N - (h + 1)) + 1 := by have := b.2; omega
    rw [h3, fT_up (dS b t) _ h fun b' t' e => by have := dS_inj e; omega]
    exact ⟨sq_ne (cub_ne h1.1), Rc_sq h1.2⟩

theorem fT_box_ok (i : Fin 2) : ∀ m, m ≤ g.N → (fT (dB g i) m (g.N - m)).Nonempty ∧ Rc g (g.N - m) (fT (dB g i) m (g.N - m)) := by
  intro m
  induction m with
  | zero =>
    intro _
    refine ⟨g.bx_ne i, fun x hx y hy => ?_⟩
    have h1 := (g.bx_conn i).2 (up M g.N x) (mem_image_of_mem _ hx) (up M g.N y) (mem_image_of_mem _ hy)
    -- lift the path
    have key : ∀ z, Relation.ReflTransGen (fun u v => u ∈ (g.bx i g.N).image (up M g.N) ∧ v ∈ (g.bx i g.N).image (up M g.N) ∧ NewLeanP5.dT u v ≤ g.r) (up M g.N x) z → ∀ y' ∈ g.bx i g.N, up M g.N y' = z →
        Relation.ReflTransGen (fun u v : Si (side M g.N) => u ∈ g.bx i g.N ∧ v ∈ g.bx i g.N ∧ NewLeanP5.dT (up M g.N u) (up M g.N v) ≤ g.r) x y' := by
      intro z hz
      induction hz with
      | refl =>
        intro y' hy' e
        exact Relation.ReflTransGen.single ⟨hx, hy', by rw [e, SbP.dT_self]; exact Nat.zero_le _⟩
      | tail _ h3 ih =>
        intro y' hy' e
        obtain ⟨u, hu, hu'⟩ := mem_image.1 h3.1
        refine (ih u hu hu').tail ⟨hu, hy', ?_⟩
        rw [hu', e]; exact h3.2.2
    exact key _ h1 y hy rfl
  | succ m ih =>
    intro hm
    have h1 := ih (by omega)
    obtain ⟨h, hh⟩ : ∃ h, g.N - m = h + 1 := ⟨g.N - m - 1, by omega⟩
    have h2 : g.N - (m + 1) = h := by omega
    rw [hh] at h1
    rw [h2, fT_up (dB g i) m h fun b' t' e => absurd e (by intro h'; exact Sum.inr_ne_inl h')]
    exact ⟨sq_ne (cub_ne h1.1), Rc_sq h1.2⟩

/-- enlarging keeps the connection. -/
theorem enl_conn {r : ℕ} (hr : 1 ≤ r) {S : Finset (Si M)} (j : ℕ) (hS : ∀ z ∈ S, ∀ y ∈ S, Relation.ReflTransGen (fun u v => u ∈ S ∧ v ∈ S ∧ NewLeanP5.dT u v ≤ r) z y) :
    ∀ z ∈ enl S j, ∀ y ∈ enl S j, Relation.ReflTransGen (fun u v => u ∈ enl S j ∧ v ∈ enl S j ∧ NewLeanP5.dT u v ≤ r) z y := by
  have key : ∀ i, i ≤ j → ∀ z y, y ∈ S → NewLeanP5.dT z y ≤ i → Relation.ReflTransGen (fun u v => u ∈ enl S j ∧ v ∈ enl S j ∧ NewLeanP5.dT u v ≤ r) z y := by
    intro i
    induction i with
    | zero =>
      intro _ z y hy hz
      refine Relation.ReflTransGen.single ⟨(SbP.mem_enl _ _ _).2 ⟨y, hy, by omega⟩, SbP.sub_enl _ _ hy, by omega⟩
    | succ i ih =>
      intro hi z y hy hz
      obtain ⟨z', h1, h2⟩ := SbP.dT_step z y i hz
      refine Relation.ReflTransGen.head ⟨(SbP.mem_enl _ _ _).2 ⟨y, hy, by omega⟩, (SbP.mem_enl _ _ _).2 ⟨y, hy, by omega⟩, ?_⟩ (ih (by omega) z' y hy h1)
      rw [SbP.dT_comm]; omega
  have hsy : ∀ z y, Relation.ReflTransGen (fun u v => u ∈ enl S j ∧ v ∈ enl S j ∧ NewLeanP5.dT u v ≤ r) z y → Relation.ReflTransGen (fun u v => u ∈ enl S j ∧ v ∈ enl S j ∧ NewLeanP5.dT u v ≤ r) y z := by
    intro z y hp
    induction hp with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ h3 ih => exact Relation.ReflTransGen.head ⟨h3.2.1, h3.1, by rw [SbP.dT_comm]; exact h3.2.2⟩ ih
  intro z hz y hy
  obtain ⟨z', hz', h1⟩ := (SbP.mem_enl _ _ _).1 hz
  obtain ⟨y', hy', h2⟩ := (SbP.mem_enl _ _ _).1 hy
  refine (key j le_rfl z z' hz' h1).trans (Relation.ReflTransGen.trans ?_ (hsy _ _ (key j le_rfl y y' hy' h2)))
  exact Relation.ReflTransGen.mono (r := fun u v => u ∈ S ∧ v ∈ S ∧ NewLeanP5.dT u v ≤ r) (fun u v h' => ⟨SbP.sub_enl _ _ h'.1, SbP.sub_enl _ _ h'.2.1, h'.2.2⟩) z' y' (hS z' hz' y' hy')

theorem footD_ok (d : Dat g) : (footD g d).Nonempty ∧ ∀ z ∈ footD g d, ∀ y ∈ footD g d, Relation.ReflTransGen (fun u v => u ∈ footD g d ∧ v ∈ footD g d ∧ NewLeanP5.dT u v ≤ g.r) z y := by
  rcases dat_cases d with ⟨b, t, rfl⟩ | ⟨u, rfl⟩ | ⟨i, rfl⟩
  · have h1 := fT_ok b t (b : ℕ) le_rfl
    rw [Nat.sub_self, Nat.sub_zero] at h1
    rw [footD_step]
    obtain ⟨x, hx⟩ := h1.1
    exact ⟨⟨x, SbP.sub_enl _ _ hx⟩, enl_conn g.r_pos g.ρw h1.2⟩
  · rw [footD_lab]
    refine ⟨⟨NewLeanP5.own u, SbP.sub_enl _ _ (SbP.sub_enl _ _ (mem_singleton_self _))⟩, enl_conn g.r_pos g.ρw (enl_conn g.r_pos g.ρf fun z hz y hy => ?_)⟩
    rw [mem_singleton] at hz hy
    rw [hz, hy]
  · have h1 := fT_box_ok (g := g) i g.N le_rfl
    rw [Nat.sub_self] at h1
    rw [footD_box]
    obtain ⟨x, hx⟩ := h1.1
    exact ⟨⟨x, SbP.sub_enl _ _ hx⟩, enl_conn g.r_pos g.ρw h1.2⟩

/-- **a component is a connected set of data.** -/
theorem conn_dat {s : Str g.p} (hs : IsComp g s) : ConnB (fun d d' => ∃ z ∈ footD g d, ∃ y ∈ footD g d', NewLeanP5.dT z y ≤ g.r) (datS g s) := by
  have hW := WW_eq hs.1
  obtain ⟨hne, hc⟩ := hs.2
  constructor
  · obtain ⟨z, hz⟩ := hne
    rw [hW] at hz
    obtain ⟨d, hd, _⟩ := mem_biUnion.1 hz
    exact ⟨d, hd⟩
  · intro d hd d' hd'
    obtain ⟨z, hz⟩ := (footD_ok d).1
    obtain ⟨y, hy⟩ := (footD_ok d').1
    have hzW : z ∈ s.WW g := by rw [hW]; exact mem_biUnion.2 ⟨d, hd, hz⟩
    have hyW : y ∈ s.WW g := by rw [hW]; exact mem_biUnion.2 ⟨d', hd', hy⟩
    have key : ∀ v, Relation.ReflTransGen (fun u v => u ∈ s.WW g ∧ v ∈ s.WW g ∧ NewLeanP5.dT u v ≤ g.r) z v → ∀ b ∈ datS g s, v ∈ footD g b →
        Relation.ReflTransGen (fun u v => u ∈ datS g s ∧ v ∈ datS g s ∧ ∃ z ∈ footD g u, ∃ y ∈ footD g v, NewLeanP5.dT z y ≤ g.r) d b := by
      intro v hv
      induction hv with
      | refl =>
        intro b hb hv'
        exact Relation.ReflTransGen.single ⟨hd, hb, z, hz, z, hv', by rw [SbP.dT_self]; exact Nat.zero_le _⟩
      | tail _ h3 ih =>
        intro b hb hv'
        have h4 := h3.1
        rw [hW] at h4
        obtain ⟨a, ha, hu⟩ := mem_biUnion.1 h4
        exact (ih a ha hu).tail ⟨ha, hb, _, hu, _, hv', h3.2.2⟩
    exact key y (hc z hzW y hyW) d' hd' hy

/-- **the data determine the structure.** -/
theorem dat_inj {s s' : Str g.p} (hs : s.Valid g.N g.bx) (hs' : s'.Valid g.N g.bx) (h : datS g s = datS g s') : s = s' := by
  have h1 : s.t = s'.t := by
    funext i
    by_cases hi : i < g.N
    · have a1 : (s.t i).1 = (s'.t i).1 := by
        ext e
        exact (mem_datV (h := ⟨i, hi⟩)).symm.trans ((by rw [h] : dS ⟨i, hi⟩ (tV e) ∈ datS g s ↔ dS ⟨i, hi⟩ (tV e) ∈ datS g s').trans (mem_datV (h := ⟨i, hi⟩)))
      have a2 : (s.t i).2.1 = (s'.t i).2.1 := by
        ext e
        exact (mem_datL (h := ⟨i, hi⟩)).symm.trans ((by rw [h] : dS ⟨i, hi⟩ (tL e) ∈ datS g s ↔ dS ⟨i, hi⟩ (tL e) ∈ datS g s').trans (mem_datL (h := ⟨i, hi⟩)))
      have a3 : (s.t i).2.2 = (s'.t i).2.2 := by
        ext q
        exact (mem_datD (h := ⟨i, hi⟩)).symm.trans ((by rw [h] : dS ⟨i, hi⟩ (tD q) ∈ datS g s ↔ dS ⟨i, hi⟩ (tD q) ∈ datS g s').trans (mem_datD (h := ⟨i, hi⟩)))
      exact Prod.ext a1 (Prod.ext a2 a3)
    · rw [hs.2 i (by omega), hs'.2 i (by omega)]
  have h2 : s.fl = s'.fl := by
    ext u
    exact mem_datF.symm.trans ((by rw [h] : dL g u ∈ datS g s ↔ dL g u ∈ datS g s').trans mem_datF)
  have h3 : s.mks = s'.mks := by
    ext i
    exact mem_datB.symm.trans ((by rw [h] : dB g i ∈ datS g s ↔ dB g i ∈ datS g s').trans mem_datB)
  rcases s with ⟨a, b, c⟩
  rcases s' with ⟨a', b', c'⟩
  have h1 : a = a' := h1
  have h2 : b = b' := h2
  have h3 : c = c' := h3
  rw [h1, h2, h3]

end DaP

/-- **the data of a component and their footprints.** -/
theorem datLaw : DatLaw := fun M κ _ g =>
  ⟨fun _ _ hs hs' h => DaP.dat_inj hs hs' h, fun _ hs => ⟨fun h hh => DaP.R_eq hs (g.N - h) h (by omega), DaP.WW_eq hs⟩, DaP.footD_ok, fun _ hs => DaP.conn_dat hs⟩

end

end PaperLean

#print axioms PaperLean.datLaw
