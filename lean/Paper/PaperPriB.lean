import PaperPriA

/-!
# Prices of the components (`PriceC`), part B: the costs as sums over the data
-/

set_option autoImplicit false

open Finset
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

namespace PrP

open NewLeanP5 ShipGas
open DaP

variable {M κ : ℕ} [NeZero M] {g : Geom M κ}

/-- the number of the sites of a footprint. -/
def cN (d : Dat g) (h : ℕ) : ℝ := ((fT d (g.N - h) h).card : ℝ)

/-- the cost of a datum. -/
def cst (P : RPar g) (d : Dat g) : ℝ := (1 + 4 * P.LL 0) * ((footD g d).card : ℝ) + P.Pw ^ 2 * cN d 0 + ∑ h ∈ range g.N, P.LL (h + 1) * (125 * cN d h + cN d (h + 1))

section Cost

variable {P : RPar g} {n sR : ℕ} {hB : GeomB g sR} {σ : Finset (P.cmp n sR hB).C} (hσ : (P.cmp n sR hB).Sep σ)

/-- the sum over the data of a family. -/
def SD (σ : Finset (P.cmp n sR hB).C) (f : Dat g → ℝ) : ℝ := ∑ c ∈ σ, ∑ d ∈ datS g c.1, f d

theorem SD_add (f f' : Dat g → ℝ) : SD σ (fun d => f d + f' d) = SD σ f + SD σ f' := by unfold SD; simp only [sum_add_distrib]
theorem SD_mul (a : ℝ) (f : Dat g → ℝ) : SD σ (fun d => a * f d) = a * SD σ f := by unfold SD; simp only [mul_sum]
theorem SD_sum {ι : Type} (s : Finset ι) (f : ι → Dat g → ℝ) : SD σ (fun d => ∑ h ∈ s, f h d) = ∑ h ∈ s, SD σ (f h) := by
  unfold SD
  rw [sum_comm]
  exact sum_congr rfl fun c _ => sum_comm

theorem cWW : (((P.cmp n sR hB).WW σ).card : ℝ) ≤ SD σ fun d => ((footD g d).card : ℝ) := by
  have h1 : ((P.cmp n sR hB).WW σ).card ≤ ∑ c ∈ σ, ∑ d ∈ datS g c.1, (footD g d).card := by
    refine card_biUnion_le.trans (sum_le_sum fun c _ => ?_)
    have h2 : (P.cmp n sR hB).W c = (datS g c.1).biUnion (footD g) := WW_eq c.2.1
    rw [h2]
    exact card_biUnion_le
  unfold SD
  beta_reduce
  exact_mod_cast h1

theorem cHH : (((P.cmp n sR hB).HH σ).card : ℝ) ≤ 4 * SD σ fun d => ((footD g d).card : ℝ) := by
  have h1 : ((P.cmp n sR hB).HH σ).card ≤ 4 * ∑ c ∈ σ, ∑ d ∈ datS g c.1, (footD g d).card := by
    rw [mul_sum]
    refine card_biUnion_le.trans (sum_le_sum fun c _ => ?_)
    have h2 : c.1.WW g = (datS g c.1).biUnion (footD g) := WW_eq c.2.1
    have h3 : ((P.cmp n sR hB).H c).card = 4 * (c.1.RN g.N g.bx g.ρf).card := TcP.card_lab4 (M := M) _
    rw [h3]
    refine Nat.mul_le_mul_left _ ((card_le_card (SbP.RN_WW c.1)).trans ?_)
    rw [h2]
    exact card_biUnion_le
  unfold SD
  beta_reduce
  exact_mod_cast h1

include hσ in
theorem cRR {h : ℕ} (hh : h ≤ g.N) : ((RR (famS P n σ) h).card : ℝ) ≤ SD σ fun d => cN d h := by
  have h1 : (RR (famS P n σ) h).card ≤ ∑ c ∈ σ, ∑ d ∈ datS g c.1, (fT d (g.N - h) h).card := by
    rw [IsP.RR_S hσ hh]
    refine card_biUnion_le.trans (sum_le_sum fun c _ => ?_)
    have h2 : RR (g := g) {c.1} h = (datS g c.1).biUnion fun d => fT d (g.N - h) h := by
      rw [GeP.RR_single]
      exact R_eq c.2.1 (g.N - h) h (by omega)
    rw [h2]
    exact card_biUnion_le
  unfold SD cN
  beta_reduce
  exact_mod_cast h1

include hσ in
theorem cHO [LamR] {h : ℕ} (hh : h < g.N) : ((HO (famS P n σ) h).card : ℝ) ≤ 125 * SD σ fun d => cN d h := by
  have h0 := card_blk (n := side M h) (RR (famS P n σ) h)
  have h2 : (HO (famS P n σ) h).card ≤ 125 * (RR (famS P n σ) h).card := by
    refine (card_le_card ?_).trans (le_of_eq h0)
    exact fun x hx => mem_flt.2 ⟨mem_univ _, (UnR.mem_HO_iff _ hh x).1 hx⟩
  have h3 := cRR (P := P) (n := n) (hB := hB) hσ hh.le
  have h4 : ((HO (famS P n σ) h).card : ℝ) ≤ 125 * ((RR (famS P n σ) h).card : ℝ) := by exact_mod_cast h2
  linarith

include hσ in
/-- **the costs of a family are at most the sum of the costs of its data.** -/
theorem cost_le [LamR] (hL : ∀ h, h ≤ g.N → 0 ≤ P.LL h) : costF P n σ ≤ SD σ (cst P) := by
  have h1 := cWW (P := P) (n := n) (hB := hB) (σ := σ)
  have h2 := cHH (P := P) (n := n) (hB := hB) (σ := σ)
  have h3 := cRR (P := P) (n := n) (hB := hB) hσ (Nat.zero_le g.N)
  have h4 : ∀ h ∈ range g.N, P.LL (h + 1) * (((HO (famS P n σ) h).card : ℝ) + (RR (famS P n σ) (h + 1)).card) ≤ P.LL (h + 1) * (125 * SD σ (fun d => cN d h) + SD σ fun d => cN d (h + 1)) := fun h hh => by
    have hh := mem_range.1 hh
    exact mul_le_mul_of_nonneg_left (add_le_add (cHO hσ hh) (cRR hσ hh)) (hL _ hh)
  have h5 : SD σ (cst P) = (1 + 4 * P.LL 0) * SD σ (fun d => ((footD g d).card : ℝ)) + P.Pw ^ 2 * SD σ (fun d => cN d 0) + ∑ h ∈ range g.N, P.LL (h + 1) * (125 * SD σ (fun d => cN d h) + SD σ fun d => cN d (h + 1)) := by
    unfold cst
    rw [SD_add, SD_add, SD_mul, SD_mul, SD_sum]
    congr 1
    refine sum_congr rfl fun h _ => ?_
    rw [SD_mul, SD_add, SD_mul]
  rw [h5]
  unfold costF
  have h6 := mul_le_mul_of_nonneg_left h2 (hL 0 (Nat.zero_le _))
  have h7 := mul_le_mul_of_nonneg_left h3 (sq_nonneg P.Pw)
  have h8 := sum_le_sum h4
  linarith

/-- a datum of the step `h`; a failed label. -/
def isO (h : ℕ) (d : Dat g) : ℝ := if ∃ b t, d = dS (g := g) b t ∧ (b : ℕ) = h then 1 else 0
def isL (d : Dat g) : ℝ := if ∃ u, d = dL g u then 1 else 0

/-- the gain of a datum. -/
def gain [LamR] (P : RPar g) (d : Dat g) : ℝ := ∑ h ∈ range g.N, lamLo * (15 / 56000) * P.pk (h + 1) ^ 2 * isO h d + lamLo * P.p.xh 0 ^ 2 / 600 * P.Pw ^ 2 * isL d

theorem gain_S [LamR] (b : Fin g.N) (t : StD g b) : gain P (dS b t) = lamLo * (15 / 56000) * P.pk ((b : ℕ) + 1) ^ 2 := by
  unfold gain
  have h1 : isL (dS (g := g) b t) = 0 := if_neg fun h => by obtain ⟨u, hu⟩ := h; cases hu
  rw [h1, mul_zero, add_zero, sum_eq_single (b : ℕ)]
  · have h2 : isO (b : ℕ) (dS (g := g) b t) = 1 := if_pos ⟨b, t, rfl, rfl⟩
    rw [h2, mul_one]
  · intro h _ hn
    have h2 : isO h (dS (g := g) b t) = 0 := if_neg fun h' => by
      obtain ⟨b', t', e, hb⟩ := h'
      exact hn (hb.symm.trans (dS_inj e).symm)
    rw [h2, mul_zero]
  · intro h; exact absurd (mem_range.2 b.2) h

theorem gain_L [LamR] (u : A0Var M) : gain P (dL g u) = lamLo * P.p.xh 0 ^ 2 / 600 * P.Pw ^ 2 := by
  unfold gain
  have h1 : isL (dL g u) = 1 := if_pos ⟨u, rfl⟩
  have h2 : ∀ h, isO h (dL g u) = 0 := fun h => if_neg fun h' => by obtain ⟨b, t, e, _⟩ := h'; cases e
  simp only [h1, h2, mul_zero, sum_const_zero, zero_add, mul_one]

theorem gain_B [LamR] (i : Fin 2) : gain P (dB g i) = 0 := by
  unfold gain
  have h1 : isL (dB g i) = 0 := if_neg fun h => by obtain ⟨u, hu⟩ := h; cases hu
  have h2 : ∀ h, isO h (dB g i) = 0 := fun h => if_neg fun h' => by obtain ⟨b, t, e, _⟩ := h'; cases e
  simp only [h1, h2, mul_zero, sum_const_zero, add_zero]

/-- the data of the step `h` of a structure are its origins. -/
theorem sum_isO (s : Str g.p) {h : ℕ} (hh : h < g.N) : ∑ d ∈ datS g s, isO h d ≤ ((s.t h).1.card : ℝ) + (s.t h).2.1.card + (s.t h).2.2.card := by
  let b : Fin g.N := ⟨h, hh⟩
  have h1 : (datS g s).filter (fun d => ∃ b' t, d = dS (g := g) b' t ∧ (b' : ℕ) = h) ⊆ ((s.t h).1.image fun e => dS b (tV e)) ∪ ((s.t h).2.1.image fun e => dS b (tL e)) ∪ ((s.t h).2.2.image fun q => dS b (tD q)) := by
    intro d hd
    obtain ⟨hd1, b', t, rfl, hb⟩ := mem_flt.1 hd
    obtain rfl : b' = b := Fin.ext hb
    rcases std_cases t with ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨q, rfl⟩
    · exact mem_union_left _ (mem_union_left _ (mem_image_of_mem _ (mem_datV.1 hd1)))
    · exact mem_union_left _ (mem_union_right _ (mem_image_of_mem _ (mem_datL.1 hd1)))
    · exact mem_union_right _ (mem_image_of_mem _ (mem_datD.1 hd1))
  have h2 : ∑ d ∈ datS g s, isO h d = (((datS g s).filter fun d => ∃ b' t, d = dS (g := g) b' t ∧ (b' : ℕ) = h).card : ℝ) := by
    unfold isO
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  rw [h2]
  have h3 := (card_le_card h1).trans ((card_union_le _ _).trans (add_le_add ((card_union_le _ _).trans (add_le_add card_image_le card_image_le)) card_image_le))
  exact_mod_cast h3

theorem sum_isL (s : Str g.p) : ∑ d ∈ datS g s, isL d ≤ (s.fl.card : ℝ) := by
  have h1 : (datS g s).filter (fun d => ∃ u, d = dL g u) ⊆ s.fl.image (dL g) := by
    intro d hd
    obtain ⟨hd1, u, rfl⟩ := mem_flt.1 hd
    exact mem_image_of_mem _ (mem_datF.1 hd1)
  have h2 : ∑ d ∈ datS g s, isL d = (((datS g s).filter fun d => ∃ u, d = dL g u).card : ℝ) := by
    unfold isL
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  rw [h2]
  exact_mod_cast (card_le_card h1).trans card_image_le

include hσ in
/-- **the gain of a family is at least the sum of the gains of its data.** -/
theorem gain_le [LamR] : SD σ (gain P) ≤ ∑ h ∈ range g.N, lamLo * (15 / 56000) * P.pk (h + 1) ^ 2 * nor P n σ h + lamLo * P.p.xh 0 ^ 2 / 600 * P.Pw ^ 2 * (flF P n σ).card := by
  have h1 : SD σ (gain P) = ∑ h ∈ range g.N, lamLo * (15 / 56000) * P.pk (h + 1) ^ 2 * SD σ (isO h) + lamLo * P.p.xh 0 ^ 2 / 600 * P.Pw ^ 2 * SD σ isL := by
    unfold gain
    rw [SD_add, SD_mul, SD_sum]
    congr 1
    exact sum_congr rfl fun h _ => SD_mul _ _
  rw [h1]
  refine add_le_add (sum_le_sum fun h hh => mul_le_mul_of_nonneg_left ?_ (by positivity)) (mul_le_mul_of_nonneg_left ?_ (by positivity))
  · have h2 : SD σ (isO h) ≤ ∑ c ∈ σ, (((c.1.t h).1.card : ℝ) + (c.1.t h).2.1.card + (c.1.t h).2.2.card) := sum_le_sum fun c _ => sum_isO c.1 (mem_range.1 hh)
    refine h2.trans (le_of_eq ?_)
    unfold nor
    push_cast
    rfl
  · have h2 : (flF P n σ).card = ∑ c ∈ σ, c.1.fl.card := by
      unfold flF
      exact card_biUnion fun c hc c' hc' hn => disjoint_left.2 fun u hu hu' => hn (IsP.W_one hσ hc hc' (SbP.fl_WW c.1 hu) (SbP.fl_WW c'.1 hu'))
    rw [h2]
    push_cast
    exact sum_le_sum fun c _ => sum_isL c.1

end Cost

end PrP

end

end PaperLean
