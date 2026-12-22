import PaperPriE
import PaperShpProof

/-!
# Prices of the components (`PriceC`), part F: the sum over the shapes, the theorem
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

theorem enl_bi {ι : Type} (s : Finset ι) (f : ι → Finset (Si M)) (j : ℕ) : enl (s.biUnion f) j = s.biUnion fun i => enl (f i) j := by
  ext x
  constructor
  · intro hx
    obtain ⟨y, hy, h⟩ := (SbP.mem_enl _ _ _).1 hx
    obtain ⟨i, hi, hy⟩ := mem_biUnion.1 hy
    exact mem_biUnion.2 ⟨i, hi, (SbP.mem_enl _ _ _).2 ⟨y, hy, h⟩⟩
  · intro hx
    obtain ⟨i, hi, h⟩ := mem_biUnion.1 hx
    obtain ⟨y, hy, h⟩ := (SbP.mem_enl _ _ _).1 h
    exact (SbP.mem_enl _ _ _).2 ⟨y, mem_biUnion.2 ⟨i, hi, hy⟩, h⟩

theorem prod_bfc (s : Str g.p) (E : ℝ) : ∏ d ∈ datS g s, bfc g E d = ∏ _i ∈ s.mks, E := by
  have h1 : ∏ d ∈ (datS g s).filter (fun d => ∃ i, d = dB g i), bfc g E d = ∏ d ∈ datS g s, bfc g E d := by
    refine prod_subset (filter_subset _ _) fun d hd hn => ?_
    rcases dat_cases d with ⟨b, t, rfl⟩ | ⟨u, rfl⟩ | ⟨i, rfl⟩
    · rfl
    · rfl
    · exact absurd (mem_flt.2 ⟨hd, i, rfl⟩) hn
  have h2 : (datS g s).filter (fun d => ∃ i, d = dB g i) = s.mks.image (dB g) := by
    ext d
    constructor
    · intro hd
      obtain ⟨hd1, i, rfl⟩ := mem_flt.1 hd
      exact mem_image_of_mem _ (mem_datB.1 hd1)
    · intro hd
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hd
      exact mem_flt.2 ⟨mem_datB.2 hi, i, rfl⟩
  have h3 : ∀ i j : Fin 2, dB g i = dB g j → i = j := fun i j h => Sum.inr.inj (Sum.inr.inj h)
  have h4 : ∏ d ∈ s.mks.image (dB g), bfc g E d = ∏ i ∈ s.mks, bfc g E (dB g i) := prod_image fun i _ j _ h => h3 i j h
  rw [← h1, h2, h4]
  exact prod_congr rfl fun i _ => rfl

section Fam

variable {P : RPar g} {n sR : ℕ} {hB : GeomB g sR} {σ : Finset (P.cmp n sR hB).C} (hσ : (P.cmp n sR hB).Sep σ)

include hσ in
theorem fam_bd [LamR] {K₁ ε C E : ℝ} (hC : 0 ≤ C) (hL : ∀ h, h ≤ g.N → 0 ≤ P.LL h) (hpay : ∀ d, Real.exp (-gain P d + C * cst P d) ≤ bfc g E d * aP P K₁ ε d) :
    Real.exp (-(∑ h ∈ range g.N, lamLo * (15 / 56000) * P.pk (h + 1) ^ 2 * nor P n σ h) - lamLo * P.p.xh 0 ^ 2 / 600 * P.Pw ^ 2 * (flF P n σ).card + C * costF P n σ) ≤
      ∏ c ∈ σ, ((∏ _i ∈ c.1.mks, E) * ∏ d ∈ datS g c.1, aP P K₁ ε d) := by
  have h1 := gain_le (P := P) (n := n) (hB := hB) hσ
  have h2 := mul_le_mul_of_nonneg_left (cost_le (P := P) (n := n) (hB := hB) hσ hL) hC
  have h3 : SD σ (fun d => -gain P d + C * cst P d) = -SD σ (gain P) + C * SD σ (cst P) := by
    have e : (fun d => -gain P d + C * cst P d) = fun d => (-1) * gain P d + C * cst P d := by funext d; ring
    rw [e, SD_add, SD_mul, SD_mul]; ring
  have h4 : Real.exp (SD σ fun d => -gain P d + C * cst P d) = ∏ c ∈ σ, ∏ d ∈ datS g c.1, Real.exp (-gain P d + C * cst P d) := by
    unfold SD
    rw [Real.exp_sum]
    exact prod_congr rfl fun c _ => Real.exp_sum _ _
  refine (Real.exp_le_exp.2 (show _ ≤ SD σ fun d => -gain P d + C * cst P d by rw [h3]; linarith)).trans ?_
  rw [h4]
  refine Finset.prod_le_prod₀ (fun c _ => prod_nonneg fun d _ => (Real.exp_pos _).le) fun c _ => ?_
  refine (Finset.prod_le_prod₀ (fun d _ => (Real.exp_pos _).le) fun d _ => hpay d).trans (le_of_eq ?_)
  rw [prod_mul_distrib, prod_bfc]

end Fam

/-- the data of a component determine it. -/
theorem dat_one {n sR : ℕ} {P : RPar g} {hB : GeomB g sR} (c c' : (P.cmp n sR hB).C) (h : datS g c.1 = datS g c'.1) : c = c' := Subtype.ext (dat_inj c.2.1 c'.2.1 h)

theorem sp_ok (d : Dat g) : ∀ z ∈ sp d, ∀ y ∈ sp d, Relation.ReflTransGen (fun u v => u ∈ sp d ∧ v ∈ sp d ∧ NewLeanP5.dT u v ≤ g.r) z y := enl_conn g.r_pos (40 * g.r) (footD_ok d).2

theorem S_eq {n : ℕ} {P : RPar g} {hB : GeomB g (40 * g.r)} (c : (P.cmp n (40 * g.r) hB).C) : (P.cmp n (40 * g.r) hB).S c = (datS g c.1).biUnion sp := by
  have h1 : (P.cmp n (40 * g.r) hB).S c = enl (c.1.WW g) (40 * g.r) := rfl
  rw [h1, WW_eq c.2.1]
  exact enl_bi _ _ _

end PrP

open NewLeanP5 ShipGas PrP DaP in
/-- **T13, T14.** the prices of the components. -/
theorem priceC [LamR] : PriceC := by
  intro δ Mc gM k _ _ _ _ _ _ _
  refine ⟨1, one_pos, fun A _ _ _ _ _ _ => ⟨100, by norm_num, fun K hK => ⟨1, one_pos, fun cR _ _ => ⟨1, one_pos, fun δ₀ hd _ => ⟨2, by norm_num, fun Ct hCt a b ha hb => ?_⟩⟩⟩⟩⟩
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set K₁ : ℝ := a + 2 * Real.log 2 with hK₁
  have hK1 : 0 ≤ K₁ := by positivity
  set ε : ℝ := min (b / 2) 1 with hε'
  have hε : 0 < ε := lt_min (by linarith) one_pos
  obtain ⟨l3, hl3⟩ := pow_exp (Ct ^ 12 * (10 * (258 * K) ^ 3 * (3 * 39916800)) + (K₁ + 1) * (836 * K) ^ 3 * (8 * K) + 4 * (12 * K) ^ 3 / ε) 11
  refine ⟨max (max (max (Ct ^ 12 * (258 * (258 * K) ^ 3) / (lamLo * (15 / 112000))) (Ct ^ 12 * (5 * (516 * K) ^ 3) / (lamLo * δ₀ ^ 2 / 1200))) l3) (max ((12 + CP K ε + CW K K₁) / (lamLo * (15 / 112000))) ((CL K ε + 16 * CW K K₁) / (lamLo * δ₀ ^ 2 / 1200))),
    fun M κ _ g P hP hx hl n hn hB E cX v hv hmass => ?_⟩
  have m1 : Ct ^ 12 * (258 * (258 * K) ^ 3) / (lamLo * (15 / 112000)) ≤ P.LL 0 := ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hl
  have m2 : Ct ^ 12 * (5 * (516 * K) ^ 3) / (lamLo * δ₀ ^ 2 / 1200) ≤ P.LL 0 := ((le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))).trans hl
  have m3 := hl3 (P.LL 0) (((le_max_right _ _).trans (le_max_left _ _)).trans hl)
  have m4 : (12 + CP K ε + CW K K₁) / (lamLo * (15 / 112000)) ≤ P.LL 0 := ((le_max_left _ _).trans (le_max_right _ _)).trans hl
  have m5 : (CL K ε + 16 * CW K K₁) / (lamLo * δ₀ ^ 2 / 1200) ≤ P.LL 0 := ((le_max_right _ _).trans (le_max_right _ _)).trans hl
  have H : Nm P K := nm_ok hP one_pos le_rfl hK (by omega)
  have hv1 : 1 ≤ v := (card_pos.2 ((g.bx_ne 0).image _)).trans_le (hv 0)
  have hCt0 : 0 ≤ Ct := by linarith
  have hL0 : ∀ h, h ≤ g.N → 0 ≤ P.LL h := fun h hh => le_trans zero_le_one (H.L1 h hh)
  have hpay := pay H hε hK1 hCt0 hd hx hv1 hv m1 m2 m3
  obtain ⟨len, hG, hsum⟩ := shapeSum M (Dat g) (footD g) sp (aP P K₁ ε) g.r K₁ ε (fun d => (footD_ok d).1) (fun d => SbP.sub_enl _ _) (fun d => (aP_pos hε d).le) hK1 g.r_pos hε.le (min_le_right _ _) sp_ok
    (fun z => near_sum H hε hK1 hd hx m4 m5 z)
  have hconn : ∀ c : (P.cmp n (40 * g.r) hB).C, ConnB (fun d d' => ∃ z ∈ footD g d, ∃ y ∈ footD g d', NewLeanP5.dT z y ≤ g.r) (datS g c.1) := fun c => conn_dat c.2
  refine ⟨fun c => ∏ d ∈ datS g c.1, aP P K₁ ε d, fun c => len (datS g c.1), fun c => prod_nonneg fun d _ => (aP_pos hε d).le, fun σ hσ lam h1 h2 => ?_, fun c => ?_, fun z => ?_⟩
  · refine (hmass σ hσ lam h1 (h2.trans (le_of_eq (by ring)))).trans ?_
    have h3 := fam_bd (P := P) (n := n) (hB := hB) hσ (by positivity) hL0 hpay
    have h4 : 0 ≤ ∏ c ∈ σ, ∏ i ∈ c.1.mks, max 1 (cX i) := prod_nonneg fun c _ => prod_nonneg fun i _ => le_trans zero_le_one (le_max_left _ _)
    refine (mul_le_mul_of_nonneg_left h3 h4).trans (le_of_eq ?_)
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun c _ => ?_
    rw [← mul_assoc, ← prod_mul_distrib]
    rfl
  · rw [S_eq c]
    exact hG (datS g c.1) (hconn c)
  · have h1 := hsum z
    have h2 : ∀ c ∈ univ.filter (fun c : (P.cmp n (40 * g.r) hB).C => z ∈ (P.cmp n (40 * g.r) hB).S c),
        (∏ d ∈ datS g c.1, aP P K₁ ε d) * (1 + 2 * (1 / Ct)) ^ (2 * ((P.cmp n (40 * g.r) hB).W c).card) * Real.exp (a * ((((P.cmp n (40 * g.r) hB).S c).card : ℝ) + (len (datS g c.1) : ℝ))) ≤
          (∏ d ∈ datS g c.1, aP P K₁ ε d) * Real.exp (K₁ * ((((datS g c.1).biUnion sp).card : ℝ) + (len (datS g c.1) : ℝ))) := fun c _ => by
      rw [← S_eq c, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun d _ => (aP_pos hε d).le)
      have q1 : 1 + 2 * (1 / Ct) ≤ Real.exp (Real.log 2) := by
        rw [Real.exp_log (by norm_num)]
        have : 1 / Ct ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hCt
        linarith
      have q0 : 0 ≤ 1 + 2 * (1 / Ct) := by positivity
      have q2 : (1 + 2 * (1 / Ct)) ^ (2 * ((P.cmp n (40 * g.r) hB).W c).card) ≤ Real.exp (2 * Real.log 2 * (((P.cmp n (40 * g.r) hB).S c).card : ℝ)) := by
        refine (pow_le_pow_left₀ q0 q1 _).trans ?_
        rw [← Real.exp_nat_mul]
        refine Real.exp_le_exp.2 ?_
        have q3 : ((((P.cmp n (40 * g.r) hB).W c).card : ℕ) : ℝ) ≤ (((P.cmp n (40 * g.r) hB).S c).card : ℝ) := by exact_mod_cast card_le_card ((P.cmp n (40 * g.r) hB).W_sub c)
        push_cast
        nlinarith
      refine (mul_le_mul_of_nonneg_right q2 (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have q4 : (0 : ℝ) ≤ (len (datS g c.1) : ℝ) := Nat.cast_nonneg _
      rw [hK₁]
      nlinarith
    refine (sum_le_sum h2).trans ?_
    have h3 : ∑ c ∈ univ.filter (fun c : (P.cmp n (40 * g.r) hB).C => z ∈ (P.cmp n (40 * g.r) hB).S c), (∏ d ∈ datS g c.1, aP P K₁ ε d) * Real.exp (K₁ * ((((datS g c.1).biUnion sp).card : ℝ) + (len (datS g c.1) : ℝ))) =
        ∑ X ∈ (univ.filter (fun c : (P.cmp n (40 * g.r) hB).C => z ∈ (P.cmp n (40 * g.r) hB).S c)).image (fun c => datS g c.1), (∏ x ∈ X, aP P K₁ ε x) * Real.exp (K₁ * (((X.biUnion sp).card : ℝ) + (len X : ℝ))) :=
      (sum_image (f := fun X : Finset (Dat g) => (∏ x ∈ X, aP P K₁ ε x) * Real.exp (K₁ * (((X.biUnion sp).card : ℝ) + (len X : ℝ)))) fun c _ c' _ h => dat_one c c' h).symm
    rw [h3]
    have h4 : 2 * ε ≤ b := by have := min_le_left (b / 2) 1; linarith
    refine (sum_le_sum_of_subset_of_nonneg (fun X hX => ?_) fun X _ _ => mul_nonneg (prod_nonneg fun d _ => (aP_pos hε d).le) (Real.exp_pos _).le).trans (h1.trans h4)
    obtain ⟨c, hc, rfl⟩ := mem_image.1 hX
    refine mem_filter.2 ⟨mem_univ _, hconn c, ?_⟩
    rw [← S_eq c]
    exact (mem_filter.1 hc).2

end

end PaperLean

#print axioms PaperLean.priceC
