import PaperPinF

/-!
# The pinned mass of a family of components: `ThmC0` from `PtBd`, `KepInt`, `FormH`
-/

set_option autoImplicit false

open Finset MeasureTheory Matrix
open scoped BigOperators Classical ENNReal

namespace PaperLean

noncomputable section

open NewLeanP5 ShipGas

namespace TcP

/-- the pinned mass over no labels. -/
theorem pin_none {R : ℕ} [NeZero R] (Q : Matrix (A0Var R) (A0Var R) ℝ) (W H : Finset (A0Var R)) (hW : W = ∅) (lam : ℝ) (f : (A0Var R → ℝ) → ℝ) (hf : ∀ x, f x = 1) : pinMass Q W H lam f ≤ 1 := by
  subst hW
  unfold pinMass PRF1P.pexp
  haveI h1 : IsEmpty ↥((∅ : Finset (A0Var R)) \ H) := ⟨fun u => by have := u.2; simp at this⟩
  haveI h2 : IsEmpty ↥(∅ : Finset (A0Var R)) := ⟨fun u => notMem_empty u.1 u.2⟩
  have h3 : ∀ y, PRF1P.pdens (lam • (Q⁻¹.submatrix Subtype.val Subtype.val : Matrix ↥(∅ : Finset (A0Var R)) ↥(∅ : Finset (A0Var R)) ℝ)) y = 1 := by
    intro y
    unfold PRF1P.pdens
    have h4 : Fintype.card ↥(∅ : Finset (A0Var R)) = 0 := Fintype.card_eq_zero
    have h5 : y ⬝ᵥ ((lam • (Q⁻¹.submatrix Subtype.val Subtype.val : Matrix ↥(∅ : Finset (A0Var R)) ↥(∅ : Finset (A0Var R)) ℝ))⁻¹ *ᵥ y) = 0 := by unfold dotProduct; exact Fintype.sum_empty _
    rw [h4, h5, det_isEmpty]
    simp
  simp only [h3, hf, mul_one]
  rw [volume_pi, Measure.pi_of_empty, integral_dirac]

section Num

variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {n sR : ℕ} {hB : GeomB g sR} (σ : Finset (P.cmp n sR hB).C)

theorem cost_nn (hL' : ∀ h, h ≤ g.N → 0 ≤ P.LL h) : 0 ≤ costF P n σ := by
  unfold costF
  have h1 : 0 ≤ ∑ h ∈ range g.N, P.LL (h + 1) * (((HO (famS P n σ) h).card : ℝ) + (RR (famS P n σ) (h + 1)).card) := sum_nonneg fun h hh => mul_nonneg (hL' _ (mem_range.1 hh)) (by positivity)
  have h2 : 0 ≤ P.LL 0 * (((P.cmp n sR hB).HH σ).card : ℝ) := mul_nonneg (hL' 0 (Nat.zero_le _)) (by positivity)
  positivity

end Num

section Conv2

variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {K : ℝ} {n sR : ℕ} {hB : GeomB g sR}

/-- the bound of what is kept in the form of `KepInt`. -/
theorem hint_of [LamR] {B : ℝ} (σ : Finset (P.cmp n sR hB).C) (k2 : ∀ (x : A0Var M → ℝ) (z : ∀ c : (P.cmp n sR hB).C, RLb (g := g) c.1),
  let D : (c : (P.cmp n sR hB).C) → Set {u : A0Var M // u ∈ lab (c.1.RN g.N g.bx g.ρf)} := fun _ => {u | own u.1 ∈ dpS (famS P n σ) 0}
  ∫⁻ v : (∀ c : ↥σ, HV (g := g) n c.1.1), (∫⁻ q₂ : (∀ c : ↥σ, D c.1 → ℝ),
      ENNReal.ofReal (if ∀ (c : ↥σ) (u : D c.1), (∀ y, u.1.1 = Sum.inl y → -P.rho < q₂ c u) ∧ ∀ b, u.1.1 = Sum.inr b → -(Real.pi / P.p.eh 0) < q₂ c u ∧ q₂ c u ≤ Real.pi / P.p.eh 0 then
        kepF P n σ x (fun c => if hc : c ∈ σ then (v ⟨c, hc⟩, fun u => if hu : u ∈ D c then q₂ ⟨c, hc⟩ ⟨u, hu⟩ else z c u) else (Classical.arbitrary _, z c)) K else 0)) ∂(Measure.pi fun c : ↥σ => mHV n c.1.1) ≤
    ENNReal.ofReal (Real.exp B)) :
  ∀ (x : A0Var M → ℝ) (z : ∀ c : (P.cmp n sR hB).C, RLb (g := g) c.1), ∫⁻ v : (∀ c : ↥σ, HV (g := g) n c.1.1), (∫⁻ q₂ : (∀ c : ↥σ, ↥(Dc σ c.1) → ℝ),
      ENNReal.ofReal (if ∀ (c : ↥σ) (u : ↥(Dc σ c.1)), (∀ y, u.1.1 = Sum.inl y → -P.rho < q₂ c u) ∧ ∀ b, u.1.1 = Sum.inr b → -(Real.pi / P.p.eh 0) < q₂ c u ∧ q₂ c u ≤ Real.pi / P.p.eh 0 then
        kepF P n σ x (fun c => if hc : c ∈ σ then (v ⟨c, hc⟩, fun u => if hu : u ∈ Dc σ c then q₂ ⟨c, hc⟩ ⟨u, hu⟩ else z c u) else (Classical.arbitrary _, z c)) K else 0)) ∂(Measure.pi fun c : ↥σ => mHV n c.1.1) ≤ ENNReal.ofReal (Real.exp B) :=
  fun x z => k2 x z

/-- Lemma 9.6 for any decision procedures. -/
def L76 (c C C' : ℝ) : Prop := ∀ (V1 V2 V3 : Type) [Fintype V1] [Fintype V2] [Fintype V3] [DecidableEq (V1 ⊕ V2 ⊕ V3)]
      (Q : Matrix (V1 ⊕ V2 ⊕ V3) (V1 ⊕ V2 ⊕ V3) ℝ) (O : Finset (V1 ⊕ V2 ⊕ V3)) (f : (V1 ⊕ V2 ⊕ V3 → ℝ) → ℝ≥0∞) (h P B' τ lam : ℝ),
      Q.IsSymm → (∀ y, c * (y ⬝ᵥ y) ≤ y ⬝ᵥ (Q *ᵥ y)) → (∀ y, y ⬝ᵥ (Q *ᵥ y) ≤ C * (y ⬝ᵥ y)) →
      0 ≤ h → 1 ≤ B' → 0 ≤ τ → τ ≤ c / (2 * C) → 1 ≤ lam → Measurable f →
      (∀ q1 q3, ∫⁻ q2 : V2 → ℝ, f (comb3 q1 q2 q3) ≤ 1) →
      ∫⁻ q in reg76 O P B', ENNReal.ofReal ((2 * Real.pi * lam) ^ (-(Fintype.card (V1 ⊕ V2 ⊕ V3) : ℝ) / 2) * Q.det ^ ((1 : ℝ) / 2) *
          Real.exp (τ / 2 * (cutO O q ⬝ᵥ (Q *ᵥ cutO O q)) - c / 2 * ∑ a : V1, q (Sum.inl a) ^ 2)) * f q ≤
        ENNReal.ofReal (Real.exp (C' * (Fintype.card (V1 ⊕ V2 ⊕ V3) + h * Fintype.card V2 + Fintype.card V3 * Real.log B' + τ * P ^ 2 * (O23 O).card)))

theorem l76 {c C : ℝ} (hc : 0 < c) (hcC : c ≤ C) : ∃ C' : ℝ, 0 ≤ C' ∧ L76 c C C' := by
  obtain ⟨C', h0, H⟩ := lemma76L (K := 0) hc hcC le_rfl
  refine ⟨C', h0, fun V1 V2 V3 _ _ _ inst Q O f h P B' τ lam a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 => ?_⟩
  obtain rfl : inst = @instDecidableEqSum V1 (V2 ⊕ V3) (Classical.decEq V1) (@instDecidableEqSum V2 V3 (Classical.decEq V2) (Classical.decEq V3)) := Subsingleton.elim _ _
  letI := Classical.decEq V1
  letI := Classical.decEq V2
  letI := Classical.decEq V3
  exact H V1 V2 V3 Q O f h P B' τ lam a1 a2 a3 a4 a5 a6 a7 a8 a9 fun q1 q3 => by
    rw [zero_mul, zero_mul, Real.exp_zero, ENNReal.ofReal_one]; exact a10 q1 q3

/-- Lemma 9.6 in the three parts of the labels. -/
theorem h76_of [LamR] {δ₀ C₃ C' h B' lam : ℝ} (σ : Finset (P.cmp n sR hB).C) (hx : P.p.xh 0 = δ₀) (H76 : L76 (lamLo * δ₀ ^ 2 / 300) C₃ C')
    (z1 : (Q3 P n sR hB σ).IsSymm) (z2 : ∀ y, lamLo * δ₀ ^ 2 / 300 * (y ⬝ᵥ y) ≤ y ⬝ᵥ (Q3 P n sR hB σ *ᵥ y)) (z3 : ∀ y, y ⬝ᵥ (Q3 P n sR hB σ *ᵥ y) ≤ C₃ * (y ⬝ᵥ y)) (hh : 0 ≤ h) (hB1 : 1 ≤ B') (ht0 : 0 ≤ 1 - 1 / lam) (ht2 : 1 - 1 / lam ≤ lamLo * δ₀ ^ 2 / 300 / (2 * C₃)) (hlam : 1 ≤ lam)
    (f : (V1 σ ⊕ V2 σ ⊕ V3 σ → ℝ) → ℝ≥0∞) (hf : Measurable f) (hf1 : ∀ q1 q3, ∫⁻ q2 : V2 σ → ℝ, f (comb3 q1 q2 q3) ≤ 1) :
    ∫⁻ q in reg76 (O3 σ) P.Pw B', ENNReal.ofReal (coe3 P n sR hB σ lam q) * f q ≤
      ENNReal.ofReal (Real.exp (C' * ((Fintype.card (V1 σ ⊕ V2 σ ⊕ V3 σ) : ℝ) + h * Fintype.card (V2 σ) + Fintype.card (V3 σ) * Real.log B' + (1 - 1 / lam) * P.Pw ^ 2 * (O23 (O3 σ)).card))) := by
  have h5 := H76 (V1 σ) (V2 σ) (V3 σ) (Q3 P n sR hB σ) (O3 σ) f h P.Pw B' (1 - 1 / lam) lam z1 z2 z3 hh hB1 ht0 ht2 hlam hf hf1
  unfold coe3
  rw [hx]
  exact h5

end Conv2

/-- the constants: everything is below `Ct^12` times the costs. -/
theorem num_le {Ct C' N c : ℝ} (h2 : 2 ≤ Ct) (hC : 12 * C' ≤ Ct) (hC0 : 0 ≤ C') (hc : 0 ≤ c) (hN : N ≤ 12 * c) : Ct ^ 9 * c + Ct ^ 9 * c + C' * N ≤ Ct ^ 12 * c := by
  have a1 : C' * N ≤ Ct * c := by
    calc C' * N ≤ C' * (12 * c) := mul_le_mul_of_nonneg_left hN hC0
      _ = 12 * C' * c := by ring
      _ ≤ Ct * c := mul_le_mul_of_nonneg_right hC hc
  have h0 : (0 : ℝ) ≤ Ct := by linarith
  have a2 : (8 : ℝ) ≤ Ct ^ 3 := by calc (8 : ℝ) = 2 ^ 3 := by norm_num
                                    _ ≤ Ct ^ 3 := pow_le_pow_left₀ (by norm_num) h2 3
  have a3 : Ct ≤ Ct ^ 9 := le_self_pow₀ (by linarith) (by norm_num)
  have a4 : 0 ≤ Ct ^ 9 := by positivity
  have a5 : Ct ^ 9 + Ct ^ 9 + Ct ≤ Ct ^ 12 := by
    calc Ct ^ 9 + Ct ^ 9 + Ct ≤ 3 * Ct ^ 9 := by linarith
      _ ≤ Ct ^ 3 * Ct ^ 9 := mul_le_mul_of_nonneg_right (by linarith) a4
      _ = Ct ^ 12 := by ring
  nlinarith

end TcP

open TcP

set_option maxHeartbeats 2000000 in
/-- **T12.** The pinned mass of a family of components, before the sum over the shapes. -/
theorem thmC0 [LamR] (h1 : PtBd) (h2 : KepInt) (h3 : FormH) : ThmC0 := by
  intro δ Mc gM k hδ hMc hg0 hg1 F1 F3 hol
  obtain ⟨γ₁, a1, H1⟩ := h1 δ Mc gM k hδ hMc hg0 hg1 F1 F3 hol
  obtain ⟨γ₂, a2, H2⟩ := h2 δ Mc gM k hδ hMc hg0 hg1 F1 F3 hol
  obtain ⟨γ₃, a3, H3⟩ := h3 δ Mc gM k hδ hMc hg0 hg1 F1 F3 hol
  refine ⟨min γ₁ (min γ₂ γ₃), lt_min a1 (lt_min a2 a3), fun A hA e1 e2 e3 e4 hγ => ?_⟩
  obtain ⟨K₁, b1, H1⟩ := H1 A hA e1 e2 e3 e4 (hγ.trans (min_le_left _ _))
  obtain ⟨K₂, b2, H2⟩ := H2 A hA e1 e2 e3 e4 (hγ.trans ((min_le_right _ _).trans (min_le_left _ _)))
  obtain ⟨K₃, b3, H3⟩ := H3 A hA e1 e2 e3 e4 (hγ.trans ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨max (max K₁ 100) (max K₂ K₃), b1.trans ((le_max_left _ _).trans (le_max_left _ _)), fun K hK => ?_⟩
  have hK1 : K₁ ≤ K := ((le_max_left _ _).trans (le_max_left _ _)).trans hK
  have hK100 : 100 ≤ K := ((le_max_right _ _).trans (le_max_left _ _)).trans hK
  have hK2 : K₂ ≤ K := ((le_max_left _ _).trans (le_max_right _ _)).trans hK
  have hK3 : K₃ ≤ K := ((le_max_right _ _).trans (le_max_right _ _)).trans hK
  have hK0 : 0 < K := by linarith
  obtain ⟨c₁, d1, H1⟩ := H1 K hK1
  obtain ⟨c₂, d2, H2⟩ := H2 K hK2
  obtain ⟨c₃, d3, H3⟩ := H3 K hK3
  refine ⟨min c₁ (min c₂ c₃), lt_min d1 (lt_min d2 d3), fun cR hc hc' => ?_⟩
  obtain ⟨η₁, f1, H1⟩ := H1 cR hc (hc'.trans (min_le_left _ _))
  obtain ⟨η₂, f2, H2⟩ := H2 cR hc (hc'.trans ((min_le_right _ _).trans (min_le_left _ _)))
  obtain ⟨η₃, f3, H3⟩ := H3 cR hc (hc'.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hη0 : 0 < min (min (1 / 4) (1 / (512 * K))) (min η₁ (min η₂ η₃)) := lt_min (lt_min (by norm_num) (by positivity)) (lt_min f1 (lt_min f2 f3))
  refine ⟨min (min (1 / 4) (1 / (512 * K))) (min η₁ (min η₂ η₃)), hη0, fun δ₀ hd hd' => ?_⟩
  have hη4 : min (min (1 / 4) (1 / (512 * K))) (min η₁ (min η₂ η₃)) ≤ 1 / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hηK : min (min (1 / 4) (1 / (512 * K))) (min η₁ (min η₂ η₃)) ≤ 1 / (512 * K) := (min_le_left _ _).trans (min_le_right _ _)
  have hη1 : min (min (1 / 4) (1 / (512 * K))) (min η₁ (min η₂ η₃)) ≤ η₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hη2 : min (min (1 / 4) (1 / (512 * K))) (min η₁ (min η₂ η₃)) ≤ η₂ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hη3 : min (min (1 / 4) (1 / (512 * K))) (min η₁ (min η₂ η₃)) ≤ η₃ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨C₁, g1, H1⟩ := H1 δ₀ hd (hd'.trans hη1)
  obtain ⟨C₂, g2, H2⟩ := H2 δ₀ hd (hd'.trans hη2)
  obtain ⟨C₃, g3, H3⟩ := H3 δ₀ hd (hd'.trans hη3)
  have hd1 : δ₀ ≤ 1 := hd'.trans (hη4.trans (by norm_num))
  have hcc : 0 < lamLo * δ₀ ^ 2 / 300 := by positivity
  have hcC : lamLo * δ₀ ^ 2 / 300 ≤ C₃ := by nlinarith [mul_le_of_le_one_left (sq_nonneg δ₀) lamLo_le_one]
  obtain ⟨C', hC'0, H76⟩ := l76 hcc hcC
  have hC3 : 0 < C₃ := by linarith
  refine ⟨max (max C₁ C₂) (max (max 2 (12 * C')) (4 * C₃ / (lamLo * δ₀ ^ 2 / 300))), g1.trans ((le_max_left _ _).trans (le_max_left _ _)), fun Ct hCt a b ha hb => ?_⟩
  have hCt1 : C₁ ≤ Ct := ((le_max_left _ _).trans (le_max_left _ _)).trans hCt
  have hCt2 : C₂ ≤ Ct := ((le_max_right _ _).trans (le_max_left _ _)).trans hCt
  have hCt3 : 2 ≤ Ct := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hCt
  have hCt4 : 12 * C' ≤ Ct := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans hCt
  have hCt5 : 4 * C₃ / (lamLo * δ₀ ^ 2 / 300) ≤ Ct := ((le_max_right _ _).trans (le_max_right _ _)).trans hCt
  obtain ⟨l₁, H1⟩ := H1 Ct hCt1 a b ha hb
  obtain ⟨l₂, H2⟩ := H2 Ct hCt2 a b ha hb
  obtain ⟨l₃, H3⟩ := H3 C₃ le_rfl a b ha hb
  refine ⟨max (max l₁ l₂) (max l₃ (-2 * Real.log δ₀)), fun M κ _ g P hG hx hl => ?_⟩
  have hl1 : l₁ ≤ P.LL 0 := ((le_max_left _ _).trans (le_max_left _ _)).trans hl
  have hl2 : l₂ ≤ P.LL 0 := ((le_max_right _ _).trans (le_max_left _ _)).trans hl
  have hl3 : l₃ ≤ P.LL 0 := ((le_max_left _ _).trans (le_max_right _ _)).trans hl
  have hl4 : -2 * Real.log δ₀ ≤ P.LL 0 := ((le_max_right _ _).trans (le_max_right _ _)).trans hl
  have P1 := H1 M κ g P (hG.mono hη0 hη1) hx hl1
  have P2 := H2 M κ g P (hG.mono hη0 hη2) hx hl2
  obtain ⟨q1, q2, q3, _⟩ := H3 M κ g P (hG.mono hη0 hη3) hx hl3
  intro n hN sR hB X cX hX hcX hb1 L E hE hCv hT σ hσ lam hlam hlam'
  have hN0 : 1 ≤ g.N := by omega
  have hQ := IsP.nums_ok hG hη0 hη4 hK100 hd hx hl4 hN0
  have hηle1 : min (min (1 / 4) (1 / (512 * K))) (min η₁ (min η₂ η₃)) ≤ 1 := hη4.trans (by norm_num)
  have hL0 := ScP.LL_one hG hη0 hηle1 (Nat.zero_le g.N)
  have hLh : ∀ h, h ≤ g.N → 0 ≤ P.LL h := fun h hh => zero_le_one.trans (ScP.LL_one hG hη0 hηle1 hh)
  have hee := ScP.eh_exp hG 0
  have hx0 : 0 < P.p.xh 0 := hx ▸ hd
  have hcost := cost_nn (P := P) (n := n) σ hLh
  rcases σ.eq_empty_or_nonempty with rfl | hσn
  · -- no component
    have w1 : lab ((P.cmp n sR hB).WW ∅) = ∅ := by unfold Comps.WW; rw [biUnion_empty]; simp [lab]
    refine (pin_none _ _ _ w1 lam _ fun x => prod_empty).trans ?_
    rw [prod_empty, one_mul]
    refine Real.one_le_exp ?_
    have w2 : ∀ h, nor P n (∅ : Finset (P.cmp n sR hB).C) h = 0 := fun h => sum_empty
    have w3 : flF P n (∅ : Finset (P.cmp n sR hB).C) = ∅ := biUnion_empty
    rw [w3]
    simp only [w2, Nat.cast_zero, mul_zero, sum_const_zero, card_empty]
    have : 0 ≤ Ct ^ 12 * costF P n (∅ : Finset (P.cmp n sR hB).C) := mul_nonneg (by positivity) hcost
    linarith
  -- the form
  have hfl : ∀ y : A0Var M → ℝ, lamLo * δ₀ ^ 2 / 300 * (y ⬝ᵥ y) ≤ y ⬝ᵥ (P.HsF *ᵥ y) := fun y => by
    have h4 := q2 y
    rw [hx] at h4
    have h5 : 0 ≤ y ⬝ᵥ y := sum_nonneg fun i _ => mul_self_nonneg (y i)
    have h6 : lamLo * δ₀ ^ 2 / 300 * (y ⬝ᵥ y) ≤ lamLo * δ₀ ^ 2 / 150 * (y ⬝ᵥ y) := mul_le_mul_of_nonneg_right (by linarith [mul_nonneg lamLo_pos.le (sq_nonneg δ₀)]) h5
    exact h6.trans h4
  have hpd : P.HsF.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun y hy => ?_
    · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial]; exact q1
    · have h5 : 0 < y ⬝ᵥ y := lt_of_le_of_ne (sum_nonneg fun i _ => mul_self_nonneg (y i)) fun h => hy (dotProduct_self_eq_zero.mp h.symm)
      have h6 : star y = y := by funext i; simp
      rw [h6]
      exact lt_of_lt_of_le (mul_pos hcc h5) (hfl y)
  obtain ⟨z1, z2, z3⟩ := Q3_ok (P := P) (n := n) (hB := hB) σ hpd q1 hcc hfl q3
  have hl0 : 0 < lam := by linarith
  have ht0 : 0 ≤ 1 - 1 / lam := by rw [sub_nonneg, div_le_one hl0]; exact hlam
  have ht1 : 1 - 1 / lam ≤ 1 := by have : 0 < 1 / lam := by positivity
                                   linarith
  have ht2 : 1 - 1 / lam ≤ lamLo * δ₀ ^ 2 / 300 / (2 * C₃) := by
    have h5 : 1 - 1 / lam ≤ lam - 1 := by
      have h6 : 1 - 1 / lam = (lam - 1) / lam := by field_simp
      rw [h6]
      exact div_le_self (by linarith) hlam
    have h7 : 2 / Ct ≤ lamLo * δ₀ ^ 2 / 300 / (2 * C₃) := by
      rw [div_le_iff₀ hcc] at hCt5
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      linarith
    linarith
  -- numbers
  have hs := hQ.sq
  have hs0 := Real.sqrt_nonneg (P.p.eh 0)
  have hss : Real.sqrt (P.p.eh 0) * Real.sqrt (P.p.eh 0) = P.p.eh 0 := Real.mul_self_sqrt hQ.e_pos.le
  have hnum : 2 * K * P.pk 1 * P.p.eh 0 ≤ Real.pi * P.p.xh 0 := by
    have h5 := FsP.LL_succ (hG.mono hη0 hηle1) 0
    have h6 : P.LL 1 ≤ 2 * P.LL 0 := by linarith
    have h7 : P.pk 1 ≤ 256 * P.LL 0 ^ 8 := by
      unfold RPar.pk
      calc P.LL 1 ^ 8 ≤ (2 * P.LL 0) ^ 8 := pow_le_pow_left₀ (hLh 1 hN0) h6 8
        _ = _ := by ring
    have h8 := ScP.sq_small hG hη0 hηle1 (Nat.zero_le g.N) (show 8 ≤ 100 by norm_num)
    have h9 : P.LL 0 ^ 8 * Real.sqrt (P.p.eh 0) ≤ 1 / (512 * K) := h8.trans hηK
    calc 2 * K * P.pk 1 * P.p.eh 0 ≤ 2 * K * (256 * P.LL 0 ^ 8) * P.p.eh 0 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h7 (by positivity)) hQ.e_pos.le
      _ = 512 * K * P.LL 0 ^ 8 * P.p.eh 0 := by ring
      _ = 512 * K * P.LL 0 ^ 8 * (Real.sqrt (P.p.eh 0) * Real.sqrt (P.p.eh 0)) := by rw [hss]
      _ = 512 * K * (P.LL 0 ^ 8 * Real.sqrt (P.p.eh 0)) * Real.sqrt (P.p.eh 0) := by ring
      _ ≤ 512 * K * (1 / (512 * K)) * Real.sqrt (P.p.eh 0) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h9 (by positivity)) hs0
      _ = Real.sqrt (P.p.eh 0) := by field_simp
      _ ≤ 1 * P.p.xh 0 := by rw [one_mul]; exact hs
      _ ≤ Real.pi * P.p.xh 0 := mul_le_mul_of_nonneg_right (by linarith [Real.pi_gt_three]) hx0.le
  have hB1 : 1 ≤ Real.pi / P.p.eh 0 := by
    rw [le_div_iff₀ hQ.e_pos, one_mul, hee]
    exact (Real.exp_le_one_iff.2 (by linarith)).trans (by linarith [Real.pi_gt_three])
  obtain ⟨k1, k2⟩ := P2 n hN sR hB σ hσ
  have hCX : (0 : ℝ) ≤ ∏ c ∈ σ, ∏ i ∈ c.1.mks, max 1 (cX i) := prod_nonneg fun c _ => prod_nonneg fun i _ => zero_le_one.trans (le_max_left _ _)
  have main := pin_le hσ (X := X) hE hCv hpd hx0 hQ.e_pos hQ.sq hQ.Pw_pi.le hnum hCX (Real.exp_pos (C' * ((Fintype.card (V1 σ ⊕ V2 σ ⊕ V3 σ) : ℝ) + P.LL 0 * Fintype.card (V2 σ) + Fintype.card (V3 σ) * Real.log (Real.pi / P.p.eh 0) + (1 - 1 / lam) * P.Pw ^ 2 * (O23 (O3 σ)).card))).le hlam
    (B0 := Ct ^ 9 * costF P n σ) (B := Ct ^ 9 * costF P n σ) (fun x w hx1 hx2 hx3 => P1 n hN sR hB X cX hX hcX hb1 L E hE hT σ hσ hσn x w hx1 hx2 hx3) k1 (hint_of σ k2)
    (h76_of σ hx H76 z1 z2 z3 (by linarith) hB1 ht0 ht2 hlam)
  refine main.trans ?_
  rw [mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hCX
  have hN12 := N_le (P := P) (n := n) σ hL0 hLh hee ht0 ht1
  have hfin := num_le hCt3 hCt4 hC'0 hcost hN12
  unfold G00
  linarith

end

end PaperLean

#print axioms PaperLean.thmC0
