import PaperIntG

/-!
# `IntSum`: the integral of the model with observables is the sum over the families of components
-/

set_option autoImplicit false

open Finset MeasureTheory
open scoped BigOperators Classical ENNReal

namespace PaperLean

noncomputable section

open NewLeanP5 ShipGas

/-! ## combining lemmas of the two common forms -/

/-- two lemmas of the form `TPre` hold together. -/
theorem TPre.and [LamR] {C₁ C₂ : ∀ (_A : RBase) (_K _cR _Ct _a _b : ℝ) {M κ : ℕ} [NeZero M] {g : Geom M κ} (_P : RPar g), Prop} (h₁ : TPre C₁) (h₂ : TPre C₂) :
    TPre fun A K cR Ct a b => fun {_ _} _ {_} P => C₁ A K cR Ct a b P ∧ C₂ A K cR Ct a b P := by
  intro δ Mc gM k hδ hMc h0 h1 F1 F3 hol
  obtain ⟨γ₁, a1, H₁⟩ := h₁ δ Mc gM k hδ hMc h0 h1 F1 F3 hol
  obtain ⟨γ₂, b1, H₂⟩ := h₂ δ Mc gM k hδ hMc h0 h1 F1 F3 hol
  refine ⟨min γ₁ γ₂, lt_min a1 b1, fun A hA e1 e2 e3 e4 hγ => ?_⟩
  obtain ⟨K₁, a2, H₁⟩ := H₁ A hA e1 e2 e3 e4 (hγ.trans (min_le_left _ _))
  obtain ⟨K₂, b2, H₂⟩ := H₂ A hA e1 e2 e3 e4 (hγ.trans (min_le_right _ _))
  refine ⟨max K₁ K₂, a2.trans (le_max_left _ _), fun K hK => ?_⟩
  obtain ⟨c₁, a3, H₁⟩ := H₁ K ((le_max_left _ _).trans hK)
  obtain ⟨c₂, b3, H₂⟩ := H₂ K ((le_max_right _ _).trans hK)
  refine ⟨min c₁ c₂, lt_min a3 b3, fun cR hc hc' => ?_⟩
  obtain ⟨η₁, a4, H₁⟩ := H₁ cR hc (hc'.trans (min_le_left _ _))
  obtain ⟨η₂, b4, H₂⟩ := H₂ cR hc (hc'.trans (min_le_right _ _))
  refine ⟨min η₁ η₂, lt_min a4 b4, fun δ₀ hd hd' => ?_⟩
  obtain ⟨C₁, a5, H₁⟩ := H₁ δ₀ hd (hd'.trans (min_le_left _ _))
  obtain ⟨C₂, b5, H₂⟩ := H₂ δ₀ hd (hd'.trans (min_le_right _ _))
  refine ⟨max C₁ C₂, a5.trans (le_max_left _ _), fun Ct hCt a b ha hb => ?_⟩
  obtain ⟨l₁, H₁⟩ := H₁ Ct ((le_max_left _ _).trans hCt) a b ha hb
  obtain ⟨l₂, H₂⟩ := H₂ Ct ((le_max_right _ _).trans hCt) a b ha hb
  exact ⟨max l₁ l₂, fun M κ _ g P hP hx hl => ⟨H₁ M κ g P (hP.mono (lt_min a4 b4) (min_le_left _ _)) hx ((le_max_left _ _).trans hl), H₂ M κ g P (hP.mono (lt_min a4 b4) (min_le_right _ _)) hx ((le_max_right _ _).trans hl)⟩⟩

/-- a lemma of the form `TPre` from one of the form `RLem`, one of the form `TPre`, and constants. -/
theorem TPre.use [LamR] {C₀ : ∀ (_A : RBase) (_K _cR : ℝ) {M κ : ℕ} [NeZero M] {g : Geom M κ} (_P : RPar g), Prop} {C₁ C : ∀ (_A : RBase) (_K _cR _Ct _a _b : ℝ) {M κ : ℕ} [NeZero M] {g : Geom M κ} (_P : RPar g), Prop} (h₀ : RLem C₀) (h₁ : TPre C₁)
    (h : ∀ A : RBase, A.OK → ∃ K₁ : ℝ, 1 ≤ K₁ ∧ ∀ K : ℝ, K₁ ≤ K → ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ cR : ℝ, 0 < cR → cR ≤ c₁ → ∃ η₁ : ℝ, 0 < η₁ ∧ ∀ δ₀ : ℝ, 0 < δ₀ → δ₀ ≤ η₁ → ∃ C₂ : ℝ, 1 ≤ C₂ ∧ ∀ Ct : ℝ, C₂ ≤ Ct → ∀ a b : ℝ, 0 < a → 0 < b → ∃ l₁ : ℝ,
      ∀ (M κ : ℕ) [NeZero M] (g : Geom M κ) (P : RPar g), P.Good A K cR η₁ → P.p.xh 0 = δ₀ → l₁ ≤ P.LL 0 → C₀ A K cR P → C₁ A K cR Ct a b P → C A K cR Ct a b P) : TPre C := by
  intro δ Mc gM k hδ hMc h0 h1 F1 F3 hol
  obtain ⟨_, _, _, _, _, _, _, γ₁, a1, H₀⟩ := h₀ δ Mc gM k hδ hMc h0 h1 F1 F3 hol
  obtain ⟨γ₂, b1, H₁⟩ := h₁ δ Mc gM k hδ hMc h0 h1 F1 F3 hol
  refine ⟨min γ₁ γ₂, lt_min a1 b1, fun A hA e1 e2 e3 e4 hγ => ?_⟩
  obtain ⟨_, K₁, _, a2, H₀⟩ := H₀ A hA e1 e2 e3 e4 (hγ.trans (min_le_left _ _)) 1 1 one_pos one_pos
  obtain ⟨K₂, b2, H₁⟩ := H₁ A hA e1 e2 e3 e4 (hγ.trans (min_le_right _ _))
  obtain ⟨K₃, d2, H⟩ := h A hA
  refine ⟨max K₁ (max K₂ K₃), a2.trans (le_max_left _ _), fun K hK => ?_⟩
  obtain ⟨c₁, a3, H₀⟩ := H₀ K ((le_max_left _ _).trans hK)
  obtain ⟨c₂, b3, H₁⟩ := H₁ K ((le_max_left _ _).trans ((le_max_right _ _).trans hK))
  obtain ⟨c₃, d3, H⟩ := H K ((le_max_right _ _).trans ((le_max_right _ _).trans hK))
  refine ⟨min c₁ (min c₂ c₃), lt_min a3 (lt_min b3 d3), fun cR hc hc' => ?_⟩
  obtain ⟨η₁, a4, H₀⟩ := H₀ cR hc (hc'.trans (min_le_left _ _))
  obtain ⟨η₂, b4, H₁⟩ := H₁ cR hc (hc'.trans ((min_le_right _ _).trans (min_le_left _ _)))
  obtain ⟨η₃, d4, H⟩ := H cR hc (hc'.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hpos : 0 < min η₁ (min η₂ η₃) := lt_min a4 (lt_min b4 d4)
  refine ⟨min η₁ (min η₂ η₃), hpos, fun δ₀ hd hd' => ?_⟩
  obtain ⟨C₁, b5, H₁⟩ := H₁ δ₀ hd (hd'.trans ((min_le_right _ _).trans (min_le_left _ _)))
  obtain ⟨C₂, d5, H⟩ := H δ₀ hd (hd'.trans ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨max C₁ C₂, b5.trans (le_max_left _ _), fun Ct hCt a b ha hb => ?_⟩
  obtain ⟨l₁, H₁⟩ := H₁ Ct ((le_max_left _ _).trans hCt) a b ha hb
  obtain ⟨l₂, H⟩ := H Ct ((le_max_right _ _).trans hCt) a b ha hb
  exact ⟨max l₁ l₂, fun M κ _ g P hP hx hl => H M κ g P (hP.mono hpos ((min_le_right _ _).trans (min_le_right _ _))) hx ((le_max_right _ _).trans hl) (H₀ M κ g P (hP.mono hpos (min_le_left _ _)))
    (H₁ M κ g P (hP.mono hpos ((min_le_right _ _).trans (min_le_left _ _))) hx ((le_max_left _ _).trans hl))⟩

/-- **T7'.** The integral of the model with the observables of `B` is the sum of the integrals over the families of components with the marks `B`. -/
theorem intSum [LamR] (h1 : SumStr) (h2 : OneStr) (h3 : HeldOK) (h4 : RegAllN) (h5 : StartF) (h6 : ConvT) : IntSum := by
  refine TPre.use (((RLem.and h1 h2).and h3).and h4) (TPre.and h5 h6) fun A _ => ⟨100, by norm_num, fun K hK => ⟨1, one_pos, fun cR _ _ => ⟨1 / 4, by norm_num, fun δ₀ hd _ => ⟨1, le_rfl, fun Ct hCt a b _ _ => ⟨-2 * Real.log δ₀, fun M κ _ g P hG hx hl H H' => ?_⟩⟩⟩⟩⟩
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := H
  obtain ⟨h5, h6⟩ := H'
  intro n hN sR hB X hX κ' L E hE B
  have hN0 : 0 < g.N := by omega
  have hQ := IsP.nums_ok hG (by norm_num) le_rfl hK hd hx hl hN0
  have he := ScP.eh_pos hG
  obtain ⟨h7, h8⟩ := h3 n hN X hX.meas
  refine (h1 n hN P.Pw (by linarith [hQ.Pw_one]) X (fun i => ⟨hX.meas i, hX.bdd i⟩) B).trans ?_
  refine (famSum g (P.omS n) sR hB B _).trans (sum_congr rfl fun σ hσ => ?_)
  obtain ⟨hs, hm⟩ := (mem_filter.1 hσ).2
  have hS : IsFam g (famS P n σ) := IsP.isF hs
  have hmk : (Str.joinF (famS P n σ)).mks = B := (famUn g (P.omS n) sR hB σ hs).2.1.trans hm
  have hPL : P.Pw ≤ P.PL Ct := by
    unfold RPar.PL
    have := hQ.Pw_one
    nlinarith
  have key := IsP.fam_int (P := P) (K := K) (X := X) hs hE (h6 n hN sR hB X hX κ' L E hE) hN hQ he (fun c hc => (h8 c hc).1)
    (fun c hc i hi q₁ hq₁ => by
      have h9 : IsFam g ({c.1} : Fam g) := SbP.isFam_sub hS (singleton_subset_iff.2 (mem_image_of_mem _ hc))
      exact (geoDist M κ g P.rh hG.pav hG.rh_mono (IsP.rh_25 hG (by norm_num) (by norm_num) hK hN0) _ h9 i hi).2.2.2.2.2.2.2.1 q₁ hq₁)
    (fun z hr hz w hR => IsP.idC_of (X := X) hQ hN0 hS (fun y w => h7 _ hS y w) (fun w z hz hk hk' => by
      have h9 : famS P n σ ∪ ∅ = famS P n σ := union_empty _
      have h10 := (h5 (famS P n σ) ∅ (by rw [h9]; exact hS) (disjoint_empty_right _) w z (fun u hu => (hz u (by rw [h9] at hu; exact hu)).trans hPL) (by rw [h9]; exact hk) (by rw [h9]; exact hk')).1.1
      rw [h9] at h10
      exact (h4 hN0 0 (Nat.zero_le _)).C0 _ hS w _ h10) z hr hz w hR)
    ((h2 n hN P.Pw hQ.Pw_one hQ.Pw_le hQ.sm hQ.sq X (fun i => ⟨hX.meas i, hX.bdd i, hX.reads i⟩) _ hS).mono fun x hx hl => (hx hl).2)
  rw [hmk] at key
  exact key

end

end PaperLean

#print axioms PaperLean.intSum
