import PaperHeldProof
import PaperOneStrProof
import PaperIntSumProof
import PaperVarProof
import PaperFactProof
import PaperTopSumProof
import PaperHelProof
import PaperSumProof
import PaperRepProof
import PaperSchProof

/-!
# What uses `HeldOK`, with the corrected statement `HeldRd`: `OneStr`, `IntSum`; and what follows from `cutWin`: `SchLaw`, `SumStr`

The proofs of `oneStrR`, `intSumR` are those of `oneStr` (PaperOneStrProof), `intSum` (PaperIntSumProof), word for word, but for the premise on the reads of the observables in `intSumR`.
-/

set_option autoImplicit false

open Finset MeasureTheory
open scoped BigOperators Classical ENNReal

namespace PaperLean

noncomputable section

section One
open OsP

theorem oneStrR [LamR] (h1 : StepVar) (h2 : WinEq) (h3 : FactS) (h4 : FactU) (h5 : TopSum) (h6 : HelVar) (h7 : HeldRd) : OneStr := by
  refine RLem.impG ((((((RLem.and fcts h1).and h2).and h3).and h4).and h5).and h7) fun A K cR η M κ _ g P hG H n hN Pw hP1 hP2 hP3 hP4 X hX σ hσ => ?_
  obtain ⟨⟨⟨⟨⟨⟨⟨hK, hL, hp, heh, hρ, he₀, hx₀⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h7⟩ := H
  have hnN : ∀ {h : ℕ}, h < n + 1 → h < g.N := fun h => by omega
  choose C hC using fun i => (hX i).2.1
  have hXm : Measurable (Xm n X σ) := Finset.measurable_prod _ fun i _ => (hX i).1
  have hXb : ∀ F, ‖Xm n X σ F‖ ≤ ∏ i ∈ (Str.joinF σ).mks, max (C i) 0 := fun F => by
    unfold Xm
    rw [norm_prod]
    exact Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => (hC i F).trans (le_max_left _ _)
  let tr : (Si (5 * side M n) → Circle) → Yy (5 * side M n) → Cl (5 * side M n) ≃ Cl (5 * side M n) := fun lam Y => Classical.choose (startGauge (5 * side M n) P.p.e₀ he₀ lam Y.2)
  have htr : ∀ lam Y m, curvC P.p.e₀ (guC lam Y.2) (tr lam Y m).1 = curvC P.p.e₀ Y.2 m.1 := fun lam Y m => Classical.choose_spec (startGauge (5 * side M n) P.p.e₀ he₀ lam Y.2) m
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := th_ok (P := P) (K := K) (n := n) (s := Str.joinF σ) (Xb := Xm n X σ) hN hL hK hp (fun i => (heh i).le) hXm tr htr
  obtain ⟨b1, b2, b3⟩ := F0_ok (P := P) (n := n) (Xb := Xm n X σ) he₀ hx₀ hXm hXb tr htr
  have hAfin : ∫⁻ y, Ad (Th P K n (Str.joinF σ) (Xm n X σ)) (n + 1) 0 y ∂(volY (side M 0)) ≠ ⊤ := ne_top_of_le_ne_top b3 (fin_Ad a2 a6 a7 _ b1 b2 a8 n 0 (by omega))
  have hae := ae_lab (M := M) (heh 0) hρ (Ad (Th P K n (Str.joinF σ) (Xm n X σ)) (n + 1) 0) (ms_Ad a2 (n + 1) 0) (inv_Ad a2 a6 (n + 1) 0) hAfin
  filter_upwards [hae, ae_restrict_mem (UnP.meas_rangeL (P.p.eh 0) P.rho)] with x hx hxr hlab
  have hU := h4 n hN Pw hP1 hP2 hP3 hP4 σ hσ x hxr.1 hxr.2 hlab
  have hRg : ∀ (y : Yy (side M 0)) (w : ∀ c : ↥σ, HV n c.1), ∏ c : ↥σ, P.Rgc n c.1 y (w c) K X = (∏ c : ↥σ, P.zC n c.1 y (w c) K X * (((∏ h ∈ range (n + 1), P.kC n c.1 y (w c) h) * ∏ h ∈ range n, P.tC n c.1 y (w c) K h : ℝ) : ℂ)) * ((∏ c : ↥σ, P.uC c.1 y K : ℝ) : ℂ) := by
    intro y w
    push_cast
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun c _ => ?_
    rw [Rgc_eq]
    push_cast
    ring
  show Integrable _ _ ∧ _
  by_cases hu0 : ∏ c : ↥σ, P.uC c.1 (conf (P.p.eh 0) P.rho x) K = 0
  · -- the conditions on the unit lattice fail: both sides vanish
    have h0 : ∀ w : ∀ c : ↥σ, HV n c.1, ∏ c : ↥σ, P.Rgc n c.1 (conf (P.p.eh 0) P.rho x) (w c) K X = 0 := fun w => by rw [hRg, hu0, Complex.ofReal_zero, mul_zero]
    refine ⟨?_, ?_⟩
    · simp only [h0, zero_mul]; exact integrable_zero _ _ _
    · rw [hU, hu0]
      simp only [h0, zero_mul, integral_zero, mul_zero, Complex.ofReal_zero]
  · have hu : ∀ c : ↥σ, P.uC c.1 (conf (P.p.eh 0) P.rho x) K = 1 := by
      intro c
      have h8 := prod_ne_zero_iff.1 hu0 c (mem_univ _)
      unfold RPar.uC at h8 ⊢
      split_ifs at h8 ⊢ with h9
      · rfl
      · exact absurd rfl h8
    obtain ⟨f, hf, _, hf1, hf2⟩ := h6 M κ g n hN σ hσ
    have hAt : ∀ w v, At P K n X σ (conf (P.p.eh 0) P.rho x) w v := by
      intro w v
      obtain ⟨s1, s2⟩ := h3 n hN σ hσ (conf (P.p.eh 0) P.rho x) w (Va n σ v)
      obtain ⟨t1, t2⟩ := h5 n hN X (fun i => (hX i).2.2) σ hσ (conf (P.p.eh 0) P.rho x) w (Va n σ v)
      exact ⟨s1, s2, t1, t2⟩
    have hSV : ∀ h, h < n + 1 → SV P K h (RR σ h) (HO σ h) := fun h hh => h1 h (hnN hh) (RR σ h) (HO σ h) (fun x => UnR.mem_HO_iff σ (hnN hh) x)
    have hW : ∀ i, i < n + 1 → ∀ (y : Yy (side M i)) (p : HX i (HO σ i) × LX i (HO σ i)), P.wnG i (HO σ i) y (exL p.2) ≠ 0 → P.wnS K i (HO σ i) (P.cnX i (HO σ i) y p) y = 1 := fun i hi => h2 i (hnN hi) (RR σ i) (HO σ i) (fun x => UnR.mem_HO_iff σ (hnN hi) x)
    have hRm : ∀ c : ↥σ, Measurable fun w : HV n c.1 => P.Rgc n c.1 (conf (P.p.eh 0) P.rho x) w K X := by
      intro c
      have h8 := ((h7 n hN X (fun i => (hX i).1)).2 c.1 (hσ.1 c.1 c.2)).2.comp (measurable_prodMk_left (x := (conf (P.p.eh 0) P.rho x : Yy (side M 0))))
      exact h8
    obtain ⟨r1, r2⟩ := core_at (y := conf (P.p.eh 0) P.rho x) (fun h hh => hL h (hnN hh)) heh hSV a1 a2 a3 a4 a5 hW hAt f hf hf1 hf2 hRm hu hx
    have hd := congrFun (Fd_eq P K n (Str.joinF σ) (Xm n X σ)) (conf (P.p.eh 0) P.rho x)
    have h9 : ∏ c : ↥σ, P.uC c.1 (conf (P.p.eh 0) P.rho x) K = 1 := prod_eq_one fun c _ => hu c
    have hgg : ∀ w : ∀ c : ↥σ, HV n c.1, P.GG σ (glu n σ w) g.N 0 (conf (P.p.eh 0) P.rho x) = P.GG σ (glu n σ w) (n + 1) 0 (conf (P.p.eh 0) P.rho x) := fun w => congrArg (fun m => P.GG σ (glu n σ w) m 0 (conf (P.p.eh 0) P.rho x)) hN
    have hpr : ∏ h ∈ range g.N, (P.p.eh (h + 1) / (2 * Real.pi)) ^ (248 * (univ \ RR σ h).card) = ∏ h ∈ range (n + 1), (P.p.eh (h + 1) / (2 * Real.pi)) ^ (248 * (univ \ RR σ h).card) := congrArg (fun m => ∏ h ∈ range m, (P.p.eh (h + 1) / (2 * Real.pi)) ^ (248 * (univ \ RR σ h).card)) hN
    simp only [hgg, hpr]
    refine ⟨r1, ?_⟩
    rw [hU, h9, Complex.ofReal_one, one_mul]
    refine (hd.symm.trans r2).trans ?_
    congr 2
    rw [mul_comm]
    rfl

end One

section Two
open NewLeanP5 ShipGas

theorem intSumR [LamR] (h1 : SumStr) (h2 : OneStr) (h3 : HeldRd) (h4 : RegAllN) (h5 : StartF) (h6 : ConvT) : IntSum := by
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
  have key := IsP.fam_int (P := P) (K := K) (X := X) hs hE (h6 n hN sR hB X hX κ' L E hE) hN hQ he (fun c hc => (h8 c hc).1 hX.reads)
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

end Two

/-- **T3, T4, T5 without hypotheses.** -/
theorem schLawAll [LamR] : SchLaw := schLaw cutWin
theorem sumStrAll [LamR] : SumStr := sumStr schLawAll repFirst repHistW
theorem oneStrAll [LamR] : OneStr := oneStrR stepVar winEq factS factU topSum helVar heldRd

end

end PaperLean

#print axioms PaperLean.schLawAll
#print axioms PaperLean.sumStrAll
#print axioms PaperLean.oneStrAll
#print axioms PaperLean.intSumR
