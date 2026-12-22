import PaperMain

/-!
# Theorem A of the paper as a theorem of its own

`TheoremA` : for all small `δ₀` and all large `ℓ` the lattice model has, uniformly in the number of steps and in the torus, a gas expansion (`ShipMain.GasExpansion`) in one class, with prices as small and a joining distance as large as one likes. `theoremA` : it follows from the two printed inputs. `gap_of_theoremA` : it gives `GoalStatement`.
-/

set_option autoImplicit false

open Finset MeasureTheory Matrix
open scoped BigOperators Classical
open NewLeanP5 ShipGas

namespace PaperLean

noncomputable section

set_option maxHeartbeats 3200000 in
/-- the facts at unit scale for all small `δ₀`: the proof of `massGap` (PaperAsm) up to its last step. -/
theorem sectionsEx [LamR] (hS : LitScalar) (hG : LitGauge) (hF : FlowHF) (h1 : GoodEx) (h2 : ObsLaw) (h3 : ExpEx) (h4 : LocHyp) (h5 : IntSum) (h6 : ConvT) (h7 : FormH)
    (h8 : ThmC0) (h9 : PriceC) : ∃ δbar : ℝ, 0 < δbar ∧ δbar ≤ (10 : ℝ) ^ (-399 : ℤ) ∧ Sections2347 δbar := by
  obtain ⟨M₁', δ, Mc, hM₁', hδ, hMc, hK⟩ := hG
  obtain ⟨g₀, hg₀, hmin⟩ := minAllHol hS δ Mc hδ hMc
  have hgM : 0 < min g₀ 1 := lt_min hg₀ one_pos
  obtain ⟨k0, F1', F3', hol'⟩ := hmin (min g₀ 1) hgM (min_le_left _ _)
  let k : MinC := { k0 with M₁ := k0.M₁ * M₁', M₁_pos := Nat.mul_pos k0.M₁_pos hM₁' }
  have hdiv : ∀ M : ℕ, 2 * k.M₁ ∣ M → 2 * k0.M₁ ∣ M := fun M h => (Dvd.intro M₁' (by show 2 * k0.M₁ * M₁' = 2 * (k0.M₁ * M₁'); ring)).trans h
  have hdiv' : ∀ M : ℕ, 2 * k.M₁ ∣ M → 2 * M₁' ∣ M := fun M h => (Dvd.intro k0.M₁ (by show 2 * M₁' * k0.M₁ = 2 * (k0.M₁ * M₁'); ring)).trans h
  have F1 : MinF1 δ Mc (min g₀ 1) k := fun M N h _ hd => F1' M N h (hdiv M hd)
  have F3 : MinF3 δ Mc (min g₀ 1) k := fun M N h _ hd => F3' M N h (hdiv M hd)
  have hol : MinHol δ Mc k := fun M N h _ hd => hol' M N h (hdiv M hd)
  obtain ⟨gf, cD, Cw, ε₁, Pm, f1, f2, f3, f4, f5, f6, f7, hflow⟩ := hF δ Mc (min g₀ 1) k hδ hMc hgM (min_le_right _ _) F1 F3 hol
  obtain ⟨γ₀, hγ₀, H⟩ := ((((((TPre.tg h3).and (TPre.tg h4)).and (TPre.tg h5)).and (TPre.tg h6)).and (TPre.tg h7)).and (TPre.tg h8)).and (TPre.tg h9) δ Mc (min g₀ 1) k hδ hMc hgM (min_le_right _ _) F1 F3 hol
  let A : RBase := ⟨δ, Mc, min g₀ 1, k, min gf γ₀, cD, Cw⟩
  have hγA : 0 < A.γ := lt_min f1 hγ₀
  have hγ64 : 64 * A.γ ≤ min g₀ 1 := by
    have h : A.γ ≤ gf := min_le_left _ _
    linarith
  have hOK : A.OK := { δ_pos := hδ, Mc_le := hMc, gM_pos := hgM, gM_le := min_le_right _ _, F1 := F1, F3 := F3, hol := hol, γ_pos := hγA, γ_le := hγ64, cD_pos := f3, cD_le := f4, CW_le := f5 }
  have hFA : FlowA A := flowA_of δ Mc (min g₀ 1) k f6 f7 (min_le_left _ _) hflow
  have hGK : ∀ (M N : ℕ) [NeZero M], 2 * A.k.M₁ ∣ M → Nonempty (GKer M N A.δ A.Mc) := fun M N _ hd => hK M N (hdiv' M hd)
  obtain ⟨K, hK1, H⟩ := H A hOK rfl rfl rfl rfl (min_le_right _ _)
  obtain ⟨cR, hcR, H⟩ := H K le_rfl
  obtain ⟨η₀, hη₀, H⟩ := H cR hcR le_rfl
  refine ⟨min (min η₀ cD) ((10 : ℝ) ^ (-399 : ℤ)), lt_min (lt_min hη₀ f3) (by positivity), min_le_right _ _, fun δ₀ hδ₀ hle => ?_⟩
  have hle1 : δ₀ ≤ η₀ := hle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hle2 : δ₀ ≤ cD := hle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hle3 : δ₀ ≤ 1 := (hle.trans (min_le_right _ _)).trans ten_le
  obtain ⟨C₀, hC₀, H⟩ := H δ₀ hδ₀ hle1
  obtain ⟨l₁, HG⟩ := h1 A hOK hGK hFA K cR η₀ hK1 hcR hη₀ δ₀ hδ₀ hle1 hle2
  -- the constants of the class
  obtain ⟨Ct, hCt1, hCt2⟩ : ∃ Ct : ℝ, C₀ ≤ Ct ∧ 2 ≤ Ct := ⟨max C₀ 2, le_max_left _ _, le_max_right _ _⟩
  have hCt0 : 0 < Ct := by linarith
  replace H := H Ct hCt1
  obtain ⟨κ', Cq, hκ', hCq, hS6⟩ := section6E (C₀ := 4 * Ct) (c₀ := A.γ / 4000) (κ := 1) (by linarith) (by positivity) one_pos
  have hCq0 : 0 < Cq := by linarith
  have hk1 : 0 < k.M₁ := k.M₁_pos
  refine ⟨50 * k.M₁, by omega, ⟨25 * k.M₁, by ring⟩, lamLo * δ₀ ^ 2 / 150, Ct, Ct, 1 / Ct, κ', Cq, κ' / 16, 1 / Ct, by positivity, ?_, by linarith, by positivity, hκ', hCq, by positivity, le_rfl, by positivity, ?_, fun τ hτ => ?_⟩
  · nlinarith [mul_le_of_le_one_left (sq_nonneg δ₀) lamLo_le_one]
  · exact one_div_le_one_div_of_le (by norm_num) hCt2
  let u1 : PP := ⟨(1, 1), one_pos, one_pos⟩
  obtain ⟨l₂, H⟩ := H (((((( u1, u1), u1), u1), u1), ⟨(κ', Cq⁻¹), hκ', inv_pos.2 hCq0⟩), ⟨(κ' / 16, τ), by positivity, hτ⟩)
  have hε : 0 < min τ 1 / Cq := div_pos (lt_min hτ one_pos) hCq0
  obtain ⟨l₃, hl₃, hsm⟩ := tht_small (Ct ^ 2) (min τ 1 / Cq) hε
  refine ⟨max (max l₁ l₂) (max l₃ (max (1 / τ) 1)), fun ℓ hℓ => ?_⟩
  have hℓ1 : l₁ ≤ ℓ := ((le_max_left _ _).trans (le_max_left _ _)).trans hℓ
  have hℓ2 : l₂ ≤ ℓ := ((le_max_right _ _).trans (le_max_left _ _)).trans hℓ
  have hℓ3 : l₃ ≤ ℓ := ((le_max_left _ _).trans (le_max_right _ _)).trans hℓ
  have hℓ4 : 1 / τ ≤ ℓ := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hℓ
  have hℓ5 : 1 ≤ ℓ := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hℓ
  obtain ⟨M₀, μc, HG⟩ := HG ℓ hℓ1
  -- the counterterm as a function of the number of steps and of the side of the fine torus
  let δm : ℕ → ℕ → ℝ := fun N m => if 1 ≤ N ∧ 0 < m / 5 ^ N ∧ 50 * k.M₁ ∣ m / 5 ^ N ∧ M₀ N ≤ m / 5 ^ N then 2 * μc N (m / 5 ^ N) * Higgs3dCurv.ef ℓ N ^ 2 else 0
  refine ⟨1, M₀, δm, 2 * Cw * Real.exp (-2 * ℓ), fun N m => ?_, fun N hN F hF hCl hPos => ?_⟩
  · have hCw : 0 ≤ Cw := by linarith
    show |if 1 ≤ N ∧ 0 < m / 5 ^ N ∧ 50 * k.M₁ ∣ m / 5 ^ N ∧ M₀ N ≤ m / 5 ^ N then 2 * μc N (m / 5 ^ N) * Higgs3dCurv.ef ℓ N ^ 2 else 0| ≤ _
    split_ifs with hc
    · obtain ⟨c1, c2, c3, c4⟩ := hc
      obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
      haveI : NeZero (m / 5 ^ (n + 1)) := ⟨c2.ne'⟩
      have h := (HG n (m / 5 ^ (n + 1)) c3 c4).1
      rw [ef_sq, abs_mul, abs_mul, abs_two, abs_of_nonneg (show (0 : ℝ) ≤ Real.exp (-2 * ℓ) / 5 ^ (n + 1) by positivity), mul_div_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      linarith
    · rw [abs_zero]; positivity
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  obtain ⟨cX, v, s, hcX, hv1, HO⟩ := h2 F hF hCl hPos n
  refine ⟨fun _ => max 1 cX * Real.exp (Real.exp ℓ * (v : ℝ) * 125 ^ (2 * (n + 1))), v, s, fun q hq => ?_⟩
  obtain ⟨M₁, HM⟩ := HO (q * (50 * k.M₁)) hq
  refine ⟨M₁, fun M _ hj hM1 hM0 => ?_⟩
  obtain ⟨X, bx, x1, x2, x3, x4, x5, x6⟩ := HM M hM1
  obtain ⟨hμc, HP⟩ := HG n M hj hM0
  obtain ⟨κ, g, P, hN, hbx, hGd, hx0, hl0, hμ, he₀, hGB⟩ := HP bx fun i => ⟨(x4 i).1, (x4 i).2.1⟩
  have hB : GeomB g (40 * g.r) := hGB fun z hz y hy => (x5 z hz y hy).2
  have hOX : ObsX (g := g) n X := ⟨x1, fun i => ⟨cX, x2 i⟩, fun i G G' h => x3 i G G' fun q hq => h q fun z hz => by rw [hbx]; exact hq z hz⟩
  obtain ⟨⟨⟨⟨⟨⟨G3, G4⟩, G5⟩, G6⟩, G7⟩, G8⟩, G9⟩ := H M κ g P hGd hx0 (by rw [hl0]; exact hℓ2)
  obtain ⟨L, E, hE⟩ := G3 n hN (40 * g.r) hB X hOX κ'
  have hConv : E.Conv := G6 n hN (40 * g.r) hB X hOX κ' L E hE
  have hIS := G5 n hN (40 * g.r) hB X hOX κ' L E hE
  have hbox : ∀ i, (g.bx i g.N).image (up M g.N) = (bx i).image (up M (n + 1)) := by
    have h : ∀ m, m = n + 1 → ∀ i, (g.bx i m).image (up M m) = (bx i).image (up M (n + 1)) := by
      rintro m rfl i; rw [hbx i]
    exact h g.N hN
  -- the couplings
  obtain ⟨he0, hPw, hthE, hr0⟩ := coup P hGd hK1 hN ℓ hl0 Ct
  have hth : P.tht Ct ≤ min τ 1 / Cq := by rw [hthE]; exact hsm ℓ hℓ3
  have hth' : Cq * P.tht Ct ≤ min τ 1 := by rw [le_div_iff₀ hCq0] at hth; rw [mul_comm]; exact hth
  have hth0 : 0 ≤ P.tht Ct := by rw [hthE]; positivity
  have hth1 : P.tht Ct ≤ 1 := (le_mul_of_one_le_left hth0 hCq).trans (hth'.trans (min_le_right _ _))
  have hr : 1 / τ ≤ (g.r : ℝ) := hℓ4.trans (hr0 hℓ5)
  have hPwt : 1 / τ ≤ P.Pw := by
    rw [hPw]
    exact hℓ4.trans (le_self_pow₀ hℓ5 (by norm_num))
  have hbd := bounds_of (κ₀ := κ' / 16) P hCt2 hκ' hCq hτ hN (fun R _ K L adm P θ a1 a2 a3 a4 a5 => (hS6 R K L).2.2.2.2.2.2.2.2 adm P θ a1 a2 a3 a4 a5) X cX v hOX x2 (fun i => by rw [hbox]; exact (x4 i).2.2)
    L E hE hConv (by rw [hl0]; linarith) he0.le hPwt hr (hth'.trans (min_le_left _ _)) hth1 (G4 n hN (40 * g.r) hB X κ' L E hE) G7
    (G8 n hN (40 * g.r) hB X (fun _ => cX) hOX x2 (inv_le_one_of_one_le₀ hCq) L E hE hConv) (G9 n hN hB E (fun _ => cX) v fun i => by rw [hbox]; exact (x4 i).2.2)
  -- the expectations
  have hx0' : P.p.x₀ * 5 ^ (n + 1) = δ₀ := by
    have a1 : P.p.xh 0 = P.p.x₀ * 5 ^ (n + 1) := congrArg (fun m : ℕ => P.p.x₀ * (5 : ℝ) ^ m) (show g.N - 0 = n + 1 by omega)
    rw [← a1, hx0]
  have hdm : δm (n + 1) (M * 5 ^ (n + 1)) = 2 * P.μ₀ * P.p.e₀ ^ 2 := by
    have a1 : M * 5 ^ (n + 1) / 5 ^ (n + 1) = M := Nat.mul_div_cancel M (by positivity)
    show (if 1 ≤ n + 1 ∧ 0 < M * 5 ^ (n + 1) / 5 ^ (n + 1) ∧ 50 * k.M₁ ∣ M * 5 ^ (n + 1) / 5 ^ (n + 1) ∧ M₀ (n + 1) ≤ M * 5 ^ (n + 1) / 5 ^ (n + 1) then 2 * μc (n + 1) (M * 5 ^ (n + 1) / 5 ^ (n + 1)) * Higgs3dCurv.ef ℓ (n + 1) ^ 2 else 0) = _
    rw [a1, if_pos ⟨by omega, NeZero.pos M, hj, hM0⟩, hμ, he₀]
  obtain ⟨e0, e1, e01⟩ := x6 δ₀ ℓ (δm (n + 1) (M * 5 ^ (n + 1))) hδ₀
  have hI : ∀ G : (Pl (5 * side M n) → ℝ) → ℂ, int0 (n := 5 * side M n) (NewLeanP5.cf δ₀ ℓ hδ₀ (n + 1) (δm (n + 1) (M * 5 ^ (n + 1)))).γ (NewLeanP5.cf δ₀ ℓ hδ₀ (n + 1) (δm (n + 1) (M * 5 ^ (n + 1)))).lam
      (NewLeanP5.cf δ₀ ℓ hδ₀ (n + 1) (δm (n + 1) (M * 5 ^ (n + 1)))).ρ0 (δm (n + 1) (M * 5 ^ (n + 1))) G = int0 (n := 5 * side M n) P.p.e₀ (lamR * P.p.e₀ ^ 2) (P.p.x₀ / P.p.e₀) (2 * P.μ₀ * P.p.e₀ ^ 2) G := by
    intro G
    show int0 (n := 5 * side M n) (Higgs3dCurv.ef ℓ (n + 1)) (Higgs3dCurv.lamf ℓ (n + 1)) (Real.sqrt (Higgs3dCurv.rhof2 δ₀ ℓ (n + 1))) (δm (n + 1) (M * 5 ^ (n + 1))) G = _
    rw [hdm, lamf_eq, rho_eq δ₀ ℓ hδ₀ (n + 1) P.p.x₀ hx0', he₀]
  have i0 := hIS ∅
  have i1 := hIS {0}
  have i2 := hIS {1}
  have i3 := hIS univ
  simp only [prod_empty, prod_singleton, Fin.prod_univ_two] at i0 i1 i2 i3
  refine ⟨P.cmp n (40 * g.r) hB, E, hConv, ?_, fun i => ?_, fun z hz y hy => ?_, ?_, ?_, ?_⟩
  · have hcm : P.cmB (fun _ => cX) v = fun _ => max 1 cX * Real.exp (Real.exp ℓ * (v : ℝ) * 125 ^ (2 * (n + 1))) := by
      funext i; unfold RPar.cmB; rw [hl0, hN]
    rw [← hcm, ← hx0]; exact hbd
  · show ((g.bx i g.N).image (up M g.N)).card ≤ v
    rw [hbox]; exact (x4 i).2.2
  · have hz' : z ∈ (g.bx 0 g.N).image (up M g.N) := hz
    have hy' : y ∈ (g.bx 1 g.N).image (up M g.N) := hy
    rw [hbox] at hz' hy'
    exact (x5 z hz' y hy').1
  · rw [← i0, ← i1, ← hI, ← hI]; exact e0
  · rw [← i0, ← i2, ← hI, ← hI]; exact e1
  · rw [← i0, ← i3, ← hI, ← hI]; exact e01

/-- **Theorem A.** -/
def TheoremA [LamR] : Prop := ∃ δbar : ℝ, 0 < δbar ∧ δbar ≤ (10 : ℝ) ^ (-399 : ℤ) ∧ ∀ (δ₀ : ℝ) (hδ : 0 < δ₀), δ₀ ≤ δbar → ∃ j : ℕ, 0 < j ∧ Even j ∧ ∃ μ K ν κ₀ η : ℝ, 0 < μ ∧ 0 < ν ∧ 0 < κ₀ ∧ 0 < η ∧
  ∀ (D : ℕ) (ε : ℝ), 0 < ε → ∃ ℓmin : ℝ, ∀ ℓ : ℝ, ℓmin ≤ ℓ → ShipMain.GasExpansion δ₀ hδ ℓ j μ K ν κ₀ η ε D

/-- **Theorem A from the two printed inputs.** -/
theorem theoremA [LamR] (hS : LitScalar) (hG : LitGauge) : TheoremA := by
  obtain ⟨δbar, h0, h1, h⟩ := sectionsEx hS hG flowHF goodEx obsLaw expEx locThm intThm convT formH thmCThm priceC
  refine ⟨δbar, h0, h1, fun δ₀ hδ hle => ?_⟩
  obtain ⟨j, hj, hev, μ, Λ, Kd, ν, κ', Cq, κ₀, η, hμ, hμΛ, hΛ, hν, hκ', hCq, hκ₀, hκ₀', hη, hη', hU⟩ := h δ₀ hδ hle
  refine ⟨j, hj, hev, μ / Λ, Λ * Kd, ν, κ₀, η, div_pos hμ (lt_of_lt_of_le one_pos hΛ), hν, hκ₀, hη, fun D ε hε => ?_⟩
  obtain ⟨τ, hτ, hG⟩ := gasExpansion_of_unitScale (Kd := Kd) hμ hμΛ hΛ hν hκ' hCq hκ₀ hκ₀' hη hη' hε D
  obtain ⟨ℓmin, hℓ⟩ := hU τ hτ
  exact ⟨ℓmin, fun ℓ h => hG δ₀ hδ ℓ j (hℓ ℓ h)⟩

/-- Theorem A gives the mass gap (the library: Section 2 and Appendices A and B of the paper). -/
theorem gap_of_theoremA [LamR] (h : TheoremA) : Higgs3dCurv.GoalStatement := by
  obtain ⟨δbar, h0, h1, H⟩ := h
  exact ShipMain.continuum_mass_gap_of_gas_expansion δbar h0 h1 H

end

end PaperLean

#print axioms PaperLean.theoremA
#print axioms PaperLean.gap_of_theoremA
