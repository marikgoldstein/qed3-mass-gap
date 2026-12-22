import PaperNGn

/-!
# `UniformNGuOf`: the uniform estimates with the fourth cumulant of `X₀`, from the bound for large tori

`uniformNGuOf : UniformNGuOf`. The proof is that of `uniformNT` (PaperNtU.lean), copied: the statement `KapX0U`
(in the common form `TPre`) is put into the bundle of the lemmas after the flow with the others, and it is used at
the point `P` of the construction where the fluctuation `FlucAt` is proved (the same `M`, `P`, `hB`). The threshold of
both is `n₀ = max (M₀ N) (max 3 ⌈exp ℓ⌉₊) * 5 ^ N`, so `exp (P.LL 0) = exp ℓ ≤ M`. At `P` we have `P.p.xh 0 = δ₀` and
`P.p.eh 0 = exp (-ℓ)`, so `6 cT (P.p.xh 0)² (P.p.eh 0)²` is the number `k = 6 cT δ₀² (exp (-ℓ))² > 0` of `KapX0At`,
and the coefficients are rewritten with `hcf` as for `FlucAt`. The proven lemmas that `uniformNT` takes as arguments
are those of `mainNT_of`.
-/

set_option autoImplicit false

open Finset MeasureTheory Matrix
open scoped BigOperators Classical ENNReal
open NewLeanP5 ShipGas

namespace PaperLean

noncomputable section

namespace G3NGu

open Higgs3dCurv in
/-- `FlucAt` and `KapX0At` for the same data from one bound per admissible side. -/
theorem flucKap_of [LamR] {δ₀ : ℝ} {hδ : 0 < δ₀} {ℓ : ℝ} {j N : ℕ} {dm : ℕ → ℝ} {n₀ : ℕ} {c₁ kq : ℝ}
    (h : ∀ (n : ℕ) [NeZero n], Admissible j N n → n₀ ≤ n →
      c₁ ≤ HiggsIF.torusExp (ZMod n) (NewLeanP5.cf δ₀ ℓ hδ N (dm n)) (fun ω => (∑ p, wXP N p * ω.1 p) ^ 2) ∧
      kq ≤ HiggsIF.torusExp (ZMod n) (NewLeanP5.cf δ₀ ℓ hδ N (dm n)) (fun ω => (∑ p, wXP N p * ω.1 p) ^ 4)
        - 3 * (HiggsIF.torusExp (ZMod n) (NewLeanP5.cf δ₀ ℓ hδ N (dm n)) (fun ω => (∑ p, wXP N p * ω.1 p) ^ 2)) ^ 2) :
    FlucAt δ₀ hδ ℓ j N dm n₀ c₁ ∧ KapX0At δ₀ hδ ℓ j N dm n₀ kq :=
  ⟨fun n _ h1 h2 => (h n h1 h2).1, fun n _ h1 h2 => (h n h1 h2).2⟩

set_option maxHeartbeats 6400000 in
/-- the proof of `uniformNT` with `KapX0U` in the bundle: `UniformNGx` from the same lemmas and `KapX0U`. -/
theorem uniformNGu_of [LamR] (hS : LitScalar) (hG : LitGauge) (hF : FlowHF) (h1 : GoodEx) (h2 : ObsLaw) (h3 : ExpEx) (h4 : LocHyp) (h5 : IntSum) (h6 : ConvT) (h7 : FormH)
    (h8 : ThmC0) (h9 : PriceC) (hUT : UnitTilt) (hBM : BoundsMono) (hIU : IntSumU) (hRH : RowH) (hMM : MdlMean) (hAS : AvgShift) (hAF : AvgForm) (hAL : AvgLow)
    (hKap : KapX0U) :
    ∃ δbar : ℝ, 0 < δbar ∧ δbar ≤ (10 : ℝ) ^ (-399 : ℤ) ∧ UniformNGx δbar := by
  obtain ⟨cT, hcT, hKT⟩ := hKap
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
  obtain ⟨γ₀, hγ₀, H⟩ := (((((((((TPre.tg h3).and (TPre.tg h4)).and (TPre.tg h5)).and (TPre.tg h6)).and (TPre.tg h7)).and (TPre.tg h8)).and (TPre.tg h9)).and (TPre.tg hIU)).and (TPre.tg hRH)).and (TPre.tg hKT) δ Mc (min g₀ 1) k hδ hMc hgM (min_le_right _ _) F1 F3 hol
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
  obtain ⟨τ₁, m, hτ₁, hm, hGap⟩ := R2.gapAt_of_unit (μ := lamLo * δ₀ ^ 2 / 150) (Λ := Ct) (Kd := Ct) (ν := 1 / Ct) (κ' := κ') (Cq := Cq) (κ₀ := κ' / 16) (η := 1 / Ct)
    (by positivity) (by nlinarith [mul_le_of_le_one_left (sq_nonneg δ₀) lamLo_le_one]) (by linarith) (by positivity) hκ' hCq (by positivity) le_rfl (by positivity) (one_div_le_one_div_of_le (by norm_num) hCt2)
  have hcls : Cls (lamLo * δ₀ ^ 2 / 150) Ct (1 / Ct) κ' Cq (κ' / 16) (1 / Ct) :=
    ⟨by positivity, by nlinarith [mul_le_of_le_one_left (sq_nonneg δ₀) lamLo_le_one], by linarith, by positivity, hκ', hCq, by positivity, le_rfl, by positivity, one_div_le_one_div_of_le (by norm_num) hCt2⟩
  obtain ⟨τ₂, hτ₂, hTilt⟩ := hUT (Kd := Ct) hcls
  obtain ⟨τ, hτ, hτ1, hτ2⟩ : ∃ τ : ℝ, 0 < τ ∧ τ ≤ τ₁ ∧ τ ≤ τ₂ := ⟨min τ₁ τ₂, lt_min hτ₁ hτ₂, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨lA, hAL⟩ := hAL
  obtain ⟨lP, hlP, hPsm⟩ := tht_small 2 1 one_pos
  let u1 : PP := ⟨(1, 1), one_pos, one_pos⟩
  obtain ⟨l₂, H⟩ := H ((((((((( u1, u1), u1), u1), u1), ⟨(κ', Cq⁻¹), hκ', inv_pos.2 hCq0⟩), ⟨(κ' / 16, τ), by positivity, hτ⟩), u1), u1), u1)
  have hε : 0 < min τ 1 / Cq := div_pos (lt_min hτ one_pos) hCq0
  obtain ⟨l₃, hl₃, hsm⟩ := tht_small (Ct ^ 2) (min τ 1 / Cq) hε
  refine ⟨50 * k.M₁, m, 2 * Cw, max (max (max l₁ l₂) (max l₃ (max (1 / τ) 1))) (max lA lP), by omega, ⟨25 * k.M₁, by ring⟩, hm, fun ℓ hℓ' => ?_⟩
  have hℓ : max (max l₁ l₂) (max l₃ (max (1 / τ) 1)) ≤ ℓ := (le_max_left _ _).trans hℓ'
  have hℓA : lA ≤ ℓ := ((le_max_left _ _).trans (le_max_right _ _)).trans hℓ'
  have hℓP : lP ≤ ℓ := ((le_max_right _ _).trans (le_max_right _ _)).trans hℓ'
  have hℓ1 : l₁ ≤ ℓ := ((le_max_left _ _).trans (le_max_left _ _)).trans hℓ
  have hℓ2 : l₂ ≤ ℓ := ((le_max_right _ _).trans (le_max_left _ _)).trans hℓ
  have hℓ3 : l₃ ≤ ℓ := ((le_max_left _ _).trans (le_max_right _ _)).trans hℓ
  have hℓ4 : 1 / τ ≤ ℓ := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hℓ
  have hℓ5 : 1 ≤ ℓ := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hℓ
  obtain ⟨M₀, μc, HG⟩ := HG ℓ hℓ1
  -- the counterterm as a function of the number of steps and of the side of the fine torus
  let δm : ℕ → ℕ → ℝ := fun N m => if 1 ≤ N ∧ 0 < m / 5 ^ N ∧ 50 * k.M₁ ∣ m / 5 ^ N ∧ M₀ N ≤ m / 5 ^ N then 2 * μc N (m / 5 ^ N) * Higgs3dCurv.ef ℓ N ^ 2 else 0
  -- the numbers of the fluctuation
  have hκ0 : 0 < κ' / 16 := by positivity
  let β : ℝ := Real.exp (κ' / 16 / 2) - 1
  have hβ0 : κ' / 16 / 2 ≤ β := by show κ' / 16 / 2 ≤ Real.exp (κ' / 16 / 2) - 1; linarith [Real.add_one_le_exp (κ' / 16 / 2)]
  have hβ : 0 < β := lt_of_lt_of_le (by positivity) hβ0
  have hfac : 1 ≤ 1 + ℓ ^ 4 * Ct := by have : 0 ≤ ℓ ^ 4 * Ct := by positivity
                                       linarith
  let s₀ : ℝ := κ' / 16 / (512 * β * (1 + ℓ ^ 4 * Ct))
  have hs₀ : 0 < s₀ := by show 0 < κ' / 16 / (512 * β * (1 + ℓ ^ 4 * Ct)); positivity
  have hs1 : s₀ ≤ 1 := by
    show κ' / 16 / (512 * β * (1 + ℓ ^ 4 * Ct)) ≤ 1
    rw [div_le_one (by positivity)]
    nlinarith
  have hQ : 16 * β * s₀ * (1 + ℓ ^ 4 * Ct) = κ' / 16 / 32 := by
    show 16 * β * (κ' / 16 / (512 * β * (1 + ℓ ^ 4 * Ct))) * (1 + ℓ ^ 4 * Ct) = κ' / 16 / 32
    have h1 : β ≠ 0 := hβ.ne'
    have h2 : 1 + ℓ ^ 4 * Ct ≠ 0 := by positivity
    field_simp
    ring
  -- the number of the fourth cumulant
  have hkq : 0 < 6 * cT * δ₀ ^ 2 * Real.exp (-ℓ) ^ 2 :=
    mul_pos (mul_pos (mul_pos (by norm_num) hcT) (pow_pos hδ₀ 2)) (pow_pos (Real.exp_pos _) 2)
  refine ⟨3 / 16 * s₀ ^ 2, 6 * cT * δ₀ ^ 2 * Real.exp (-ℓ) ^ 2, by positivity, hkq, ?_⟩
  refine fun N hN => ⟨δm N, max (M₀ N) (max 3 ⌈Real.exp ℓ⌉₊) * 5 ^ N, fun m => ?_, hGap δ₀ hδ₀ ℓ (50 * k.M₁) N (δm N) (M₀ N) fun F hF hCl hPos => ?_, ?_⟩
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
  · obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
    obtain ⟨cX, v, s, hcX, hv1, HO⟩ := h2 F hF hCl hPos n
    refine ⟨fun _ => max 1 cX * Real.exp (Real.exp ℓ * (v : ℝ) * 125 ^ (2 * (n + 1))), v, s, fun q hq => ?_⟩
    obtain ⟨M₁, HM⟩ := HO (q * (50 * k.M₁)) hq
    refine ⟨M₁, fun M _ hj hM1 hM0 => ?_⟩
    obtain ⟨X, bx, x1, x2, x3, x4, x5, x6⟩ := HM M hM1
    obtain ⟨hμc, HP⟩ := HG n M hj hM0
    obtain ⟨κ, g, P, hN, hbx, hGd, hx0, hl0, hμ, he₀, hGB⟩ := HP bx fun i => ⟨(x4 i).1, (x4 i).2.1⟩
    have hB : GeomB g (40 * g.r) := hGB fun z hz y hy => (x5 z hz y hy).2
    have hOX : ObsX (g := g) n X := ⟨x1, fun i => ⟨cX, x2 i⟩, fun i G G' h => x3 i G G' fun q hq => h q fun z hz => by rw [hbx]; exact hq z hz⟩
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨G3, G4⟩, G5⟩, G6⟩, G7⟩, G8⟩, G9⟩, G10⟩, G11⟩, -⟩ := H M κ g P hGd hx0 (by rw [hl0]; exact hℓ2)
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
      rw [← hcm, ← hx0]; exact hBM _ _ _ _ _ _ _ _ _ _ _ _ _ _ hτ hτ1 hbd
    · show ((g.bx i g.N).image (up M g.N)).card ≤ v
      rw [hbox]; exact (x4 i).2.2
    · have hz' : z ∈ (g.bx 0 g.N).image (up M g.N) := hz
      have hy' : y ∈ (g.bx 1 g.N).image (up M g.N) := hy
      rw [hbox] at hz' hy'
      exact (x5 z hz' y hy').1
    · rw [← i0, ← i1, ← hI, ← hI]; exact e0
    · rw [← i0, ← i2, ← hI, ← hI]; exact e1
    · rw [← i0, ← i3, ← hI, ← hI]; exact e01
  · -- the fluctuation and the fourth cumulant, at the same point `P`
    obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
    refine flucKap_of ?_
    intro n' _ hadm hn'
    obtain ⟨q, hq, hq'⟩ := hadm
    haveI : NeZero (q * (50 * k.M₁)) := ⟨by positivity⟩
    generalize hMd : q * (50 * k.M₁) = M at *
    have hj : 50 * k.M₁ ∣ M := ⟨q, by rw [← hMd]; ring⟩
    have h5 : 0 < 5 ^ (n + 1) := by positivity
    have hMM0 : max (M₀ (n + 1)) (max 3 ⌈Real.exp ℓ⌉₊) ≤ M := Nat.le_of_mul_le_mul_right (by rw [← hq']; exact hn') h5
    have hM0 : M₀ (n + 1) ≤ M := (le_max_left _ _).trans hMM0
    have hM3 : 3 ≤ M := ((le_max_left _ _).trans (le_max_right _ _)).trans hMM0
    have hMℓ : Real.exp ℓ ≤ (M : ℝ) := Nat.ceil_le.1 (((le_max_right _ _).trans (le_max_right _ _)).trans hMM0)
    have hMe : Even M := by obtain ⟨a, ha⟩ := hj; exact ⟨25 * k.M₁ * a, by rw [ha]; ring⟩
    obtain rfl : n' = side M (n + 1) := hq'.trans (sideEq M (n + 1)).symm
    -- two boxes of one unit cube each, and constant observables
    obtain ⟨a, ha⟩ := upSurj (M := M) (n + 1) 0
    obtain ⟨b, hb⟩ := upSurj (M := M) (n + 1) (ev M 0)
    let bx : Fin 2 → Finset (Si (side M (n + 1))) := fun i => if i = 0 then {a} else {b}
    have hbi : ∀ i, (bx i).image (up M (n + 1)) = {if i = 0 then (0 : Si M) else ev M 0} := fun i => by
      show (if i = 0 then ({a} : Finset (Si (side M (n + 1)))) else {b}).image (up M (n + 1)) = _
      split_ifs
      · rw [image_singleton, ha]
      · rw [image_singleton, hb]
    have hne : (0 : Si M) ≠ ev M 0 := fun h => by
      haveI : Fact (1 < M) := ⟨by omega⟩
      have h1 := congrFun h 0
      have h2 : (ev M 0) 0 = 1 := Pi.single_eq_same _ _
      rw [h2] at h1
      exact zero_ne_one h1
    obtain ⟨hμc, HP⟩ := HG n M hj hM0
    obtain ⟨κ, g, P, hN', hbx, hGd, hx0, hl0, hμ, he₀, hGB⟩ := HP bx fun i => ⟨by show (if i = 0 then ({a} : Finset (Si (side M (n + 1)))) else {b}).Nonempty; split_ifs <;> exact singleton_nonempty _, by
      rw [hbi i]
      refine ⟨singleton_nonempty _, fun z hz y hy => ?_⟩
      rw [mem_singleton.1 hz, mem_singleton.1 hy]⟩
    have hB : GeomB g (40 * g.r) := hGB fun z hz y hy => by
      rw [hbi 0] at hz
      rw [hbi 1] at hy
      rw [mem_singleton.1 hz, mem_singleton.1 hy]
      exact hne
    let X : Fin 2 → (Pl (5 * side M n) → ℝ) → ℂ := fun _ _ => 1
    have x2 : ∀ i G, ‖X i G‖ ≤ 1 := fun i G => by show ‖(1 : ℂ)‖ ≤ 1; simp
    have hOX : ObsX (g := g) n X := ⟨fun i => measurable_const, fun i => ⟨1, x2 i⟩, fun i G G' _ => rfl⟩
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨G3, G4⟩, G5⟩, G6⟩, G7⟩, G8⟩, G9⟩, G10⟩, G11⟩, G12⟩ := H M κ g P hGd hx0 (by rw [hl0]; exact hℓ2)
    obtain ⟨L, E, hE⟩ := G3 n hN' (40 * g.r) hB X hOX κ'
    have hConv : E.Conv := G6 n hN' (40 * g.r) hB X hOX κ' L E hE
    have hbox : ∀ i, ((g.bx i g.N).image (up M g.N)).card ≤ 1 := by
      have h : ∀ m, m = n + 1 → ∀ i, (g.bx i m).image (up M m) = (bx i).image (up M (n + 1)) := by
        rintro m rfl i; rw [hbx i]
      intro i
      rw [h g.N hN' i, hbi i, card_singleton]
    -- the couplings
    obtain ⟨he0, hPw, hthE, hr0⟩ := coup P hGd hK1 hN' ℓ hl0 Ct
    have hth : P.tht Ct ≤ min τ 1 / Cq := by rw [hthE]; exact hsm ℓ hℓ3
    have hth' : Cq * P.tht Ct ≤ min τ 1 := by rw [le_div_iff₀ hCq0] at hth; rw [mul_comm]; exact hth
    have hth0 : 0 ≤ P.tht Ct := by rw [hthE]; positivity
    have hth1 : P.tht Ct ≤ 1 := (le_mul_of_one_le_left hth0 hCq).trans (hth'.trans (min_le_right _ _))
    have hr : 1 / τ ≤ (g.r : ℝ) := hℓ4.trans (hr0 hℓ5)
    have hPwt : 1 / τ ≤ P.Pw := by
      rw [hPw]
      exact hℓ4.trans (le_self_pow₀ hℓ5 (by norm_num))
    have hbd := bounds_of (κ₀ := κ' / 16) P hCt2 hκ' hCq hτ hN' (fun R _ K L adm P θ a1 a2 a3 a4 a5 => (hS6 R K L).2.2.2.2.2.2.2.2 adm P θ a1 a2 a3 a4 a5) X 1 1 hOX x2 hbox
      L E hE hConv (by rw [hl0]; linarith) he0.le hPwt hr (hth'.trans (min_le_left _ _)) hth1 (G4 n hN' (40 * g.r) hB X κ' L E hE) G7
      (G8 n hN' (40 * g.r) hB X (fun _ => 1) hOX x2 (inv_le_one_of_one_le₀ hCq) L E hE hConv) (G9 n hN' hB E (fun _ => 1) 1 hbox)
    rw [hx0] at hbd
    have hTA : TiltAt E (κ' / 16) := hTilt M (P.cmp n (40 * g.r) hB) E _ hConv (hBM _ _ _ _ _ _ _ _ _ _ _ _ _ _ hτ hτ2 hbd)
    have hx₀ := hGd.x_pos
    have hep := hGd.e_pos
    have hee : P.p.eh 0 = Real.exp (-ℓ) := by
      have h : -Real.log (P.p.eh 0) = ℓ := hl0
      rw [← h, neg_neg, Real.exp_log he0]
    have hePw : P.p.eh 0 * (2 * P.Pw) ≤ 1 := by
      have h1 := hPsm ℓ hℓP
      have h2 : Real.exp (-ℓ) ≤ Real.exp (-ℓ) ^ (1 / 3 : ℝ) := by
        rw [← Real.exp_mul]
        exact Real.exp_le_exp.2 (by linarith)
      rw [hee, hPw]
      have h3 : 0 ≤ ℓ ^ 4 := by positivity
      nlinarith
    have hE1 : P.p.eh 0 ≤ 1 := by rw [hee]; exact Real.exp_le_one_iff.2 (by linarith)
    have hTl := FlP.tilt_mdl (P := P) (n := n) hE.Hs hE.Pw_eq hConv hTA (G10 n hN' (40 * g.r) hB X hOX κ' L E hE) G11 he0 (by rw [hPw]; positivity) hePw hMe (by omega) (r := P.p.eh 0 * s₀ / 2) (s := s₀) (β := β) (by nlinarith) hs₀ (by linarith) hβ.le le_rfl
    rw [hPw, hQ] at hTl
    obtain ⟨-, hmass, -⟩ := hMM (side M (n + 1)) (SuP.cfP P hep hx₀) rfl
    obtain ⟨z, -, hz⟩ := FlP.mean_low (P := P) (n := n) hep hx₀ hmass hMe (by omega) (r := P.p.eh 0 * s₀ / 2) (κ₀ := κ' / 16) (Q := 1 + κ' / 16 / 32) hκ0 (by linarith) (by linarith) hTl
    have hA1 := hAL ℓ hℓA (n + 1) M hMe (by omega) (lamR * P.p.e₀ ^ 2) (P.p.x₀ / P.p.e₀) (2 * P.μ₀ * P.p.e₀ ^ 2) (by positivity) (by positivity) z
    rw [← he₀] at hA1
    have hfin := FlP.sec_low (P := P) (n := n) hMM hAS hAF hep hx₀ hMe hM3 (r := P.p.eh 0 * s₀ / 2) hs₀ (by linarith) hN' z hz hA1
    -- the fourth cumulant at the same point (KapX0U)
    have hK4 := G12 n hN' hB hMe (by rw [hl0]; exact hMℓ) hep hx₀
    have hk4 : 6 * cT * P.p.xh 0 ^ 2 * P.p.eh 0 ^ 2 = 6 * cT * δ₀ ^ 2 * Real.exp (-ℓ) ^ 2 := by
      rw [hx0, hee]
    -- the coefficients of the model
    have hx0' : P.p.x₀ * 5 ^ (n + 1) = δ₀ := by
      have a1 : P.p.xh 0 = P.p.x₀ * 5 ^ (n + 1) := congrArg (fun m : ℕ => P.p.x₀ * (5 : ℝ) ^ m) (show g.N - 0 = n + 1 by omega)
      rw [← a1, hx0]
    have hdm : δm (n + 1) (side M (n + 1)) = 2 * P.μ₀ * P.p.e₀ ^ 2 := by
      rw [sideEq M (n + 1)]
      have a1 : M * 5 ^ (n + 1) / 5 ^ (n + 1) = M := Nat.mul_div_cancel M (by positivity)
      show (if 1 ≤ n + 1 ∧ 0 < M * 5 ^ (n + 1) / 5 ^ (n + 1) ∧ 50 * k.M₁ ∣ M * 5 ^ (n + 1) / 5 ^ (n + 1) ∧ M₀ (n + 1) ≤ M * 5 ^ (n + 1) / 5 ^ (n + 1) then 2 * μc (n + 1) (M * 5 ^ (n + 1) / 5 ^ (n + 1)) * Higgs3dCurv.ef ℓ (n + 1) ^ 2 else 0) = _
      rw [a1, if_pos ⟨by omega, by omega, hj, hM0⟩, hμ, he₀]
    have hcf : NewLeanP5.cf δ₀ ℓ hδ₀ (n + 1) (δm (n + 1) (side M (n + 1))) = SuP.cfP P hep hx₀ := by
      refine cf_ext ?_ ?_ ?_ rfl ?_
      · show Higgs3dCurv.ef ℓ (n + 1) = P.p.e₀
        rw [he₀]
      · show Higgs3dCurv.lamf ℓ (n + 1) = lamR * P.p.e₀ ^ 2
        rw [lamf_eq, he₀]
      · show Real.sqrt (Higgs3dCurv.rhof2 δ₀ ℓ (n + 1)) = P.p.x₀ / P.p.e₀
        rw [rho_eq δ₀ ℓ hδ₀ (n + 1) P.p.x₀ hx0', he₀]
      · exact hdm
    rw [hcf]
    exact ⟨hfin, (le_of_eq hk4.symm).trans hK4⟩

end G3NGu

/-- **the construction with the fourth cumulant** from the two printed inputs and `KapX0U`: the proof of `uniformNT`
with the proven lemmas of `mainNT_of`, and `KapX0U` in the bundle (`G3NGu.uniformNGu_of`). -/
theorem uniformNGuOf [LamR] : UniformNGuOf := fun hS hG hKap =>
  G3NGu.uniformNGu_of hS hG flowHF goodEx obsLaw expEx locThm intThm convT formH thmCThm priceC
    (unitTilt (unitBulk gasBulk) abstOK boundsMono freeLabel) boundsMono intSumU rowH mdlMean avgShift avgForm (avgLow mdlMean) hKap

end

end PaperLean

#print axioms PaperLean.G3NGu.uniformNGu_of
#print axioms PaperLean.uniformNGuOf
