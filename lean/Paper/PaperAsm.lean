import PaperTopG
import PaperMinProof
import PaperSixE
import PaperGoodOfBounds
import PaperTheoremB
import PaperRegAllF

/-!
# The final assembly: Theorem A from the statements of Section 6 and of the last part

`TG` : the common form of the lemmas after the flow with a general parameter; `TG.and` : two such lemmas hold together. `gasExpansion_of_unitScale`, `mass_gap_of_sections` : Sections 7 and 10. `massGap` : the mass gap from the printed inputs and the statements that the last part gives.
-/

set_option autoImplicit false

open Finset MeasureTheory Matrix
open scoped BigOperators Classical
open NewLeanP5 ShipGas

namespace PaperLean

noncomputable section

/-! ## Sections 7 and 10 -/

/-- **Theorem A from the facts at unit scale** (Sections 7 and 10). -/
theorem gasExpansion_of_unitScale [LamR] {μ Λ Kd ν κ' Cq κ₀ η ε : ℝ} (hμ : 0 < μ) (hμΛ : μ ≤ Λ) (hΛ : 1 ≤ Λ) (hν : 0 < ν) (hκ' : 0 < κ')
    (hCq : 1 ≤ Cq) (hκ₀ : 0 < κ₀) (hκ₀' : κ₀ ≤ κ' / 16) (hη : 0 < η) (hη' : η ≤ 1 / 2) (hε : 0 < ε) (D : ℕ) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ (δ₀ : ℝ) (hδ : 0 < δ₀) (ℓ : ℝ) (j : ℕ), UnitScale δ₀ hδ ℓ j μ Λ Kd ν κ' Cq κ₀ η τ →
      ShipMain.GasExpansion δ₀ hδ ℓ j (μ / Λ) (Λ * Kd) ν κ₀ η ε D := by
  obtain ⟨τ, hτ, hG⟩ := goodOfBounds (Kd := Kd) hμ hμΛ hΛ hν hκ' hCq hκ₀ hκ₀' hη hη' hε D
  refine ⟨τ, hτ, fun δ₀ hδ ℓ j hU => ⟨?_⟩⟩
  obtain ⟨N₀, M₀, δm, Cm, hct, hU⟩ := hU
  refine ⟨N₀, M₀, δm, Cm, hct, fun N hN F hF hCl hPos => ?_⟩
  obtain ⟨cm, v, s, hq⟩ := hU N hN F hF hCl hPos
  refine ⟨cm, v, s, fun q hqs => ?_⟩
  obtain ⟨M₁, hM⟩ := hq q hqs
  refine ⟨M₁, fun M _ hj h1 h0 => ?_⟩
  obtain ⟨K, E, hC, hB, hv, hd, e0, e1, e01⟩ := hM M hj h1 h0
  obtain ⟨a, len, hGood⟩ := hG M K E cm hC hB
  have hpd : E.Hs.PosDef := posDef_of_floor hμ hB.symm hB.floor
  have hΛ0 : 0 < Λ := lt_of_lt_of_le one_pos hΛ
  have key : ∀ B : Finset (Fin 2), (∑ σ ∈ K.fam B, E.intStr σ) / ∑ σ ∈ K.fam ∅, E.intStr σ =
      ZB D (Λ⁻¹ • E.Hs) (psupp K) (prem K) (E.phiR Λ) B / ZB D (Λ⁻¹ • E.Hs) (psupp K) (prem K) (E.phiR Λ) ∅ := by
    intro B
    rw [ZB_rescale E hΛ0 hpd, ZB_rescale E hΛ0 hpd, theoremB M K E hC hpd D B, theoremB M K E hC hpd D ∅]
    refine mul_div_mul_left _ _ ?_
    have hZ := gauss_pos hpd
    exact_mod_cast (mul_pos (Real.exp_pos _) hZ).ne'
  refine ⟨M, inferInstance, Piece K, inferInstance, Λ⁻¹ • E.Hs, psupp K, prem K, E.phiR Λ, a, len, hGood, hv, hd, ?_, ?_, ?_⟩
  · rw [e0]; exact key {0}
  · rw [e1]; exact key {1}
  · rw [e01]; exact key univ

/-- **What is left of the paper after Sections 7 and 10**: for every small `δ₀` there are an even `j` and constants such that for every size `τ` the facts at unit scale hold for all large `ℓ`. -/
def Sections2347 [LamR] (δbar : ℝ) : Prop :=
  ∀ (δ₀ : ℝ) (hδ : 0 < δ₀), δ₀ ≤ δbar → ∃ j : ℕ, 0 < j ∧ Even j ∧ ∃ μ Λ Kd ν κ' Cq κ₀ η : ℝ,
    0 < μ ∧ μ ≤ Λ ∧ 1 ≤ Λ ∧ 0 < ν ∧ 0 < κ' ∧ 1 ≤ Cq ∧ 0 < κ₀ ∧ κ₀ ≤ κ' / 16 ∧ 0 < η ∧ η ≤ 1 / 2 ∧
      ∀ τ : ℝ, 0 < τ → ∃ ℓmin : ℝ, ∀ ℓ : ℝ, ℓmin ≤ ℓ → UnitScale δ₀ hδ ℓ j μ Λ Kd ν κ' Cq κ₀ η τ

/-- the mass gap from what is left. -/
theorem mass_gap_of_sections [LamR] (h : ∃ δbar : ℝ, 0 < δbar ∧ δbar ≤ (10 : ℝ) ^ (-399 : ℤ) ∧ Sections2347 δbar) :
    Higgs3dCurv.GoalStatement := by
  obtain ⟨δbar, h0, h1, hS⟩ := h
  refine ShipMain.continuum_mass_gap_of_gas_expansion δbar h0 h1 fun δ₀ hδ hle => ?_
  obtain ⟨j, hj, hev, μ, Λ, Kd, ν, κ', Cq, κ₀, η, hμ, hμΛ, hΛ, hν, hκ', hCq, hκ₀, hκ₀', hη, hη', hU⟩ := hS δ₀ hδ hle
  refine ⟨j, hj, hev, μ / Λ, Λ * Kd, ν, κ₀, η, div_pos hμ (lt_of_lt_of_le one_pos hΛ), hν, hκ₀, hη, fun D ε hε => ?_⟩
  obtain ⟨τ, hτ, hG⟩ := gasExpansion_of_unitScale (Kd := Kd) hμ hμΛ hΛ hν hκ' hCq hκ₀ hκ₀' hη hη' hε D
  obtain ⟨ℓmin, hℓ⟩ := hU τ hτ
  exact ⟨ℓmin, fun ℓ h => hG δ₀ hδ ℓ j (hℓ ℓ h)⟩

/-! ## the common form with a general parameter -/

/-- the common form `TPre` with a parameter `θ` in place of the two numbers. -/
def TG [LamR] (Θ : Type) (C : ∀ (_A : RBase) (_K _cR _Ct : ℝ) (_θ : Θ) {M κ : ℕ} [NeZero M] {g : Geom M κ} (_P : RPar g), Prop) : Prop :=
  ∀ (δ Mc gM : ℝ) (k : MinC), 0 < δ → 1 ≤ Mc → 0 < gM → gM ≤ 1 → MinF1 δ Mc gM k → MinF3 δ Mc gM k → MinHol δ Mc k → ∃ γ₀ : ℝ, 0 < γ₀ ∧
    ∀ A : RBase, A.OK → A.δ = δ → A.Mc = Mc → A.gM = gM → A.k = k → A.γ ≤ γ₀ → ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∀ K : ℝ, K₀ ≤ K → ∃ cR₀ : ℝ, 0 < cR₀ ∧ ∀ cR : ℝ, 0 < cR → cR ≤ cR₀ → ∃ η₀ : ℝ, 0 < η₀ ∧
      ∀ δ₀ : ℝ, 0 < δ₀ → δ₀ ≤ η₀ → ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ Ct : ℝ, C₀ ≤ Ct → ∀ θ : Θ, ∃ l₀ : ℝ, ∀ (M κ : ℕ) [NeZero M] (g : Geom M κ) (P : RPar g), P.Good A K cR η₀ → P.p.xh 0 = δ₀ → l₀ ≤ P.LL 0 → C A K cR Ct θ P

/-- two positive numbers. -/
abbrev PP : Type := {p : ℝ × ℝ // 0 < p.1 ∧ 0 < p.2}

theorem TPre.tg [LamR] {C : ∀ (_A : RBase) (_K _cR _Ct _a _b : ℝ) {M κ : ℕ} [NeZero M] {g : Geom M κ} (_P : RPar g), Prop} (h : TPre C) :
    TG PP fun A K cR Ct θ => fun {_ _} _ {_} P => C A K cR Ct θ.1.1 θ.1.2 P := by
  intro δ Mc gM k hδ hMc h0 h1 F1 F3 hol
  obtain ⟨γ₀, a1, H⟩ := h δ Mc gM k hδ hMc h0 h1 F1 F3 hol
  refine ⟨γ₀, a1, fun A hA e1 e2 e3 e4 hγ => ?_⟩
  obtain ⟨K₀, a2, H⟩ := H A hA e1 e2 e3 e4 hγ
  refine ⟨K₀, a2, fun K hK => ?_⟩
  obtain ⟨c₀, a3, H⟩ := H K hK
  refine ⟨c₀, a3, fun cR hc hc' => ?_⟩
  obtain ⟨η₀, a4, H⟩ := H cR hc hc'
  refine ⟨η₀, a4, fun δ₀ hd hd' => ?_⟩
  obtain ⟨C₀, a5, H⟩ := H δ₀ hd hd'
  exact ⟨C₀, a5, fun Ct hCt θ => H Ct hCt θ.1.1 θ.1.2 θ.2.1 θ.2.2⟩

theorem TG.and [LamR] {Θ₁ Θ₂ : Type} {C₁ : ∀ (_A : RBase) (_K _cR _Ct : ℝ) (_θ : Θ₁) {M κ : ℕ} [NeZero M] {g : Geom M κ} (_P : RPar g), Prop}
    {C₂ : ∀ (_A : RBase) (_K _cR _Ct : ℝ) (_θ : Θ₂) {M κ : ℕ} [NeZero M] {g : Geom M κ} (_P : RPar g), Prop} (h₁ : TG Θ₁ C₁) (h₂ : TG Θ₂ C₂) :
    TG (Θ₁ × Θ₂) fun A K cR Ct θ => fun {_ _} _ {_} P => C₁ A K cR Ct θ.1 P ∧ C₂ A K cR Ct θ.2 P := by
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
  have h4 := lt_min a4 b4
  refine ⟨min η₁ η₂, h4, fun δ₀ hd hd' => ?_⟩
  obtain ⟨C₁', a5, H₁⟩ := H₁ δ₀ hd (hd'.trans (min_le_left _ _))
  obtain ⟨C₂', b5, H₂⟩ := H₂ δ₀ hd (hd'.trans (min_le_right _ _))
  refine ⟨max C₁' C₂', a5.trans (le_max_left _ _), fun Ct hCt θ => ?_⟩
  obtain ⟨l₁, H₁⟩ := H₁ Ct ((le_max_left _ _).trans hCt) θ.1
  obtain ⟨l₂, H₂⟩ := H₂ Ct ((le_max_right _ _).trans hCt) θ.2
  exact ⟨max l₁ l₂, fun M κ _ g P hP hx hl => ⟨H₁ M κ g P (hP.mono h4 (min_le_left _ _)) hx ((le_max_left _ _).trans hl), H₂ M κ g P (hP.mono h4 (min_le_right _ _)) hx ((le_max_right _ _).trans hl)⟩⟩

/-! ## small facts -/

/-- a function that is local for a rate is local for every smaller rate. -/
theorem Loc.rate [LamR] {M N : ℕ} [NeZero M] {p : Par M N} {g g' cD : ℝ} {l : ℕ} {f : Si (side M l) → FF M N → ℂ} {B : ℝ} (h : Loc p g cD l f B) (hg : g' ≤ g) : Loc p g' cD l f B :=
  { h with
    bd := fun s hs F hF hb x => h.bd s (fun q q' T => (hs q q' T).trans (by
      have h1 : 0 ≤ s.wt q' T := zero_le_one.trans (s.one_le q' T)
      refine mul_le_mul_of_nonneg_right ?_ h1
      rw [one_mul, one_mul]
      refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hg (by positivity)) (Nat.cast_nonneg _)))) F hF hb x }

theorem flowA_of [LamR] (δ Mc gM : ℝ) (k : MinC) {g cD Cw ε₁ Pm γ : ℝ} (hε : 0 < ε₁) (hP : 1 ≤ Pm) (hγ : γ ≤ g)
    (H : ∀ (M N : ℕ) [NeZero M] (p : Par M N) (P₀ : ℕ → ℝ), (∀ h, h < N → p.StepOK δ Mc k cD h (P₀ h) ∧ Pm ≤ P₀ h ∧ P₀ h ^ 3 * p.ek h ≤ ε₁) →
      ∃ μ₀ : ℝ, |μ₀| ≤ Cw ∧ p.mm μ₀ 0 = 0 ∧ ∀ h, h ≤ N → Loc p g cD h (p.WW μ₀ h) Cw ∧ ‖p.mm μ₀ h‖ ≤ Cw * 25 ^ (N - h)) : FlowA ⟨δ, Mc, gM, k, γ, cD, Cw⟩ := by
  refine ⟨ε₁, Pm, hε, hP, fun M N _ p P₀ h => ?_⟩
  obtain ⟨μ₀, h1, h2, h3⟩ := H M N p P₀ h
  exact ⟨μ₀, h1, h2, fun i hi => ⟨(h3 i hi).1.rate hγ, (h3 i hi).2⟩⟩

/-- the smallness of the factor of one label difference. -/
theorem tht_small (C ε : ℝ) (hε : 0 < ε) : ∃ l₀ : ℝ, 1 ≤ l₀ ∧ ∀ l : ℝ, l₀ ≤ l → C * (Real.exp (-l) ^ (1 / 3 : ℝ) * l ^ 4) ≤ ε := by
  have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 4).const_mul (|C| * 81)
  rw [mul_zero] at h1
  obtain ⟨x₀, hx⟩ := Filter.eventually_atTop.1 (h1.eventually (gt_mem_nhds hε))
  refine ⟨max 1 (3 * x₀), le_max_left _ _, fun l hl => ?_⟩
  have h2 := hx (l / 3) (by have := (le_max_right 1 (3 * x₀)).trans hl; linarith)
  have hl1 : 1 ≤ l := (le_max_left _ _).trans hl
  have h3 : Real.exp (-l) ^ (1 / 3 : ℝ) = Real.exp (-(l / 3)) := by rw [← Real.exp_mul]; congr 1; ring
  rw [h3]
  have h4 : |C| * 81 * ((l / 3) ^ 4 * Real.exp (-(l / 3))) = |C| * (Real.exp (-(l / 3)) * l ^ 4) := by ring
  rw [h4] at h2
  exact (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)).trans h2.le

/-! ## one torus -/

section Torus

variable {M κ : ℕ} [NeZero M] {g : Geom M κ} (P : RPar g) {n : ℕ} {hB : GeomB g (40 * g.r)}

/-- **the bounds of Section 10 on one torus**, from the statements of the last part. -/
theorem bounds_of [LamR] {A : RBase} {K Ct κ' Cq κ₀ τ : ℝ} (hCt : 2 ≤ Ct) (hκ' : 0 < κ') (hCq : 1 ≤ Cq) (hτ : 0 < τ) (hN : g.N = n + 1)
    (hS6 : ∀ (R : ℕ) [NeZero R] (K : Comps R) (L : Local K) (adm : Finset K.C → (A0Var R → ℝ) → (∀ c, K.Om c) → Prop) (P θ : ℝ), 0 ≤ P → 0 ≤ θ → θ ≤ 1 → IsAdm K P adm → L.Hyp adm P (4 * Ct) θ (A.γ / 4000) 1 →
        (∀ A, A.Nonempty → ∀ x, (∀ u ∈ lab A, |x u| ≤ P) → |Sec6.dRes L A x| ≤ (Cq * θ) ^ A.card * Real.exp (-κ' * (treeLen A : ℝ))) ∧
        ∀ σ q A, K.Sep σ → K.IsTie σ q A → ∀ x w, adm σ x w → (∀ u ∈ lab A, |x u| ≤ P) →
          |Sec6.dTie L κ' q A (K.hit σ q) x w| ≤ Cq ^ q.card * (Cq * θ) ^ A.card * Real.exp (-κ' * (treeLen (q ∪ A) : ℝ)))
    (X : Fin 2 → (Pl (5 * side M n) → ℝ) → ℂ) (cX : ℝ) (v : ℕ) (hX : ObsX (g := g) n X) (hXc : ∀ i F, ‖X i F‖ ≤ cX) (hv : ∀ i, ((g.bx i g.N).image (up M g.N)).card ≤ v)
    (L : Local (P.cmp n (40 * g.r) hB)) (E : Expo (P.cmp n (40 * g.r) hB)) (hE : IsExp P n A.γ K P.Pw κ' Ct X L E) (hConv : E.Conv)
    (hl0 : 0 ≤ P.LL 0) (he : 0 ≤ P.p.eh 0) (hPw : 1 / τ ≤ P.Pw) (hr : 1 / τ ≤ (g.r : ℝ)) (hth : Cq * P.tht Ct ≤ τ) (hth1 : P.tht Ct ≤ 1)
    (H4 : IsAdm (P.cmp n (40 * g.r) hB) (P.PL Ct) (admF P n K (P.PL Ct)) ∧ L.Hyp (admF P n K (P.PL Ct)) (P.PL Ct) (4 * Ct) (P.tht Ct) (A.γ / 4000) 1 ∧
      ∀ σ, (P.cmp n (40 * g.r) hB).Sep σ → ∀ x w, (∀ c ∈ σ, E.Phi c x (w c) ≠ 0) → admF P n K (P.PL Ct) σ x w)
    (H7 : P.HsF.IsSymm ∧ (∀ y : A0Var M → ℝ, lamLo * P.p.xh 0 ^ 2 / 150 * (y ⬝ᵥ y) ≤ y ⬝ᵥ (P.HsF *ᵥ y)) ∧ (∀ y : A0Var M → ℝ, y ⬝ᵥ (P.HsF *ᵥ y) ≤ Ct * (y ⬝ᵥ y)) ∧
      ∀ u v, |P.HsF⁻¹ u v| ≤ Ct * Real.exp (-(1 / Ct) * (RecB.GenPK80.GTiIface.dVar u v : ℝ)))
    (H8 : (∀ σ q B, (P.cmp n (40 * g.r) hB).Sep σ → (P.cmp n (40 * g.r) hB).IsTie σ q B → ∀ x w, admF P n K (P.PL Ct) σ x w → (∀ u ∈ lab B, |x u| ≤ P.PL Ct) →
        |E.gT q B ((P.cmp n (40 * g.r) hB).hit σ q) x w| ≤ Cq⁻¹⁻¹ ^ q.card * (Cq⁻¹⁻¹ * P.tht Ct) ^ B.card * Real.exp (-κ' * (treeLen (q ∪ B) : ℝ))) →
      ∀ σ, (P.cmp n (40 * g.r) hB).Sep σ → ∀ lam : ℝ, 1 ≤ lam → lam ≤ 1 + 2 / Ct →
        pinMass E.Hs (lab ((P.cmp n (40 * g.r) hB).WW σ)) ((P.cmp n (40 * g.r) hB).HH σ) lam (fun x => ∏ c ∈ σ, E.fc c x) ≤
          (∏ c ∈ σ, ∏ i ∈ c.1.mks, max 1 cX) * Real.exp (-(∑ h ∈ range g.N, lamLo * (15 / 56000) * P.pk (h + 1) ^ 2 * nor P n σ h) - lamLo * P.p.xh 0 ^ 2 / 600 * P.Pw ^ 2 * (flF P n σ).card + Ct ^ 12 * costF P n σ))
    (H9 : (∀ σ, (P.cmp n (40 * g.r) hB).Sep σ → ∀ lam : ℝ, 1 ≤ lam → lam ≤ 1 + 2 / Ct →
        pinMass E.Hs (lab ((P.cmp n (40 * g.r) hB).WW σ)) ((P.cmp n (40 * g.r) hB).HH σ) lam (fun x => ∏ c ∈ σ, E.fc c x) ≤
          (∏ c ∈ σ, ∏ i ∈ c.1.mks, max 1 cX) * Real.exp (-(∑ h ∈ range g.N, lamLo * (15 / 56000) * P.pk (h + 1) ^ 2 * nor P n σ h) - lamLo * P.p.xh 0 ^ 2 / 600 * P.Pw ^ 2 * (flF P n σ).card + Ct ^ 12 * costF P n σ)) →
      ∃ (pc : (P.cmp n (40 * g.r) hB).C → ℝ) (len : (P.cmp n (40 * g.r) hB).C → ℕ), (∀ c, 0 ≤ pc c) ∧
        (∀ σ, (P.cmp n (40 * g.r) hB).Sep σ → ∀ lam : ℝ, 1 ≤ lam → lam ≤ 1 + 2 * (1 / Ct) → pinMass E.Hs (lab ((P.cmp n (40 * g.r) hB).WW σ)) ((P.cmp n (40 * g.r) hB).HH σ) lam (fun x => ∏ c ∈ σ, E.fc c x) ≤ ∏ c ∈ σ, ((∏ i ∈ (P.cmp n (40 * g.r) hB).mark c, P.cmB (fun _ => cX) v i) * pc c)) ∧
        (∀ c, ∃ G : Finset (Cube M × Cube M), ∑ e ∈ G, dT e.1 e.2 ≤ len c ∧ ∀ z ∈ (P.cmp n (40 * g.r) hB).S c, ∀ y ∈ (P.cmp n (40 * g.r) hB).S c, Relation.ReflTransGen (fun s t => (s, t) ∈ G ∨ (t, s) ∈ G) z y) ∧
        ∀ z : Cube M, ∑ c with z ∈ (P.cmp n (40 * g.r) hB).S c, pc c * (1 + 2 * (1 / Ct)) ^ (2 * ((P.cmp n (40 * g.r) hB).W c).card) * Real.exp (κ₀ * ((((P.cmp n (40 * g.r) hB).S c).card : ℝ) + (len c : ℝ))) ≤ τ) :
    E.Bounds (lamLo * P.p.xh 0 ^ 2 / 150) Ct Ct (1 / Ct) κ' Cq κ₀ (1 / Ct) τ (P.cmB (fun _ => cX) v) := by
  have hCt0 : 0 < Ct := by linarith
  have hCq0 : 0 < Cq := by linarith
  have hPw0 : 0 ≤ P.Pw := by unfold RPar.Pw; positivity
  have hPL : P.Pw ≤ P.PL Ct := by unfold RPar.PL; nlinarith
  have hPL0 : 0 ≤ P.PL Ct := hPw0.trans hPL
  have hth0 : 0 ≤ P.tht Ct := by unfold RPar.tht; positivity
  obtain ⟨hA, hH, hadm⟩ := H4
  obtain ⟨hres, htie⟩ := hS6 M _ L _ _ _ hPL0 hth0 hth1 hA hH
  have hII : Cq⁻¹⁻¹ = Cq := inv_inv Cq
  have hT : ∀ σ q B, (P.cmp n (40 * g.r) hB).Sep σ → (P.cmp n (40 * g.r) hB).IsTie σ q B → ∀ x w, admF P n K (P.PL Ct) σ x w → (∀ u ∈ lab B, |x u| ≤ P.PL Ct) →
      |E.gT q B ((P.cmp n (40 * g.r) hB).hit σ q) x w| ≤ Cq⁻¹⁻¹ ^ q.card * (Cq⁻¹⁻¹ * P.tht Ct) ^ B.card * Real.exp (-κ' * (treeLen (q ∪ B) : ℝ)) := by
    intro σ q B h1 h2 x w h3 h4
    rw [hE.gT, hII]
    exact htie σ q B h1 h2 x w h3 h4
  obtain ⟨pc, len, p1, p2, p3, p4⟩ := H9 (H8 hT)
  refine { symm := ?_, floor := ?_, ceil := ?_, decay := ?_, P_large := ?_, sep_far := ?_, small := ?_, cm_nonneg := ?_, comps := ⟨pc, len, p1, p2, p3, p4⟩ }
  · rw [hE.Hs]; exact H7.1
  · rw [hE.Hs]; exact H7.2.1
  · rw [hE.Hs]; exact H7.2.2.1
  · rw [hE.Hs]; exact H7.2.2.2
  · rw [hE.Pw_eq]; exact hPw
  · intro c c' h z hz y hy
    have h1 : g.r < dT z y := h z hz y hy
    exact hr.trans (by exact_mod_cast h1.le)
  · refine ⟨Cq * P.tht Ct, mul_nonneg hCq0.le hth0, hth, fun B hBn x hx => ?_, fun σ q B h1 h2 x w h3 h4 => ?_⟩
    · rw [hE.gR]
      refine hres B hBn x fun u hu => (hx u hu).trans ?_
      rw [hE.Pw_eq]; exact hPL
    · rw [hE.gT]
      refine htie σ q B h1 h2 x w (hadm σ h1 x w h3) fun u hu => (h4 u hu).trans ?_
      rw [hE.Pw_eq]; exact hPL
  · intro i
    unfold RPar.cmB
    exact mul_nonneg (zero_le_one.trans (le_max_left _ _)) (Real.exp_pos _).le

end Torus

/-! ## the couplings of the last level -/

theorem ef_sq (ℓ : ℝ) (N : ℕ) : Higgs3dCurv.ef ℓ N ^ 2 = Real.exp (-2 * ℓ) / 5 ^ N := by
  unfold Higgs3dCurv.ef
  rw [div_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul]
  congr 2; push_cast; ring

theorem lamf_eq [LamR] (ℓ : ℝ) (N : ℕ) : Higgs3dCurv.lamf ℓ N = lamR * Higgs3dCurv.ef ℓ N ^ 2 := by
  rw [ef_sq]; unfold Higgs3dCurv.lamf; ring

theorem rho_eq (δ₀ ℓ : ℝ) (hδ : 0 < δ₀) (N : ℕ) (x₀ : ℝ) (hx : x₀ * 5 ^ N = δ₀) : Real.sqrt (Higgs3dCurv.rhof2 δ₀ ℓ N) = x₀ / Higgs3dCurv.ef ℓ N := by
  have h5 : (0 : ℝ) < 5 ^ N := by positivity
  have hx0 : 0 < x₀ := by by_contra h; push Not at h; nlinarith
  have he : 0 < Higgs3dCurv.ef ℓ N := by unfold Higgs3dCurv.ef; positivity
  have h1 : Higgs3dCurv.rhof2 δ₀ ℓ N = (x₀ / Higgs3dCurv.ef ℓ N) ^ 2 := by
    rw [div_pow, ef_sq, ← hx]
    unfold Higgs3dCurv.rhof2
    rw [show (-2 * ℓ : ℝ) = -(2 * ℓ) by ring, Real.exp_neg]
    have h2 := (Real.exp_pos (2 * ℓ)).ne'
    field_simp
  rw [h1, Real.sqrt_sq (by positivity)]

theorem ten_le : (10 : ℝ) ^ (-399 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)

/-- the couplings, the window, the factor of one label difference and the separation, in terms of `ℓ`. -/
theorem coup [LamR] {M κ : ℕ} [NeZero M] {g : Geom M κ} (P : RPar g) {A : RBase} {K cR η : ℝ} (hGd : P.Good A K cR η) (hK1 : 1 ≤ K) {n : ℕ} (hN : g.N = n + 1) (ℓ : ℝ) (hl0 : P.LL 0 = ℓ) (Ct : ℝ) :
    0 < P.p.eh 0 ∧ P.Pw = ℓ ^ 4 ∧ P.tht Ct = Ct ^ 2 * (Real.exp (-ℓ) ^ (1 / 3 : ℝ) * ℓ ^ 4) ∧ (1 ≤ ℓ → ℓ ≤ (g.r : ℝ)) := by
  have he := hGd.e_pos
  have he0 : 0 < P.p.eh 0 := by unfold Par.eh; positivity
  have hE0 : P.p.eh 0 = Real.exp (-ℓ) := by
    have h : -Real.log (P.p.eh 0) = ℓ := hl0
    rw [← h, neg_neg, Real.exp_log he0]
  have hPw : P.Pw = ℓ ^ 4 := by unfold RPar.Pw; rw [hl0]
  refine ⟨he0, hPw, ?_, fun hℓ => ?_⟩
  · unfold RPar.tht RPar.PL
    rw [hE0, hPw]; ring
  · have a1 := hGd.rh_low 1 le_rfl (by omega)
    have a2 : (g.r : ℝ) = (P.rh 1 : ℝ) := by rw [hGd.rh_zero.2]
    have a3 : P.LL 0 ≤ P.LL 1 := by
      have b1 : P.p.eh 1 ≤ P.p.eh 0 := by
        unfold Par.eh
        refine mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ?_ (by omega)) he.le
        exact Real.one_le_sqrt.2 (by norm_num)
      have b2 : 0 < P.p.eh 1 := by unfold Par.eh; positivity
      unfold RPar.LL
      exact neg_le_neg (Real.log_le_log b2 b1)
    rw [hl0] at a3
    rw [a2]
    have a4 : P.LL 1 ≤ K * P.LL 1 := le_mul_of_one_le_left (by linarith) hK1
    linarith

/-! ## the theorem -/

set_option maxHeartbeats 3200000 in
/-- **the mass gap**, from the printed inputs of the literature, the flow without regions, and the statements of the last part. -/
theorem massGap [LamR] (hS : LitScalar) (hG : LitGauge) (hF : FlowHF) (h1 : GoodEx) (h2 : ObsLaw) (h3 : ExpEx) (h4 : LocHyp) (h5 : IntSum) (h6 : ConvT) (h7 : FormH)
    (h8 : ThmC0) (h9 : PriceC) : Higgs3dCurv.GoalStatement := by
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
  refine mass_gap_of_sections ⟨min (min η₀ cD) ((10 : ℝ) ^ (-399 : ℤ)), lt_min (lt_min hη₀ f3) (by positivity), min_le_right _ _, fun δ₀ hδ₀ hle => ?_⟩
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

end

end PaperLean

#print axioms PaperLean.massGap
