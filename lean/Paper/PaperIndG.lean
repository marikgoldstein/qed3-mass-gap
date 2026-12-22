import PaperIndF

/-!
# `AdmStep` with the norms of the gauge functions

`AdmStepN` : the lemma `AdmStep` of `PaperIndF` with one more clause: as functions of the parameters the values of the gauge function `gam` have norms at most 2 (at live sites `gam` is `e^(-i phs)` with phases of the size `cR`). The labels of a step enter the configuration of the next height multiplied by these phases (`TayReg`).
-/

set_option autoImplicit false

open Finset MeasureTheory Matrix
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

def AdmStepN [LamR] : Prop := RLem fun A K cR => fun {M _} _ {g} P => ∀ h, h < g.N → ∀ (K₁ J : Fam g) (w : Wd M) (s sL : Sys (Si (side M g.N))) (r r' : ℝ) (hr : 0 ≤ r) (hr' : 0 ≤ r') (Y : s.Om → (↥J → Bool) → Yy (side M h)),
  IsFam g (K₁ ∪ J) → Disjoint K₁ J → AdmSys A.γ h s J r hr → AdmSys A.γ (h + 1) (s.prod sL) J r' hr' → P.Adm K cR 1 h s K₁ J w Y → ∀ S, P.ShOK K h K₁ J S →
    ∀ lab : (s.prod sL).Om → Lb (side M h) → ℝ, (∀ ω u, |lab ω u| ≤ 2 * K ^ 2 * P.pk (h + 1)) →
      DBd g.N (h + 1) (s.prod sL) (fun ω => dsZ (n := side M h) (P.p.ep h) fun u => (lab ω u : ℂ)) (fun ω => dsZ' (n := side M h) (P.p.ep h) fun u => (lab ω u : ℂ)) (fun ω => dsB (n := side M h) (P.p.ep h) fun u => (lab ω u : ℂ)) (cR / (40 * A.k.Cm)) →
        ∃ gam : (s.prod sL).Om → (↥J → Bool) → Si (side M (h + 1)) → Circle, (∀ ω k, ∀ x ∈ HO (stK K₁ J k) h, gam ω k x = 1) ∧
          (∀ k x, (s.prod sL).NB x (fun ω => ((gam ω k (prj g.N (h + 1) x) : Circle) : ℂ)) 2) ∧
          P.Adm K cR (1 / 2) (h + 1) (s.prod sL) K₁ J w fun ω k => gY (gam ω k) (P.stepY h K₁ J w Y S (fstO ω) k (lab ω))

theorem admStep_of_N [LamR] (h : AdmStepN) : AdmStep := by
  intro δ Mc gM k h1 h2 h3 h4 h5 h6 h7
  obtain ⟨cH, CH, ν₀, a1, a2, a3, a4, γ₀, a5, H⟩ := h δ Mc gM k h1 h2 h3 h4 h5 h6 h7
  refine ⟨cH, CH, ν₀, a1, a2, a3, a4, γ₀, a5, fun A b1 b2 b3 b4 b5 b6 κ₁ ε b7 b8 => ?_⟩
  obtain ⟨Cd, K₀, c1, c2, H⟩ := H A b1 b2 b3 b4 b5 b6 κ₁ ε b7 b8
  refine ⟨Cd, K₀, c1, c2, fun K hK => ?_⟩
  obtain ⟨cR₀, d1, H⟩ := H K hK
  refine ⟨cR₀, d1, fun cR e1 e2 => ?_⟩
  obtain ⟨η₀, f1, H⟩ := H cR e1 e2
  refine ⟨η₀, f1, fun M κ _ g P hP n hn K₁ J w s sL r r' hr hr' Y g1 g2 g3 g4 g5 S g6 lab g7 g8 => ?_⟩
  obtain ⟨gam, i1, _, i2⟩ := H M κ g P hP n hn K₁ J w s sL r r' hr hr' Y g1 g2 g3 g4 g5 S g6 lab g7 g8
  exact ⟨gam, i1, i2⟩

end

end PaperLean
