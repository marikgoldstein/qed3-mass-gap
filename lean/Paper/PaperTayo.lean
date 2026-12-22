import PaperTayg

/-!
# Taylor coefficients of local functions for arbitrary linear displacements of the data

`TayLo` : as `TayL` of `PaperTayg`, but the linear displacement of the data may depend on the parameters of the family (the labels of a step enter the configuration of the next height with a phase that depends on the parameters). `TayL` is the case of a constant displacement. The family `F` is critical at the height `i` itself (not at the height below); the labels are any finite set `L` with any weights; the data are displaced by linear maps of the labels, in the scalar fields and on all bonds. `StepTay` is the case of the labels of a step.
The regional part uses it for folded displacements and for one more two-valued parameter between two families.
-/

set_option autoImplicit false

open Finset MeasureTheory
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

/-- **Taylor coefficients, general form.** `gf, cf, B` : rate, domain and bound of the local function `f` of the height `i`; the family `F` over the system `s` has the bounds `cf/2`; the labels `v u`, `|v u| ≤ R`, displace the data by `Dz ω v`, `Dz' ω v`, `Db ω v` (linear in the labels), and as functions of the parameters and the labels, with the weights `w`, these displacements have the size `cf/C₁`. Then `f q` of the
    displaced configuration is a power series in the labels, and its coefficients, as functions of the parameters of `s`, have norms with the weight of the labels, at every fine site over the cube `q`. -/
def TayLo [LamR] : Prop := ∀ (δ Mc gM : ℝ) (k : MinC), 0 < δ → 1 ≤ Mc → 0 < gM → gM ≤ 1 → MinF1 δ Mc gM k → MinF3 δ Mc gM k → MinHol δ Mc k → ∃ C₁ : ℝ, 1 ≤ C₁ ∧
  ∀ (M N i : ℕ) [NeZero M], i ≤ N → ∀ p : Par M N, p.δ = δ → p.Mc = Mc → p.c₀ = k.c₀ → 2 * k.M₁ ∣ M → 0 ≤ p.x₀ → p.x₀ * 5 ^ (N - i) ≤ k.c₂ →
    ∀ (gf cf B : ℝ) (f : Si (side M i) → FF M N → ℂ), 0 < gf → gf ≤ gM → 0 < cf → cf ≤ k.c₂ → Loc p gf cf i f B →
      ∀ (s : Sys (Si (side M N))) (L : Type) [Fintype L] (w : Wts (Si (side M N)) L), SysH N i gf (s.prod w.discs) → ∀ F : s.Om → FF M N, (∀ ω, p.CritF i (F ω)) → FBd N i s F (cf / 2) →
        ∀ (Dz Dz' : s.Om → (L → ℂ) →ₗ[ℂ] Sc M i) (Db : s.Om → (L → ℂ) →ₗ[ℂ] Bf M i) (R : ℝ), 0 < R →
          DBd N i (s.prod w.discs) (fun v => Dz (fstO v) (discV w R v)) (fun v => Dz' (fstO v) (discV w R v)) (fun v => Db (fstO v) (discV w R v)) (cf / C₁) →
            ∀ q, ∃ c : (L → ℕ) → s.Om → ℂ, (∀ ω, c (fun _ => 0) ω = f q (F ω)) ∧
              (∀ x, prj N i x = q → ∀ α, s.NB x (c α) (2 ^ (univ.filter fun u => α u ≠ 0).card * B / ((R / 2) ^ (∑ u, α u) * w.wt x (univ.filter fun u => α u ≠ 0)))) ∧
              ∀ v : L → ℂ, (∀ u, ‖v u‖ < R / 2) → ∀ ω, HasSum (fun α : L → ℕ => c α ω * ∏ u, v u ^ α u)
                (f q (solv p.K i p.x₀ p.c₀ ((F ω).dat i p.x₀ + Dz ω v) ((F ω).dat' i p.x₀ + Dz' ω v) (Qb N i (F ω).α + Db ω v)))

end

end PaperLean
