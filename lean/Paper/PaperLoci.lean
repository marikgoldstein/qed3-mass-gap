import PaperEni

/-!
# The flow of the interactions without removed regions (Proposition 6.2, Lemma 6.4), in Lean

`Loc` : the class of the local functions of a height, with one bound for all systems of parameters; `StepHF` : the densities of one step are in the class of the next
height, with an absolute constant; `IrrDecay` : Lemma 6.4, the irrelevant part of a local function decays like `5^(-4n)` when it is read `n` levels above; `FlowHF` : the choice of the counterterm and the bound of the interactions of all heights.
-/

set_option autoImplicit false

open Finset MeasureTheory
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

variable {M N : ℕ} [NeZero M]

/-! ## the class of local functions -/

/-- `F` is critical at the height `l`, for its own data. -/
def Par.CritF [LamR] (p : Par M N) (l : ℕ) (F : FF M N) : Prop := Crit p.K l p.x₀ F (F.dat l p.x₀) (F.dat' l p.x₀) (Qb N l F.α)

/-- the fine vector over the vector `v` of the lattice of height `l`; the translation of a configuration; charge conjugation. -/
def upv (N l : ℕ) (v : Si (side M l)) : Si (side M N) := fun i => ((5 ^ (N - l) * (v i).val : ℕ) : ZMod (side M N))
def FF.shift (F : FF M N) (w : Si (side M N)) : FF M N := ⟨fun x => F.ψ (x - w), fun x => F.ψ' (x - w), fun b => F.α (b.1 - w, b.2)⟩
def FF.conj (F : FF M N) : FF M N := ⟨F.ψ', F.ψ, -F.α⟩

/-- **local functions of the height `l`** with the bound `B`: one function of a configuration for every cube; for all systems of the rate `g` and all families of critical configurations with bounds `cD` the norm at the points of the cube is at most `B`; holomorphic
    along holomorphic families; invariant under the gauge transformations of the height `l` (real gauge functions; the angles are in finest units), charge conjugation and translations; real at real configurations. -/
structure Loc [LamR] (p : Par M N) (g cD : ℝ) (l : ℕ) (f : Si (side M l) → FF M N → ℂ) (B : ℝ) : Prop where
  bd : ∀ s : Sys (Si (side M N)), SysH N l g s → ∀ F : s.Om → FF M N, (∀ ω, p.CritF l (F ω)) → FBd N l s F cD → ∀ x, s.NB x (fun ω => f (prj N l x) (F ω)) B
  hol : ∀ (n : ℕ) (U : Set (Fin n → ℂ)) (F : (Fin n → ℂ) → FF M N), IsOpen U → (∀ z ∈ U, p.CritF l (F z) ∧ FBd N l (SysPt _) (fun _ => F z) cD) →
    (∀ x, DifferentiableOn ℂ (fun z => (F z).ψ x) U ∧ DifferentiableOn ℂ (fun z => (F z).ψ' x) U) → (∀ b, DifferentiableOn ℂ (fun z => (F z).α b) U) → ∀ q, DifferentiableOn ℂ (fun z => f q (F z)) U
  gauge : ∀ (F F' : FF M N) (lam : Si (side M l) → ℝ), p.CritF l F → p.CritF l F' → FBd N l (SysPt _) (fun _ => F) cD → FBd N l (SysPt _) (fun _ => F') cD →
    (∀ y, F'.dat l p.x₀ y = Complex.exp (-Complex.I * lam y) * F.dat l p.x₀ y ∧ F'.dat' l p.x₀ y = Complex.exp (Complex.I * lam y) * F.dat' l p.x₀ y) →
    (∀ b, Qb N l F'.α b = Qb N l F.α b + ((1 / 5 : ℝ) ^ (N - l) * (lam (b.1 + ev _ b.2) - lam b.1) : ℝ)) → ∀ q, f q F' = f q F
  conj : ∀ F : FF M N, p.CritF l F → FBd N l (SysPt _) (fun _ => F) cD → ∀ q, f q F.conj = f q F
  trans : ∀ (F : FF M N) (v : Si (side M l)), p.CritF l F → FBd N l (SysPt _) (fun _ => F) cD → ∀ q, f (q + v) (F.shift (upv N l v)) = f q F
  real : ∀ F : FF M N, p.CritF l F → FBd N l (SysPt _) (fun _ => F) cD → F.Real → ∀ q, (f q F).im = 0

/-- the energy is a local function, except for the size of its bound: `C 5^(-κ)`, `κ = N - l`, so that `mE/e₀²` is at most `C/e_κ²`, `e_κ = e₀ 5^(κ/2)`. (The size `cs` of the domain is small against `c₀`, so that a gauge transformed configuration is still in the ball of uniqueness.) -/
def EngLoc [LamR] : Prop := ∀ (δ Mc g : ℝ) (k : MinC), 0 < δ → 1 ≤ Mc → 0 < g → g ≤ 1 → MinF1 δ Mc g k → ∃ C cs : ℝ, 1 ≤ C ∧ 0 < cs ∧ cs ≤ k.c₂ ∧ ∀ cD : ℝ, 0 < cD → cD ≤ cs → ∀ (M N l : ℕ) [NeZero M], 2 * k.M₁ ∣ M → l ≤ N →
  ∀ p : Par M N, p.δ = δ → p.Mc = Mc → p.c₀ = k.c₀ → 0 ≤ p.x₀ → p.x₀ * 5 ^ (N - l) ≤ cD → Loc p g cD l (fun q F => mE l p.x₀ F q) (C * (1 / 5 : ℝ) ^ (N - l))

/-! ## one step -/

/-- the coupling of the lattice of height `h+1`: `e₀ 5^(κ/2)`, `κ = N - (h+1)`. -/
def Par.ek (p : Par M N) (h : ℕ) : ℝ := p.e₀ * Real.sqrt 5 ^ (N - (h + 1))

/-- the densities of the step from the height `h+1` to the height `h`, summed over the 125 cubes under a cube of the height `h`. -/
def Par.SS [LamR] (p : Par M N) (h : ℕ) (W : Si (side M (h + 1)) → FF M N → ℂ) (q : Si (side M h)) (F : FF M N) : ℂ :=
  ∑ t : Offs, densF (cbL (n := side M h)) (p.wgF h W F) (pt (n := side M h) q t)

/-- the windows of the step: `chi` is 1 up to `P₀`, 0 from `2 P₀` on, between 0 and 1. -/
structure IsWin (chi : ℝ → ℝ) (P₀ : ℝ) : Prop where
  meas : Measurable chi
  range : ∀ r, 0 ≤ chi r ∧ chi r ≤ 1
  one : ∀ r, |r| ≤ P₀ → chi r = 1
  zero : ∀ r, 2 * P₀ ≤ |r| → chi r = 0

/-- the hypotheses on the parameters that are used at one step. -/
structure Par.StepOK [LamR] (p : Par M N) (δ Mc : ℝ) (k : MinC) (cD : ℝ) (h : ℕ) (P₀ : ℝ) : Prop where
  hδ : p.δ = δ
  hMc : p.Mc = Mc
  hc₀ : p.c₀ = k.c₀
  e_pos : 0 < p.e₀
  x_nonneg : 0 ≤ p.x₀
  x_le : p.x₀ * 5 ^ (N - h) ≤ cD
  div : 2 * k.M₁ ∣ M
  win : IsWin (p.chi h) P₀

/-- **One step without regions** (F7, F8). For interactions `W` of the height `h+1` in the class with the bound `B` and `(P₀³ + B P₀) e ≤ ε₁`, `e` the coupling of the height `h+1`, the densities of the step are in the class of the height `h` with an absolute bound. (The integrand is a small
    perturbation of a massive Gaussian: `StepIntegralW`. The rates of the energy are 64 times larger than the rate of the class.) The second part: if `W` depends continuously on a real parameter, so do the densities. -/
def StepHF [LamR] : Prop := ∀ (δ Mc gM : ℝ) (k : MinC), 0 < δ → 1 ≤ Mc → 0 < gM → gM ≤ 1 → MinF1 δ Mc gM k → MinF3 δ Mc gM k → MinHol δ Mc k →
  ∃ g₁ cs : ℝ, 0 < g₁ ∧ 64 * g₁ ≤ gM ∧ 0 < cs ∧ cs ≤ k.c₂ ∧ ∀ g cD : ℝ, 0 < g → g ≤ g₁ → 0 < cD → cD ≤ cs → ∃ ε₁ Pm Cs : ℝ, 0 < ε₁ ∧ 1 ≤ Pm ∧ 1 ≤ Cs ∧
    ∀ (M N h : ℕ) [NeZero M], h < N → ∀ (p : Par M N) (P₀ : ℝ), p.StepOK δ Mc k cD h P₀ → Pm ≤ P₀ →
      (∀ (W : Si (side M (h + 1)) → FF M N → ℂ) (B : ℝ), 0 ≤ B → (P₀ ^ 3 + B * P₀) * p.ek h ≤ ε₁ → Loc p g cD (h + 1) W B → Loc p g cD h (p.SS h W) Cs) ∧
      ∀ (S : Set ℝ) (W : ℝ → Si (side M (h + 1)) → FF M N → ℂ) (B : ℝ), 0 ≤ B → (P₀ ^ 3 + B * P₀) * p.ek h ≤ ε₁ → (∀ r ∈ S, Loc p g cD (h + 1) (W r) B) →
        (∀ (F : FF M N) q, p.CritF (h + 1) F → FBd N (h + 1) (SysPt _) (fun _ => F) cD → ContinuousOn (fun r => W r q F) S) →
          ∀ (F : FF M N) q, p.CritF h F → FBd N h (SysPt _) (fun _ => F) cD → ContinuousOn (fun r => p.SS h (W r) q F) S

/-! ## extraction and the irrelevant part -/

/-- the coefficient `k_q(x)`: the part of second order in the scalar data, with a constant field for `ζ` and a field at the site `x` for `ζ'`. -/
def Par.kq [LamR] (p : Par M N) (l : ℕ) (f : Si (side M l) → FF M N → ℂ) (q x : Si (side M l)) : ℂ :=
  deriv (fun t : ℂ => deriv (fun r : ℂ => f q (solv p.K l p.x₀ p.c₀ (fun _ => r) (fun y => if y = x then t else 0) 0)) 0) 0

/-- the relevant coefficient (the same at every site), and the irrelevant part. -/
def Par.aX [LamR] (p : Par M N) (l : ℕ) (f : Si (side M l) → FF M N → ℂ) : ℂ := ∑ q, p.kq l f q 0
def Par.irr [LamR] (p : Par M N) (l : ℕ) (f : Si (side M l) → FF M N → ℂ) (q : Si (side M l)) (F : FF M N) : ℂ :=
  f q F - f q ⟨0, 0, 0⟩ - ∑ x, p.kq l f q x * (F.dat' l p.x₀ x * F.dat l p.x₀ x)

/-- **Extraction** (6.11), in the form without a derivative term. In finest units the coefficient is at most `C B 25^κ`, `κ = N - l`, because the scalar data are of size `5^(-κ)`. -/
def Extract [LamR] : Prop := ∀ (δ Mc gM : ℝ) (k : MinC), 0 < δ → 1 ≤ Mc → 0 < gM → gM ≤ 1 → MinF1 δ Mc gM k → MinF3 δ Mc gM k → MinHol δ Mc k → ∀ g cD : ℝ, 0 < g → g ≤ gM → 0 < cD → cD ≤ k.c₂ → ∃ C : ℝ, 1 ≤ C ∧
  ∀ (M N l : ℕ) [NeZero M], l ≤ N → ∀ (p : Par M N), p.δ = δ → p.Mc = Mc → p.c₀ = k.c₀ → 2 * k.M₁ ∣ M → 0 ≤ p.x₀ → p.x₀ * 5 ^ (N - l) ≤ cD → ∀ (f : Si (side M l) → FF M N → ℂ) (B : ℝ), Loc p g cD l f B →
    ‖p.aX l f‖ ≤ C * B * 25 ^ (N - l) ∧ (p.aX l f).im = 0 ∧ (∀ x, ∑ q, p.kq l f q x = p.aX l f) ∧
    ∀ F, p.CritF l F → FBd N l (SysPt _) (fun _ => F) cD → ∑ q, f q F = ∑ q, f q ⟨0, 0, 0⟩ + p.aX l f * ∑ x, F.dat' l p.x₀ x * F.dat l p.x₀ x + ∑ q, p.irr l f q F

/-- **Lemma 6.4**: the irrelevant part of a local function of the height `l`, on configurations that are critical at the height `h ≤ l` with bounds `cD` there, is at most `C B 5^(-4(l-h))`, for all systems of the height `h`. -/
def IrrDecay [LamR] : Prop := ∀ (δ Mc gM : ℝ) (k : MinC), 0 < δ → 1 ≤ Mc → 0 < gM → gM ≤ 1 → MinF1 δ Mc gM k → MinF3 δ Mc gM k → MinHol δ Mc k → ∀ g cD : ℝ, 0 < g → g ≤ gM → 0 < cD → cD ≤ k.c₂ → ∃ C : ℝ, 1 ≤ C ∧
  ∀ (M N l h : ℕ) [NeZero M], h ≤ l → l ≤ N → ∀ (p : Par M N), p.δ = δ → p.Mc = Mc → p.c₀ = k.c₀ → 2 * k.M₁ ∣ M → 0 ≤ p.x₀ → p.x₀ * 5 ^ (N - h) ≤ cD → ∀ (f : Si (side M l) → FF M N → ℂ) (B : ℝ), Loc p g cD l f B →
    ∀ s : Sys (Si (side M N)), SysH N h g s → ∀ F : s.Om → FF M N, (∀ ω, p.CritF h (F ω)) → FBd N h s F cD → ∀ x, s.NB x (fun ω => p.irr l f (prj N l x) (F ω)) (C * B * (1 / 5 : ℝ) ^ (4 * (l - h)))

/-! ## the flow -/

/-- **the interactions of all heights**, for the counterterm `μ₀`, with the coefficient `m` of the relevant part (in finest units; `m = μ_κ 25^κ`), after `n` steps, on the lattice of height `h` (`h + n = N`). On the finest level `W = μ₀ (|ψ|² - x₀²)`. In a step the 125 interactions under a cube and the
    densities of the step are summed, the vacuum value of the densities is subtracted, and the part of second order in the scalar data is REARRANGED: `∑_x k_q(x) (|ζ_x|² - x₀²)` is replaced by `m (|ζ_q|² - x₀²)`. The sum over all cubes `q` does not change (`∑_q k_q(x) = m`); cube by cube the rearrangement is
    necessary, otherwise the bound of the interactions grows with the number of steps. -/
def Par.flow [LamR] (p : Par M N) (μ₀ : ℝ) : ℕ → (h : ℕ) → ℂ × (Si (side M h) → FF M N → ℂ)
  | 0, h => (μ₀, fun q F => μ₀ * (F.dat' h p.x₀ q * F.dat h p.x₀ q - (p.x₀ : ℂ) ^ 2))
  | n + 1, h =>
    let m₁ := (Par.flow p μ₀ n (h + 1)).1
    let W₁ := (Par.flow p μ₀ n (h + 1)).2
    let f : Si (side M h) → FF M N → ℂ := fun q F => p.SS h W₁ q F + m₁ * ∑ t : Offs, F.dat' (h + 1) p.x₀ (pt (n := side M h) q t) * F.dat (h + 1) p.x₀ (pt (n := side M h) q t)
    let m := p.aX h f
    (m, fun q F => ∑ t : Offs, W₁ (pt (n := side M h) q t) F + (p.SS h W₁ q F - p.SS h W₁ q p.vac) - ∑ x, p.kq h f q x * (F.dat' h p.x₀ x * F.dat h p.x₀ x - (p.x₀ : ℂ) ^ 2) +
      m * (F.dat' h p.x₀ q * F.dat h p.x₀ q - (p.x₀ : ℂ) ^ 2))

/-- the coefficients and the interactions of the height `h`. -/
def Par.mm [LamR] (p : Par M N) (μ₀ : ℝ) (h : ℕ) : ℂ := (p.flow μ₀ (N - h) h).1
def Par.WW [LamR] (p : Par M N) (μ₀ : ℝ) (h : ℕ) : Si (side M h) → FF M N → ℂ := (p.flow μ₀ (N - h) h).2

/-- the sum over all cubes: the interactions of the height `h` are those of the height `h+1` and the densities of the step, up to the value at the vacuum. -/
def FlowSum [LamR] : Prop := ∀ (δ Mc gM : ℝ) (k : MinC), 0 < δ → 1 ≤ Mc → 0 < gM → gM ≤ 1 → MinF1 δ Mc gM k → MinF3 δ Mc gM k → MinHol δ Mc k → ∀ g cD : ℝ, 0 < g → g ≤ gM → 0 < cD → cD ≤ k.c₂ →
  ∀ (M N h : ℕ) [NeZero M], h < N → ∀ (p : Par M N) (P₀ μ₀ : ℝ), p.StepOK δ Mc k cD h P₀ → (∃ B, Loc p g cD h (p.SS h (p.WW μ₀ (h + 1))) B) → ∀ F, p.CritF h F → FBd N h (SysPt _) (fun _ => F) cD →
    ∑ q, p.WW μ₀ h q F = ∑ q, p.WW μ₀ (h + 1) q F + ∑ q, p.SS h (p.WW μ₀ (h + 1)) q F - ∑ q, p.SS h (p.WW μ₀ (h + 1)) q p.vac

/-- **Proposition 6.2 (i)**: for couplings that are small against the windows there is a counterterm `μ₀`, `|μ₀| ≤ C`, such that the interactions of all heights are in the class with one bound; the relevant coefficients stay bounded and the last one is 0. `x₀ 5^N` is the vacuum value of the scaled modulus of the last
    level, `δ₀` in the paper. -/
def FlowHF [LamR] : Prop := ∀ (δ Mc gM : ℝ) (k : MinC), 0 < δ → 1 ≤ Mc → 0 < gM → gM ≤ 1 → MinF1 δ Mc gM k → MinF3 δ Mc gM k → MinHol δ Mc k →
  ∃ g cD Cw ε₁ Pm : ℝ, 0 < g ∧ 64 * g ≤ gM ∧ 0 < cD ∧ cD ≤ k.c₂ ∧ 1 ≤ Cw ∧ 0 < ε₁ ∧ 1 ≤ Pm ∧
    ∀ (M N : ℕ) [NeZero M] (p : Par M N) (P₀ : ℕ → ℝ), (∀ h, h < N → p.StepOK δ Mc k cD h (P₀ h) ∧ Pm ≤ P₀ h ∧ P₀ h ^ 3 * p.ek h ≤ ε₁) →
      ∃ μ₀ : ℝ, |μ₀| ≤ Cw ∧ p.mm μ₀ 0 = 0 ∧ ∀ h, h ≤ N → Loc p g cD h (p.WW μ₀ h) Cw ∧ ‖p.mm μ₀ h‖ ≤ Cw * 25 ^ (N - h)

end

end PaperLean
