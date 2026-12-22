import PaperFine
import PaperTool

/-!
# Lemma 6.3: the composite minimiser for families of data

In the units of the finest lattice (module `PaperFine`). All statements are for families over an arbitrary system of parameters; the case of the
trivial system `SysPt` gives the statements for numbers. Checked numerically for the ratio 1/8: the equations, the weak equation, the derivative of the action, the passage from one height to the next.
-/

set_option autoImplicit false

open Finset MeasureTheory
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

variable {M N : ℕ} [NeZero M]

/-- two families of fine configurations are close: the differences of the fields and of their first differences are bounded like `FBd`. -/
structure FCl (N h : ℕ) (s : Sys (Si (side M N))) (F F' : s.Om → FF M N) (c : ℝ) : Prop where
  ψ_le : ∀ x, s.NB x (fun ω => (F ω).ψ x - (F' ω).ψ x) (c * (1 / 5 : ℝ) ^ (N - h))
  ψ'_le : ∀ x, s.NB x (fun ω => (F ω).ψ' x - (F' ω).ψ' x) (c * (1 / 5 : ℝ) ^ (N - h))
  dψ_le : ∀ b : Bo (side M N), s.NB b.1 (fun ω => dif (F ω).α (F ω).ψ b - dif (F' ω).α (F' ω).ψ b) (c * (1 / 25 : ℝ) ^ (N - h))
  dψ'_le : ∀ b : Bo (side M N), s.NB b.1 (fun ω => dif (-(F ω).α) (F ω).ψ' b - dif (-(F' ω).α) (F' ω).ψ' b) (c * (1 / 25 : ℝ) ^ (N - h))
  α_le : ∀ b : Bo (side M N), s.NB b.1 (fun ω => (F ω).α b - (F' ω).α b) (c * (1 / 5 : ℝ) ^ (N - h))
  dα_le : ∀ (b : Bo (side M N)) ν, s.NB b.1 (fun ω => ((F ω).α (b.1 + ev _ ν, b.2) - (F ω).α b) - ((F' ω).α (b.1 + ev _ ν, b.2) - (F' ω).α b)) (c * (1 / 25 : ℝ) ^ (N - h))

/-- the constants of Lemma 6.3: `c₀` : the ball of uniqueness; `c₂` : the size of the data; `c₁` : the size of a displacement; `Cm` : the bound; `M₁` : the divisor of the side. -/
structure MinC [LamR] where
  c₀ : ℝ
  c₁ : ℝ
  c₂ : ℝ
  Cm : ℝ
  M₁ : ℕ
  c₀_pos : 0 < c₀
  c₀_le : c₀ ≤ 1
  /-- the fields are small also in the units of the mass of the scalar field. The number is so large that every condition of smallness of the later modules follows for all bounds `c ≤ c₀`. -/
  c₀_lam : 10000000 * (lamHi * c₀) ≤ 1
  c₁_pos : 0 < c₁
  c₂_pos : 0 < c₂
  c₂_le : c₂ ≤ c₀
  Cm_le : 1 ≤ Cm
  M₁_pos : 0 < M₁
  small : Cm * c₂ ≤ c₀ / 25 ∧ Cm * c₁ ≤ c₀ / 25

/-- the smallness for a bound `c ≤ c₀`: `10⁷ lamHi c ≤ 1`, and `10⁷ c ≤ 1` for `c ≥ 0`. -/
theorem MinC.lam_le [LamR] (k : MinC) {c : ℝ} (hc : c ≤ k.c₀) : 10000000 * (lamHi * c) ≤ 1 := by
  have h1 := mul_le_mul_of_nonneg_left hc lamHi_pos.le
  have h2 := k.c₀_lam
  linarith
theorem MinC.lam_le₂ [LamR] (k : MinC) {c : ℝ} (hc : c ≤ k.c₂) : 10000000 * (lamHi * c) ≤ 1 := k.lam_le (hc.trans k.c₂_le)
theorem MinC.num_le [LamR] (k : MinC) {c : ℝ} (h0 : 0 ≤ c) (hc : c ≤ k.c₀) : 10000000 * c ≤ 1 := by
  have h1 := k.lam_le hc
  have h2 := le_mul_of_one_le_left h0 one_le_lamHi
  linarith

/-- **F1: existence, bounds, reality; uniqueness in the ball `c₀`.** For small data on the lattice of height `h` there is a family of solutions of the critical equations, bounded by `Cm` times the size of the data in the norms of the points;
    two solutions (numbers) with the same data and with bounds `c₀` are equal. `x₀ 5^κ` is the vacuum value of the scaled modulus of the level. -/
def MinF1 [LamR] (δ Mc g : ℝ) (k : MinC) : Prop := ∀ (M N h : ℕ) [NeZero M], 2 * k.M₁ ∣ M → h ≤ N → ∀ (K : GKer M N δ Mc) (x₀ : ℝ), 0 ≤ x₀ → x₀ * 5 ^ (N - h) ≤ k.c₂ →
  (∀ s : Sys (Si (side M N)), SysH N h g s → ∀ (ζ ζ' : s.Om → Sc M h) (a : s.Om → Bf M h) (τ : ℝ), 0 ≤ τ → τ ≤ k.c₂ → DBd N h s ζ ζ' a τ →
    ∃ F : s.Om → FF M N, (∀ ω, Crit K h x₀ (F ω) (ζ ω) (ζ' ω) (a ω)) ∧ FBd N h s F (k.Cm * τ) ∧ ∀ ω, DReal (ζ ω) (ζ' ω) (a ω) → (F ω).Real) ∧
  ∀ (F F' : FF M N) (ζ ζ' : Sc M h) (a : Bf M h), Crit K h x₀ F ζ ζ' a → Crit K h x₀ F' ζ ζ' a → FBd N h (SysPt _) (fun _ => F) k.c₀ → FBd N h (SysPt _) (fun _ => F') k.c₀ → F = F'

/-- **F3: displacements.** From a family with bounds `c₀/5` to the family whose data are displaced by `(dζ, dζ', da)` of size `σ ≤ c₁`; the two families are close. -/
def MinF3 [LamR] (δ Mc g : ℝ) (k : MinC) : Prop := ∀ (M N h : ℕ) [NeZero M], 2 * k.M₁ ∣ M → h ≤ N → ∀ (K : GKer M N δ Mc) (x₀ : ℝ), 0 ≤ x₀ → x₀ * 5 ^ (N - h) ≤ k.c₂ →
  ∀ s : Sys (Si (side M N)), SysH N h g s → ∀ (F : s.Om → FF M N) (ζ ζ' : s.Om → Sc M h) (a : s.Om → Bf M h), (∀ ω, Crit K h x₀ (F ω) (ζ ω) (ζ' ω) (a ω)) → FBd N h s F (k.c₀ / 5) →
    DBd N h s ζ ζ' a k.Cm ∧
    ∀ (dζ dζ' : s.Om → Sc M h) (da : s.Om → Bf M h) (σ : ℝ), 0 ≤ σ → σ ≤ k.c₁ → DBd N h s dζ dζ' da σ →
      ∃ F' : s.Om → FF M N, (∀ ω, Crit K h x₀ (F' ω) (ζ ω + dζ ω) (ζ' ω + dζ' ω) (a ω + da ω)) ∧ FCl N h s F' F (k.Cm * σ) ∧ FBd N h s F' (k.c₀ / 5 + k.Cm * σ) ∧
        ∀ ω, (F ω).Real → DReal (dζ ω) (dζ' ω) (da ω) → (F' ω).Real

/-- the printed inputs give the constants of Lemma 6.3 for every small rate `g`. -/
def MinAll [LamR] : Prop := LitScalar → ∀ (δ Mc : ℝ), 0 < δ → 1 ≤ Mc → ∃ g₀ : ℝ, 0 < g₀ ∧ ∀ g : ℝ, 0 < g → g ≤ g₀ → ∃ k : MinC, MinF1 δ Mc g k ∧ MinF3 δ Mc g k

/-! ## from one height to the next -/

/-- the phases of ONE average, from the height `h+1` to the height `h`. -/
def phs (N h : ℕ) (α : Bf M N) (x : Si (side M (h + 1))) : ℂ := (5 : ℂ) ^ (N - (h + 1)) * tw (n := side M h) (Qb N (h + 1) α) x

/-- the scalar data of the height `h+1` of a configuration that is critical at the height `h` with the data `ζ`: the composed mean plus the share of the residual. -/
def zdn (N h : ℕ) (α : Bf M N) (ψ : Sc M N) (ζ : Sc M h) (x : Si (side M (h + 1))) : ℂ :=
  mea N (h + 1) α ψ x + (1 / 25 * sig (N - (h + 1)) / sig (N - h) : ℝ) * (Complex.exp (-Complex.I * phs N h α x) * (ζ (bl (n := side M h) x) - mea N h α ψ (bl (n := side M h) x)))

/-- **F2: a critical configuration of the height `h` is critical at the height `h+1`** for the data `zdn` and the averages of its angles. No bounds are needed. -/
def MinF2 [LamR] : Prop := ∀ (δ Mc : ℝ) (M N h : ℕ) [NeZero M], h < N → ∀ (K : GKer M N δ Mc) (x₀ : ℝ) (F : FF M N) (ζ ζ' : Sc M h) (a : Bf M h), Crit K h x₀ F ζ ζ' a →
  Crit K (h + 1) x₀ F (zdn N h F.α F.ψ ζ) (zdn N h (-F.α) F.ψ' ζ') (Qb N (h + 1) F.α)

/-- **the variational equation** (L1 (iii) with the conservation of the current): a critical configuration is stationary for all variations of the angles whose averages at the height `h` vanish. -/
def MinWeak [LamR] : Prop := ∀ (δ Mc : ℝ) (M N h : ℕ) [NeZero M], h ≤ N → ∀ (K : GKer M N δ Mc) (x₀ : ℝ) (F : FF M N) (ζ ζ' : Sc M h) (a : Bf M h), Crit K h x₀ F ζ ζ' a →
  ∀ β : Bf M N, Qb N h β = 0 → ∑ p, cur F.α p * cur β p + ∑ b, curJ h F ζ ζ' b * β b = 0

/-- the residual of the one-step kernel at the height `h`: the data of the height `h` minus the average of the data of the height `h+1`. For data given by `zdn` it is a fixed multiple of the residual of the composed average. -/
def rsd (N h : ℕ) (α : Bf M N) (ζ₁ : Sc M (h + 1)) (ζ : Sc M h) (y : Si (side M h)) : ℂ :=
  ζ y - (1 / 125 : ℂ) * ∑ t : Offs, Complex.exp (Complex.I * phs N h α (pt (n := side M h) y t)) * ζ₁ (pt (n := side M h) y t)
def RsdEq : Prop := ∀ (M N h : ℕ) [NeZero M], h < N → ∀ (α : Bf M N) (ψ : Sc M N) (ζ : Sc M h) (y : Si (side M h)),
  rsd N h α (zdn N h α ψ ζ) ζ y = ((1 / sig (N - h) : ℝ) : ℂ) * (ζ y - mea N h α ψ y)

/-- the data of all heights `h ≤ i ≤ N` of a critical configuration. -/
structure Lev (N h : ℕ) (F : FF M N) (Z Z' : ∀ i, Sc M i) : Prop where
  z : ∀ i, h ≤ i → i < N → Z (i + 1) = zdn N i F.α F.ψ (Z i)
  z' : ∀ i, h ≤ i → i < N → Z' (i + 1) = zdn N i (-F.α) F.ψ' (Z' i)

/-- **F4: the levels between** (6.3 (b)). A family with the bounds `c ≤ c₀` at the height `h`; at every finer height `i` the data are bounded by `C c 5^(-κ)`, `κ = N - h`; their covariant differences, over the distance `5^(N-i)`, by
    `C c 25^(-κ) 5^(N-i)`; the averages of the angles by `C c 5^(-κ)` and their curvatures by `C c 25^(-κ) 5^(N-i)`. (In units of the height `i` these are the powers `5^(-n)`, `25^(-n)`, `n = i - h`, of (6.10).) -/
def MinF4 [LamR] (δ Mc g : ℝ) (k : MinC) : Prop := ∃ C : ℝ, 1 ≤ C ∧ ∀ (M N h : ℕ) [NeZero M], h ≤ N → ∀ (K : GKer M N δ Mc) (x₀ : ℝ), 0 ≤ x₀ → x₀ * 5 ^ (N - h) ≤ k.c₂ →
  ∀ s : Sys (Si (side M N)), SysH N h g s → ∀ (F : s.Om → FF M N) (Z Z' : s.Om → ∀ i, Sc M i) (c : ℝ), 0 ≤ c → c ≤ k.c₀ → (∀ ω, Crit K h x₀ (F ω) (Z ω h) (Z' ω h) (Qb N h (F ω).α)) → (∀ ω, Lev N h (F ω) (Z ω) (Z' ω)) → FBd N h s F c →
    ∀ i, h ≤ i → i ≤ N → ∀ (x : Si (side M N)) (μ : Fin 3),
      s.NB x (fun ω => Z ω i (prj N i x)) (C * c * (1 / 5 : ℝ) ^ (N - h)) ∧ s.NB x (fun ω => Z' ω i (prj N i x)) (C * c * (1 / 5 : ℝ) ^ (N - h)) ∧
      s.NB x (fun ω => dif (fun b => (5 : ℂ) ^ (N - i) * Qb N i (F ω).α b) (Z ω i) (prj N i x, μ)) (C * c * (1 / 25 : ℝ) ^ (N - h) * 5 ^ (N - i)) ∧
      s.NB x (fun ω => dif (fun b => -((5 : ℂ) ^ (N - i) * Qb N i (F ω).α b)) (Z' ω i) (prj N i x, μ)) (C * c * (1 / 25 : ℝ) ^ (N - h) * 5 ^ (N - i)) ∧
      s.NB x (fun ω => Qb N i (F ω).α (prj N i x, μ)) (C * c * (1 / 5 : ℝ) ^ (N - h)) ∧
      ∀ p : Pl (side M i), p.1 = prj N i x → s.NB x (fun ω => cur (Qb N i (F ω).α) p) (C * c * (1 / 25 : ℝ) ^ (N - h) * 5 ^ (N - i))

def MinF4All [LamR] : Prop := ∀ (δ Mc g : ℝ) (k : MinC), 0 < δ → 1 ≤ Mc → 0 < g → g ≤ 1 → MinF4 δ Mc g k

/-! ## the averages of the true links -/

/-- **the averages in the angle variables** (Lemma «several averages»). For real small angles the averages of the links `exp(i α)` of all heights are `exp(i 5^(N-i) Qb α)` up to a gauge transformation of that height, and the composed transports of the
    scalar averages are the phases `th` up to the same transformation. `avU` : the averages of the links of all heights; `trC` : the composed transport from the site of height `h` over `x` to `x`. -/
def avU (N : ℕ) (u : Bf M N) (i : ℕ) : Bf M i := desc (F := fun i => Bf M i) (fun i A => avu (n := side M i) A) N (emb N u) i
def trC (N h : ℕ) (u : Bf M N) (x : Si (side M N)) : ℂ := ∏ i ∈ Ico h N, trans (n := side M i) (avU N u (i + 1)) (bl (n := side M i) (prj N (i + 1) x)) (off (n := side M i) (prj N (i + 1) x))

def HatLinks : Prop := ∀ (M N : ℕ) [NeZero M] (α : Bf M N), (∀ b, (α b).im = 0) → (∀ i, i < N → ∀ (b : Bo (side M i)) (t : Offs), ‖(5 : ℂ) ^ (N - (i + 1)) * (treeS (n := side M i) (Qb N (i + 1) α) b.1 t + ∑ s ∈ range 5, Qb N (i + 1) α (pt (n := side M i) b.1 t + s • ev _ b.2, b.2) -
      treeS (n := side M i) (Qb N (i + 1) α) (b.1 + ev _ b.2) t - ∑ s ∈ range 5, Qb N (i + 1) α (corner (n := side M i) b.1 + s • ev _ b.2, b.2))‖ < 3) →
  ∃ lam : ∀ i, Si (side M i) → ℝ, (∀ x, lam N x = 0) ∧
    (∀ i, i ≤ N → ∀ b, avU N (fun b => Complex.exp (Complex.I * α b)) i b = Complex.exp (Complex.I * ((5 : ℂ) ^ (N - i) * Qb N i α b + lam i b.1 - lam i (b.1 + ev _ b.2)))) ∧
    ∀ h, h ≤ N → ∀ x, trC N h (fun b => Complex.exp (Complex.I * α b)) x = Complex.exp (Complex.I * (th N h α x + lam h (prj N h x)))

end

end PaperLean
