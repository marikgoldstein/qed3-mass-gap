import PaperUncondAll
import PaperRten

/-!
# The main theorem for every ratio of the couplings: `λ = κ e²`, `κ > 0`

In the files below the ratio `κ` is the parameter `lamR` of the class `LamR`. Here it is written out.
* `GoalK κ` : the statement of the main theorem for the ratio `κ`; `lamK`, `ZboxK`, `IsLevelLimitK` : the definitions of `GGAP/Goal/` in which `κ` occurs, with `κ` as an argument.
* **`mainThmK : ∀ κ > 0, GoalK κ`**. No hypotheses. `κ` is fixed before everything else, so the thresholds, the counterterm and the gap may depend on `κ`; nothing is said about `κ → 0` or `κ → ∞`.
* `mainThmK_couplings` : the theorem in terms of the charge `e` in the length unit of the sources: for every small `δ₀` all charges `0 < e ≤ E`, with the quartic coupling `κ e²`. It says the same as `mainThmK` (`goalK_couplings`).
* `plainK` : what the theorem says about one continuum limit, as one sentence of existence, with the definitions of the limits written out.
* `masses` : in the length unit of the sources the bare mass of the vector field is 1 and the square of the bare mass of the scalar field is `8 κ`.
* `goalK_eighth` : for `κ = 1/8` this is the statement of the earlier version, for the fixed ratio `λ = e²/8` (`GoalOld`; the definitions `GoalWith` and `ZboxNZ` of that version are put in).
* `theoremAK`, `mainThmK_sharp`, `mainThmK_NT` : Theorem A and the other forms of the theorem for every `κ > 0`.
-/

set_option autoImplicit false

open Filter Topology Higgs3dCurv

namespace RK

noncomputable section

/-- the quartic coupling `λ_f = κ e_f²`. -/
def lamK (κ ℓ : ℝ) (N : ℕ) : ℝ := κ * Real.exp (-2 * ℓ) / 5 ^ N

/-- the generating functional of the box with `n` sites per side at the level `N` (value 0 at `n = 0`, never used). -/
def ZboxK (κ δ₀ ℓ δm : ℝ) (N n : ℕ) (f : Source) : ℂ :=
  if h : n = 0 then 0 else
    @boxExpect n ⟨h⟩ (ef ℓ N) (lamK κ ℓ N) (rhof2 δ₀ ℓ N) δm (fun _ B m => Complex.exp (Complex.I * ((@Phi n ⟨h⟩ (eps δ₀ N) (ef ℓ N) f B m : ℝ) : ℂ)))

/-- the infinite volume limit at the level `N`, along admissible box sizes. -/
def IsLevelLimitK (κ δ₀ ℓ : ℝ) (δm : ℕ → ℕ → ℝ) (j N : ℕ) (ZN : Source → ℂ) : Prop :=
  ∃ nk : ℕ → ℕ, Tendsto nk atTop atTop ∧ (∀ k, Admissible j N (nk k)) ∧
    ∀ f, IsTest f → Tendsto (fun k => ZboxK κ δ₀ ℓ (δm N (nk k)) N (nk k) f) atTop (𝓝 (ZN f))

/-- **the statement of the main theorem for the ratio `κ`.** -/
def GoalK (κ : ℝ) : Prop :=
    ∃ δbar : ℝ, 0 < δbar ∧ δbar ≤ (10 : ℝ) ^ (-399 : ℤ) ∧ ∀ δ₀ : ℝ, 0 < δ₀ → δ₀ ≤ δbar →
    ∃ ℓmin : ℝ, ∀ ℓ : ℝ, ℓmin ≤ ℓ →
    ∃ (N₀ j : ℕ) (C m : ℝ) (δm : ℕ → ℕ → ℝ),
      0 < j ∧ Even j ∧ 0 < m ∧ (∀ N n, |δm N n| ≤ C / 5 ^ N) ∧
      ∃ Zlev : ℕ → Source → ℂ,
        (∀ N, N₀ ≤ N → IsLevelLimitK κ δ₀ ℓ δm j N (Zlev N)) ∧
        (∃ Z : Source → ℂ, IsContinuumLimit Zlev Z) ∧
        (∀ Z : Source → ℂ, IsContinuumLimit Zlev Z →
            ReflectionPositive Z ∧ Gap (m / δ₀) Z ∧ PaperLean.NonTriv Z ∧ R6.Kur Z ∧ R6.SepKur Z)

/-- it is the statement of the files below, with the ratio `κ` put in. -/
theorem goalK_iff (κ : ℝ) (hκ : 0 < κ) : GoalK κ ↔ @R6.GoalInt ⟨κ, hκ⟩ := Iff.rfl

/-- **the main theorem for every ratio of the couplings**: for every fixed `κ > 0` and `λ = κ e²` the continuum limit exists; every continuum limit is reflection positive, has a mass gap, is not empty, has a positive fourth
cumulant for some source, and its truncated four-point function is positive for some four sources at separated points. No hypotheses. -/
theorem mainThmK : ∀ κ : ℝ, 0 < κ → GoalK κ := fun κ hκ => (goalK_iff κ hκ).2 (@PaperLean.mainThmU ⟨κ, hκ⟩)

/-- **what the theorem says about one continuum limit, in one sentence**, for every ratio (`R10.plain` with the ratio written out). -/
theorem plainK (κ : ℝ) (hκ : 0 < κ) : ∃ δbar : ℝ, 0 < δbar ∧ ∀ δ₀ : ℝ, 0 < δ₀ → δ₀ ≤ δbar → ∃ ℓmin : ℝ, ∀ ℓ : ℝ, ℓmin ≤ ℓ →
    ∃ (C m : ℝ) (δm : ℕ → ℕ → ℝ) (Nk : ℕ → ℕ) (nk : ℕ → ℕ → ℕ) (Zk : ℕ → Source → ℂ) (Z : Source → ℂ),
      0 < m ∧ (∀ N n, |δm N n| ≤ C / 5 ^ N) ∧ StrictMono Nk ∧ (∀ k, Tendsto (nk k) atTop atTop) ∧ (∀ k i, nk k i ≠ 0 ∧ Even (nk k i)) ∧
      (∀ k f, IsTest f → Tendsto (fun i => ZboxK κ δ₀ ℓ (δm (Nk k) (nk k i)) (Nk k) (nk k i) f) atTop (𝓝 (Zk k f))) ∧
      (∀ f, IsTest f → Tendsto (fun k => Zk k f) atTop (𝓝 (Z f))) ∧
      Z 0 = 1 ∧ TimeInvariant Z ∧ TimeContinuous Z ∧ ReflectionPositive Z ∧ Gap (m / δ₀) Z ∧ PaperLean.NonTriv Z ∧ R6.Kur Z ∧ R6.SepKur Z ∧
      (∃ μ₀ : ℝ, ∀ μ, μ₀ ≤ μ → ¬ Gap μ Z) := @R10.plain ⟨κ, hκ⟩

/-! ## the couplings in the length unit of the sources -/

/-- what `GoalK κ` says for the numbers `δ₀` and `ℓ`: everything after `ℓ`. -/
def ClausesK (κ δ₀ ℓ : ℝ) : Prop :=
    ∃ (N₀ j : ℕ) (C m : ℝ) (δm : ℕ → ℕ → ℝ),
      0 < j ∧ Even j ∧ 0 < m ∧ (∀ N n, |δm N n| ≤ C / 5 ^ N) ∧
      ∃ Zlev : ℕ → Source → ℂ,
        (∀ N, N₀ ≤ N → IsLevelLimitK κ δ₀ ℓ δm j N (Zlev N)) ∧
        (∃ Z : Source → ℂ, IsContinuumLimit Zlev Z) ∧
        (∀ Z : Source → ℂ, IsContinuumLimit Zlev Z →
            ReflectionPositive Z ∧ Gap (m / δ₀) Z ∧ PaperLean.NonTriv Z ∧ R6.Kur Z ∧ R6.SepKur Z)

theorem goalK_clauses (κ : ℝ) : GoalK κ ↔ ∃ δbar : ℝ, 0 < δbar ∧ δbar ≤ (10 : ℝ) ^ (-399 : ℤ) ∧ ∀ δ₀ : ℝ, 0 < δ₀ → δ₀ ≤ δbar → ∃ ℓmin : ℝ, ∀ ℓ : ℝ, ℓmin ≤ ℓ → ClausesK κ δ₀ ℓ := Iff.rfl

/-- the square of the lattice charge determines `ℓ`. -/
theorem ell_unique {ℓ ℓ' : ℝ} (h : ef ℓ' 0 ^ 2 = ef ℓ 0 ^ 2) : ℓ' = ℓ := by
  rw [PaperLean.ef_sq, PaperLean.ef_sq] at h
  simp only [pow_zero, div_one] at h
  have := Real.exp_injective h
  linarith

/-- **the statement in terms of the charge `e` in the length unit of the sources**, in which the bare mass of the vector field is 1: `GoalK κ` says the same as this. For every small `δ₀` there is `E > 0` such that for EVERY charge
`0 < e ≤ E` the lattice models with the spacing `ε_N = δ₀ 5⁻ᴺ`, the squared lattice charge `e² ε_N`, the lattice quartic coupling `κ e² ε_N` and the squared vacuum value `ε_N / e²` have all the properties `ClausesK`. -/
theorem goalK_couplings (κ : ℝ) : GoalK κ ↔ ∃ δbar : ℝ, 0 < δbar ∧ δbar ≤ (10 : ℝ) ^ (-399 : ℤ) ∧ ∀ δ₀ : ℝ, 0 < δ₀ → δ₀ ≤ δbar → ∃ E : ℝ, 0 < E ∧ ∀ e : ℝ, 0 < e → e ≤ E → ∃ ℓ : ℝ,
    (∀ N, ef ℓ N ^ 2 = e ^ 2 * eps δ₀ N ∧ lamK κ ℓ N = κ * e ^ 2 * eps δ₀ N ∧ rhof2 δ₀ ℓ N = eps δ₀ N / e ^ 2) ∧ ClausesK κ δ₀ ℓ := by
  constructor
  · rintro ⟨δbar, h0, h1, H⟩
    refine ⟨δbar, h0, h1, fun d hd hle => ?_⟩
    obtain ⟨l, H⟩ := H d hd hle
    refine ⟨Real.sqrt (Real.exp (-2 * l) / d), Real.sqrt_pos.2 (by positivity), fun e he hle => ?_⟩
    have hq : 0 < d * e ^ 2 := by positivity
    have h1 : Real.exp (-2 * (-(Real.log (d * e ^ 2)) / 2)) = d * e ^ 2 := by
      rw [show -2 * (-(Real.log (d * e ^ 2)) / 2) = Real.log (d * e ^ 2) by ring, Real.exp_log hq]
    have h1' : Real.exp (2 * (-(Real.log (d * e ^ 2)) / 2)) = (d * e ^ 2)⁻¹ := by
      rw [show 2 * (-(Real.log (d * e ^ 2)) / 2) = -Real.log (d * e ^ 2) by ring, Real.exp_neg, Real.exp_log hq]
    refine ⟨-(Real.log (d * e ^ 2)) / 2, fun N => ⟨?_, ?_, ?_⟩, H _ ?_⟩
    · rw [PaperLean.ef_sq, h1]; unfold eps; ring
    · unfold lamK eps; rw [h1]; ring
    · unfold rhof2 eps; rw [h1']; field_simp
    · have h2 : e ^ 2 ≤ Real.exp (-2 * l) / d := by
        have := pow_le_pow_left₀ he.le hle 2
        rwa [Real.sq_sqrt (by positivity)] at this
      have h3 : d * e ^ 2 ≤ Real.exp (-2 * l) := by rw [le_div_iff₀ hd] at h2; linarith
      have h4 := Real.log_le_log hq h3
      rw [Real.log_exp] at h4
      linarith
  · rintro ⟨δbar, h0, h1, H⟩
    refine ⟨δbar, h0, h1, fun d hd hle => ?_⟩
    obtain ⟨E, hE, H⟩ := H d hd hle
    refine ⟨-(Real.log (d * E ^ 2)) / 2, fun ℓ hℓ => ?_⟩
    have hq : 0 < d * E ^ 2 := by positivity
    have h2 : Real.exp (-2 * ℓ) ≤ d * E ^ 2 := by
      rw [← Real.exp_log hq]; exact Real.exp_le_exp.2 (by linarith)
    have h3 : Real.exp (-2 * ℓ) / d ≤ E ^ 2 := by rw [div_le_iff₀ hd]; linarith
    obtain ⟨ℓ', hc, hcl⟩ := H (Real.sqrt (Real.exp (-2 * ℓ) / d)) (Real.sqrt_pos.2 (by positivity)) (by rw [← Real.sqrt_sq hE.le]; exact Real.sqrt_le_sqrt h3)
    have h4 : ℓ' = ℓ := ell_unique (by
      rw [(hc 0).1, Real.sq_sqrt (by positivity), PaperLean.ef_sq]; unfold eps; field_simp)
    rw [h4] at hcl
    exact hcl

/-- **the main theorem in terms of the charge `e` in the length unit of the sources**: for every ratio `κ > 0` and every small `δ₀` there is `E > 0` such that for EVERY charge `0 < e ≤ E` the lattice models with the spacing `ε_N = δ₀ 5⁻ᴺ`,
the squared lattice charge `e² ε_N`, the lattice quartic coupling `κ e² ε_N` and the squared vacuum value `ε_N / e²` have all the properties of the main theorem. -/
theorem mainThmK_couplings (κ : ℝ) (hκ : 0 < κ) : ∃ δbar : ℝ, 0 < δbar ∧ δbar ≤ (10 : ℝ) ^ (-399 : ℤ) ∧ ∀ δ₀ : ℝ, 0 < δ₀ → δ₀ ≤ δbar → ∃ E : ℝ, 0 < E ∧ ∀ e : ℝ, 0 < e → e ≤ E → ∃ ℓ : ℝ,
    (∀ N, ef ℓ N ^ 2 = e ^ 2 * eps δ₀ N ∧ lamK κ ℓ N = κ * e ^ 2 * eps δ₀ N ∧ rhof2 δ₀ ℓ N = eps δ₀ N / e ^ 2) ∧ ClausesK κ δ₀ ℓ := (goalK_couplings κ).1 (mainThmK κ hκ)

/-! ## the other results -/

/-- **Theorem A of the paper for every ratio.** -/
theorem theoremAK (κ : ℝ) (hκ : 0 < κ) : @PaperLean.TheoremA ⟨κ, hκ⟩ := @PaperLean.theoremAU ⟨κ, hκ⟩
/-- the sharper form of the theorem WITHOUT the clauses on the four-point function (`R3.GoalSharp`; it contains `GoalNT`, not `GoalK`), for every ratio. -/
theorem mainThmK_sharp (κ : ℝ) (hκ : 0 < κ) : @R3.GoalSharp ⟨κ, hκ⟩ := @PaperLean.mainThmU_sharp ⟨κ, hκ⟩
/-- the form without the clauses on the four-point function, for every ratio. -/
theorem mainThmK_NT (κ : ℝ) (hκ : 0 < κ) : @PaperLean.GoalNT ⟨κ, hκ⟩ := @PaperLean.mainThmU_NT ⟨κ, hκ⟩

/-- the squares of the bare masses in lattice units: `ε²` for the vector field, `8 κ ε²` for the scalar field. So the bare scalar mass is `√(8 κ)` times the bare vector mass, and every ratio of the two bare masses occurs. -/
theorem masses (κ δ₀ ℓ : ℝ) (N : ℕ) : ef ℓ N ^ 2 * rhof2 δ₀ ℓ N = eps δ₀ N ^ 2 ∧ 8 * lamK κ ℓ N * rhof2 δ₀ ℓ N = 8 * κ * eps δ₀ N ^ 2 := by
  have h1 := R10.photon δ₀ ℓ N
  refine ⟨h1, ?_⟩
  have h2 : lamK κ ℓ N = κ * ef ℓ N ^ 2 := by rw [PaperLean.ef_sq]; unfold lamK; ring
  rw [h2, ← h1]; ring

/-! ## `κ = 1/8` : the statement of the earlier version (with its definitions `GoalWith` and `ZboxNZ` put in) -/

/-- (earlier version) Quartic coupling `λ_f = e_f² / 8`. -/
def lamfOld (ℓ : ℝ) (N : ℕ) : ℝ := Real.exp (-2 * ℓ) / (8 * 5 ^ N)

/-- (earlier version) -/
def ZboxOld (δ₀ ℓ δm : ℝ) (N n : ℕ) (f : Source) : ℂ :=
  if h : n = 0 then 0 else
    @boxExpect n ⟨h⟩ (ef ℓ N) (lamfOld ℓ N) (rhof2 δ₀ ℓ N) δm (fun _ B m => Complex.exp (Complex.I * ((@Phi n ⟨h⟩ (eps δ₀ N) (ef ℓ N) f B m : ℝ) : ℂ)))

/-- (earlier version) -/
def IsLevelLimitOld (δ₀ ℓ : ℝ) (δm : ℕ → ℕ → ℝ) (j N : ℕ) (ZN : Source → ℂ) : Prop :=
  ∃ nk : ℕ → ℕ, Tendsto nk atTop atTop ∧ (∀ k, Admissible j N (nk k)) ∧
    ∀ f, IsTest f → Tendsto (fun k => ZboxOld δ₀ ℓ (δm N (nk k)) N (nk k) f) atTop (𝓝 (ZN f))

/-- (earlier version) the statement for the fixed ratio `λ = e²/8`. -/
def GoalOld : Prop :=
    ∃ δbar : ℝ, 0 < δbar ∧ δbar ≤ (10 : ℝ) ^ (-399 : ℤ) ∧ ∀ δ₀ : ℝ, 0 < δ₀ → δ₀ ≤ δbar →
    ∃ ℓmin : ℝ, ∀ ℓ : ℝ, ℓmin ≤ ℓ →
    ∃ (N₀ j : ℕ) (C m : ℝ) (δm : ℕ → ℕ → ℝ),
      0 < j ∧ Even j ∧ 0 < m ∧ (∀ N n, |δm N n| ≤ C / 5 ^ N) ∧
      ∃ Zlev : ℕ → Source → ℂ,
        (∀ N, N₀ ≤ N → IsLevelLimitOld δ₀ ℓ δm j N (Zlev N)) ∧
        (∃ Z : Source → ℂ, IsContinuumLimit Zlev Z) ∧
        (∀ Z : Source → ℂ, IsContinuumLimit Zlev Z →
            ReflectionPositive Z ∧ Gap (m / δ₀) Z ∧ PaperLean.NonTriv Z ∧ R6.Kur Z ∧ R6.SepKur Z)

theorem lamK_eighth : lamK (1 / 8) = lamfOld := by
  funext ℓ N
  unfold lamK lamfOld
  rw [div_mul_eq_mul_div, one_mul, div_div]

/-- **for `κ = 1/8` the new statement is the old one.** -/
theorem goalK_eighth : GoalK (1 / 8) ↔ GoalOld := by
  have h1 : ZboxK (1 / 8) = ZboxOld := by
    funext δ₀ ℓ δm N n f
    unfold ZboxK ZboxOld
    rw [lamK_eighth]
  have h2 : IsLevelLimitK (1 / 8) = IsLevelLimitOld := by
    funext δ₀ ℓ δm j N ZN
    unfold IsLevelLimitK IsLevelLimitOld
    rw [h1]
  unfold GoalK GoalOld
  rw [h2]

/-- the theorem of the earlier version. -/
theorem mainThmOld : GoalOld := goalK_eighth.1 (mainThmK _ (by norm_num))

end

end RK

#print axioms RK.mainThmK
#print axioms RK.goalK_iff
#print axioms RK.goalK_eighth
#print axioms RK.mainThmOld
#print axioms RK.plainK
#print axioms RK.goalK_couplings
#print axioms RK.mainThmK_couplings
#print axioms RK.masses
#print axioms RK.theoremAK
#print axioms RK.mainThmK_sharp
#print axioms RK.mainThmK_NT
