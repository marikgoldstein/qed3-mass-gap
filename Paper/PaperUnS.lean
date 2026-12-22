import PaperMinProof

/-!
# The scalar input `LitScalar` from two statements

`l2q h φ q` : the L² mean of a fine function over the unit cube `q` of the lattice of height `h`. `opS N h μ φ` : `(-Δ^η + μ) φ`, `η = 5^(-(N-h))`.
* `ScTool` : regularity, uniform in the spacing, in `μ ≥ 0` and in the torus: a function and its first difference quotients at a point are bounded by the
  L² means over the cubes within 2 and the maximum of `(-Δ^η + μ) φ` there. (Maximum principle; used for the gauge input too.)
* `ScL2` : L² decay for the operator with the block mean (Armstrong's `oneScale_blockDecay_fun`, balaban-lean, summed over the blocks).
* `litScalar_of : ScTool → ScL2 → LitScalar`, PROVED.
-/

set_option autoImplicit false

open Finset
open scoped BigOperators

namespace PaperLean

noncomputable section

namespace Unc

/-- the L² mean of a fine function over the unit cube `q` of the lattice of height `h`. -/
def l2q {M N : ℕ} [NeZero M] (h : ℕ) (φ : Si (side M N) → ℝ) (q : Si (side M h)) : ℝ :=
  Real.sqrt ((1 / 125 : ℝ) ^ (N - h) * ∑ x ∈ univ.filter (fun x : Si (side M N) => prj N h x = q), φ x ^ 2)

/-- `(-Δ^η + μ) φ` at the point `x`, `η = 5^(-(N-h))`. -/
def opS {M : ℕ} (N h : ℕ) (μ : ℝ) (φ : Si (side M N) → ℝ) (x : Si (side M N)) : ℝ :=
  (25 : ℝ) ^ (N - h) * ∑ ν : Fin 3, (2 * φ x - φ (x + ev _ ν) - φ (x - ev _ ν)) + μ * φ x

/-- **the scalar tool**: sup and gradient at a point from the L² means nearby and the maximum of `(-Δ^η + μ) φ` nearby, uniformly in the spacing, `μ ≥ 0`, the torus. -/
def ScTool : Prop := ∃ (M₁ : ℕ) (C : ℝ), 0 < M₁ ∧ 0 < C ∧ ∀ (M N h : ℕ) [NeZero M], 2 * M₁ ∣ M → h ≤ N → ∀ μ : ℝ, 0 ≤ μ → ∀ (φ : Si (side M N) → ℝ) (x₀ : Si (side M N)) (K G : ℝ),
  (∀ q : Si (side M h), NewLeanP5.dT q (prj N h x₀) ≤ 2 → l2q h φ q ≤ K) →
  (∀ x, NewLeanP5.dT (prj N h x) (prj N h x₀) ≤ 2 → |opS N h μ φ x| ≤ G) →
    |φ x₀| ≤ C * (K + G) ∧ ∀ ν, (5 : ℝ) ^ (N - h) * |φ (x₀ + ev _ ν) - φ x₀| ≤ C * (K + G)

/-- **L² decay** of the solution of `(-Δ^η + μ + a_κ P_κ) φ = f`, `f` bounded by `B` and 0 closer than `D` unit cubes. -/
def ScL2 : Prop := ∃ δ c : ℝ, 0 < δ ∧ 0 < c ∧ ∀ (M N h : ℕ) [NeZero M], h < N → ∀ μ : ℝ, 0 ≤ μ → ∀ φ f : Si (side M N) → ℝ,
  (∀ x, opS N h μ φ x + pin (N - h) * ((1 / 125 : ℝ) ^ (N - h) * ∑ x' ∈ univ.filter (fun x' : Si (side M N) => prj N h x' = prj N h x), φ x') = f x) →
    ∀ (q : Si (side M h)) (D : ℕ) (B : ℝ), (∀ x', |f x'| ≤ B) → (∀ x', f x' ≠ 0 → D ≤ NewLeanP5.dT q (prj N h x')) →
      l2q h φ q ≤ c * Real.exp (-δ * (D : ℝ)) * B

/-- a block mean is at most the L² mean. -/
theorem mean_le {M N : ℕ} [NeZero M] {h : ℕ} (hh : h ≤ N) (φ : Si (side M N) → ℝ) (q : Si (side M h)) :
    |(1 / 125 : ℝ) ^ (N - h) * ∑ x ∈ univ.filter (fun x : Si (side M N) => prj N h x = q), φ x| ≤ l2q h φ q := by
  have hc : ((univ.filter fun x : Si (side M N) => prj N h x = q).card : ℝ) = 125 ^ (N - h) := by exact_mod_cast MiP.card_fib hh q
  have h1 := sq_sum_le_card_mul_sum_sq (s := univ.filter fun x : Si (side M N) => prj N h x = q) (f := φ)
  rw [hc] at h1
  refine Real.abs_le_sqrt ?_
  have hp : (1 / 125 : ℝ) ^ (N - h) * 125 ^ (N - h) = 1 := by rw [← mul_pow]; norm_num
  have h0 : (0 : ℝ) ≤ (1 / 125 : ℝ) ^ (N - h) := by positivity
  calc _ = (1 / 125 : ℝ) ^ (N - h) * ((1 / 125 : ℝ) ^ (N - h) * (∑ x ∈ univ.filter (fun x : Si (side M N) => prj N h x = q), φ x) ^ 2) := by ring
    _ ≤ (1 / 125 : ℝ) ^ (N - h) * ((1 / 125 : ℝ) ^ (N - h) * (125 ^ (N - h) * ∑ x ∈ univ.filter (fun x : Si (side M N) => prj N h x = q), φ x ^ 2)) := by gcongr
    _ = (1 / 125 : ℝ) ^ (N - h) * (((1 / 125 : ℝ) ^ (N - h) * 125 ^ (N - h)) * ∑ x ∈ univ.filter (fun x : Si (side M N) => prj N h x = q), φ x ^ 2) := by ring
    _ = _ := by rw [hp, one_mul]

/-- **the scalar input from the two statements.** -/
theorem litScalar_of (h1 : ScTool) (h2 : ScL2) : LitScalar := by
  obtain ⟨M₁, C, hM, hC, H1⟩ := h1
  obtain ⟨δ, c, hδ, hc, H2⟩ := h2
  refine ⟨M₁, δ, C * (c * Real.exp (2 * δ) + (Real.exp (2 * δ) + 2 * (c * Real.exp (2 * δ)))), hM, hδ, by positivity, ?_⟩
  intro M N h _ hdiv hhN μ hμ φ f heq x D B hB hsupp
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB x)
  set e := Real.exp (-δ * (D : ℝ)) with he
  have he0 : 0 < e := Real.exp_pos _
  -- the L² means within 2 of the point
  have k1 : ∀ q : Si (side M h), NewLeanP5.dT q (prj N h x) ≤ 2 → l2q h φ q ≤ c * Real.exp (2 * δ) * (e * B) := by
    intro q hq
    have h3 := H2 M N h hhN μ hμ.le φ f heq q (D - 2) B hB fun x' hx' => by
      have a1 := hsupp x' hx'
      have a2 := MiP.dT_tri (prj N h x) q (prj N h x')
      rw [MiP.dT_comm (prj N h x) q] at a2
      omega
    refine h3.trans ?_
    have h4 : Real.exp (-δ * ((D - 2 : ℕ) : ℝ)) ≤ Real.exp (2 * δ) * e := by
      rw [he, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have : (D : ℝ) ≤ ((D - 2 : ℕ) : ℝ) + 2 := by exact_mod_cast (show D ≤ D - 2 + 2 by omega)
      nlinarith
    calc _ ≤ c * (Real.exp (2 * δ) * e) * B := by gcongr
      _ = _ := by ring
  -- the right side within 2 of the point
  have k3 : ∀ x', NewLeanP5.dT (prj N h x') (prj N h x) ≤ 2 → |f x'| ≤ Real.exp (2 * δ) * (e * B) := by
    intro x' hx'
    by_cases h0 : f x' = 0
    · rw [h0, abs_zero]; positivity
    · have a1 := hsupp x' h0
      rw [MiP.dT_comm] at a1
      have a2 : (D : ℝ) ≤ 2 := by exact_mod_cast a1.trans hx'
      have a3 : 1 ≤ Real.exp (2 * δ) * e := by
        rw [he, ← Real.exp_add]
        exact Real.one_le_exp (by nlinarith)
      calc |f x'| ≤ 1 * B := by rw [one_mul]; exact hB x'
        _ ≤ (Real.exp (2 * δ) * e) * B := by gcongr
        _ = _ := by ring
  obtain ⟨p1, p2⟩ := MiP.pin_bd (κ := N - h) (by omega)
  have k4 : ∀ x', NewLeanP5.dT (prj N h x') (prj N h x) ≤ 2 → |opS N h μ φ x'| ≤ (Real.exp (2 * δ) + 2 * (c * Real.exp (2 * δ))) * (e * B) := by
    intro x' hx'
    have a1 : opS N h μ φ x' = f x' - pin (N - h) * ((1 / 125 : ℝ) ^ (N - h) * ∑ x'' ∈ univ.filter (fun x'' : Si (side M N) => prj N h x'' = prj N h x'), φ x'') := by
      have := heq x'
      unfold opS
      linarith
    have a2 := (mean_le hhN.le φ (prj N h x')).trans (k1 _ hx')
    rw [a1]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ pin (N - h))]
    have a3 : pin (N - h) * |(1 / 125 : ℝ) ^ (N - h) * ∑ x'' ∈ univ.filter (fun x'' : Si (side M N) => prj N h x'' = prj N h x'), φ x''| ≤ 2 * (c * Real.exp (2 * δ) * (e * B)) := by
      refine mul_le_mul p2 a2 (abs_nonneg _) (by norm_num)
    have := k3 x' hx'
    calc _ ≤ Real.exp (2 * δ) * (e * B) + 2 * (c * Real.exp (2 * δ) * (e * B)) := add_le_add this a3
      _ = _ := by ring
  obtain ⟨b1, b2⟩ := H1 M N h hdiv hhN.le μ hμ.le φ x _ _ k1 k4
  have b3 : C * (c * Real.exp (2 * δ) * (e * B) + (Real.exp (2 * δ) + 2 * (c * Real.exp (2 * δ))) * (e * B)) =
      C * (c * Real.exp (2 * δ) + (Real.exp (2 * δ) + 2 * (c * Real.exp (2 * δ)))) * e * B := by ring
  rw [b3] at b1 b2
  exact ⟨b1, b2⟩

end Unc

end

end PaperLean

#print axioms PaperLean.Unc.litScalar_of
