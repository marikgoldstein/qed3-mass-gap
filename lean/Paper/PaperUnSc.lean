import PaperUnS

/-!
# The scalar tool `Unc.ScTool`, proved

`Unc.scTool : ScTool` with `M₁ = 1` and `C = 2 · 10^10`: the value and the difference quotients of a function on the fine lattice at a point are bounded by the L² means
over the unit cubes within 2 and the maximum of `(-Δ^η + μ) φ` there, uniformly in the spacing, in `μ ≥ 0` and in the torus. The proof uses only the discrete maximum principle.
All analysis is done for functions on `ℤ³` (`V`); a function on the torus is read there through `em x v = x + v`, which need not be injective.
* A (`gradA`): gradient at the scale `ρ`. The difference across a reflected hyperplane, `wd`, is compared with a quadratic barrier `br` on a half box (`minP`, `wd_le`):
  `|f (c + e ν) - f c| ≤ 20 S / ρ + 4 ρ g` if `|f| ≤ S` and `|(-Δ₁ + μ) f| ≤ g` within `ρ + 1` of `c`.
* B (`supB`): value at the centre of a box of radius `R` from the sum of the squares over the box: at a maximum of `(R + 1 - |v|)³ f(v)²` the function is, by A, large on a box of a
  comparable size (`near`).
* C (`sum_box`, `supC`, `allC`): the box with `2 R + 1 = 5^(N-h)` points per side goes injectively into the torus and lies over at most 27 unit cubes; then A at the scale `5^(N-h) - 1`.
-/

set_option autoImplicit false

open Finset
open scoped BigOperators

namespace PaperLean
namespace ScT

noncomputable section

/-! ## A. the gradient at a scale -/

/-- integer vectors. -/
abbrev V := Fin 3 → ℤ

/-- the unit vector of `ℤ³`. -/
def e (ν : Fin 3) : V := Pi.single ν 1

/-- `-Δ₁ + μ` on `ℤ³`. -/
def L (μ : ℝ) (f : V → ℝ) (v : V) : ℝ := ∑ κ : Fin 3, (2 * f v - f (v + e κ) - f (v - e κ)) + μ * f v

/-- the discrete minimum principle on a finite set. -/
theorem minP {μ : ℝ} (hμ : 0 ≤ μ) (B : Finset V) (u : V → ℝ)
    (h : ∀ v ∈ B, u v < 0 → 0 < L μ u v ∧ ∀ κ, (v + e κ ∈ B ∨ 0 ≤ u (v + e κ)) ∧ (v - e κ ∈ B ∨ 0 ≤ u (v - e κ))) :
    ∀ v ∈ B, 0 ≤ u v := by
  intro v₀ hv₀
  by_contra hneg
  rw [not_le] at hneg
  obtain ⟨v, hv, hmin⟩ := B.exists_min_image u ⟨v₀, hv₀⟩
  have huv : u v < 0 := (hmin v₀ hv₀).trans_lt hneg
  obtain ⟨h1, h2⟩ := h v hv huv
  have h3 : ∑ κ : Fin 3, (2 * u v - u (v + e κ) - u (v - e κ)) ≤ 0 := by
    refine Finset.sum_nonpos fun κ _ => ?_
    have a1 : u v ≤ u (v + e κ) := (h2 κ).1.elim (fun h => hmin _ h) fun h => huv.le.trans h
    have a2 : u v ≤ u (v - e κ) := (h2 κ).2.elim (fun h => hmin _ h) fun h => huv.le.trans h
    linarith
  have h4 : μ * u v ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hμ huv.le
  unfold L at h1
  linarith

/-- the reflection of the coordinate `ν`. -/
def rf (ν : Fin 3) (v : V) : V := Function.update v ν (-(v ν))

theorem rf_apply (ν : Fin 3) (v : V) (i : Fin 3) : rf ν v i = if i = ν then -(v i) else v i := by
  unfold rf
  by_cases h : i = ν
  · subst h; simp
  · simp [h]

theorem e_apply (ν i : Fin 3) : e ν i = if i = ν then 1 else 0 := by
  unfold e
  by_cases h : i = ν
  · subst h; simp
  · simp [h]

theorem rf_add_self (ν : Fin 3) (v : V) : rf ν (v + e ν) = rf ν v - e ν := by
  ext i; simp only [rf_apply, Pi.add_apply, Pi.sub_apply, e_apply]; split_ifs <;> ring
theorem rf_sub_self (ν : Fin 3) (v : V) : rf ν (v - e ν) = rf ν v + e ν := by
  ext i; simp only [rf_apply, Pi.add_apply, Pi.sub_apply, e_apply]; split_ifs <;> ring
theorem rf_add_ne {ν κ : Fin 3} (h : κ ≠ ν) (v : V) : rf ν (v + e κ) = rf ν v + e κ := by
  ext i; simp only [rf_apply, Pi.add_apply, e_apply]; split_ifs with h1 h2 <;> first | exact absurd (h2.symm.trans h1) h | ring
theorem rf_sub_ne {ν κ : Fin 3} (h : κ ≠ ν) (v : V) : rf ν (v - e κ) = rf ν v - e κ := by
  ext i; simp only [rf_apply, Pi.sub_apply, e_apply]; split_ifs with h1 h2 <;> first | exact absurd (h2.symm.trans h1) h | ring

/-- the difference across the reflected hyperplane. -/
def wd (ν : Fin 3) (f : V → ℝ) (v : V) : ℝ := f (v + e ν) - f (rf ν v)

theorem L_wd (μ : ℝ) (ν : Fin 3) (f : V → ℝ) (v : V) : L μ (wd ν f) v = L μ f (v + e ν) - L μ f (rf ν v) := by
  have h : ∀ κ : Fin 3, 2 * wd ν f v - wd ν f (v + e κ) - wd ν f (v - e κ) =
      (2 * f (v + e ν) - f (v + e ν + e κ) - f (v + e ν - e κ)) - (2 * f (rf ν v) - f (rf ν v + e κ) - f (rf ν v - e κ)) := by
    intro κ
    have a1 : v + e κ + e ν = v + e ν + e κ := by abel
    have a2 : v - e κ + e ν = v + e ν - e κ := by abel
    unfold wd
    rw [a1, a2]
    by_cases hκ : κ = ν
    · subst hκ; rw [rf_add_self, rf_sub_self]; ring
    · rw [rf_add_ne hκ, rf_sub_ne hκ]; ring
  unfold L
  rw [Finset.sum_congr rfl fun κ _ => h κ, Finset.sum_sub_distrib]
  unfold wd
  ring

/-- the barrier. -/
def br (ν : Fin 3) (α β T : ℝ) (v : V) : ℝ := α * (∑ i, (v i : ℝ) ^ 2 - (v ν : ℝ) ^ 2) + β * (((v ν : ℝ) + 1) - ((v ν : ℝ) + 1) ^ 2 / (2 * T))

theorem L_br (μ : ℝ) (ν : Fin 3) (α β : ℝ) {T : ℝ} (hT : 0 < T) (v : V) : L μ (br ν α β T) v = β / T - 4 * α + μ * br ν α β T v := by
  unfold L
  congr 1
  fin_cases ν <;> (simp [br, Fin.sum_univ_three, e_apply]; field_simp; ring)

theorem L_sub (μ : ℝ) (f g : V → ℝ) (v : V) : L μ (fun v => f v - g v) v = L μ f v - L μ g v := by
  unfold L; simp only [Fin.sum_univ_three]; ring

theorem L_neg (μ : ℝ) (f : V → ℝ) (v : V) : L μ (fun v => -f v) v = -L μ f v := by
  unfold L; simp only [Fin.sum_univ_three]; ring

/-- the half box. -/
def hb (ν : Fin 3) (ρ : ℕ) : Finset V := Fintype.piFinset fun i => if i = ν then Finset.Icc 0 (ρ : ℤ) else Finset.Icc (-(ρ : ℤ)) ρ

theorem mem_hb {ν : Fin 3} {ρ : ℕ} {v : V} : v ∈ hb ν ρ ↔ (0 ≤ v ν ∧ v ν ≤ ρ) ∧ ∀ i, i ≠ ν → -(ρ : ℤ) ≤ v i ∧ v i ≤ ρ := by
  unfold hb
  rw [Fintype.mem_piFinset]
  constructor
  · intro h
    refine ⟨by simpa using h ν, fun i hi => by simpa [hi] using h i⟩
  · rintro ⟨h1, h2⟩ i
    by_cases hi : i = ν
    · subst hi; simpa using h1
    · simpa [hi] using h2 i hi

theorem sum_sq_ge (ν : Fin 3) (v : V) : 0 ≤ ∑ i, (v i : ℝ) ^ 2 - (v ν : ℝ) ^ 2 := by
  have := Finset.single_le_sum (f := fun i => (v i : ℝ) ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ ν)
  simpa using this

theorem sum_sq_ge' {ν i : Fin 3} (hi : i ≠ ν) (v : V) : (v i : ℝ) ^ 2 ≤ ∑ i, (v i : ℝ) ^ 2 - (v ν : ℝ) ^ 2 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ν), add_sub_cancel_left]
  exact Finset.single_le_sum (f := fun i => (v i : ℝ) ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_erase.2 ⟨hi, Finset.mem_univ i⟩)

/-- the barrier lies above `β t / 2` for `0 ≤ t ≤ T`. -/
theorem br_ge {ν : Fin 3} {α β T : ℝ} (hβ : 0 ≤ β) (hT : 0 < T) {v : V} (h0 : 0 ≤ (v ν : ℝ) + 1) (h1 : (v ν : ℝ) + 1 ≤ T) :
    α * (∑ i, (v i : ℝ) ^ 2 - (v ν : ℝ) ^ 2) + β * (((v ν : ℝ) + 1) / 2) ≤ br ν α β T v := by
  unfold br
  have h2 : ((v ν : ℝ) + 1) ^ 2 / (2 * T) ≤ ((v ν : ℝ) + 1) / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have h3 : β * (((v ν : ℝ) + 1) / 2) ≤ β * (((v ν : ℝ) + 1) - ((v ν : ℝ) + 1) ^ 2 / (2 * T)) := mul_le_mul_of_nonneg_left (by linarith) hβ
  linarith

/-- **the comparison** of the reflected difference with the barrier. -/
theorem wd_le {μ S g : ℝ} (hμ : 0 ≤ μ) (hS0 : 0 < S) (hg0 : 0 ≤ g) {ρ : ℕ} (hρ : 1 ≤ ρ) (ν : Fin 3) (f : V → ℝ)
    (hS : ∀ v : V, (∀ i, |v i| ≤ (ρ : ℤ) + 1) → |f v| ≤ S) (hg : ∀ v : V, (∀ i, |v i| ≤ (ρ : ℤ) + 1) → |L μ f v| ≤ g)
    {α β : ℝ} (hα : α = 2 * S / (ρ : ℝ) ^ 2) (hβ : β = ((ρ : ℝ) + 1) * (2 * g + 4 * α) + 4 * S / ((ρ : ℝ) + 1)) :
    ∀ v ∈ hb ν ρ, 0 ≤ br ν α β ((ρ : ℝ) + 1) v - wd ν f v := by
  have hρ' : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hT : (0 : ℝ) < (ρ : ℝ) + 1 := by linarith
  have hα0 : 0 < α := by rw [hα]; positivity
  have hβ0 : 0 < β := by rw [hβ]; positivity
  -- the points used
  have q1 : ∀ v ∈ hb ν ρ, ∀ i, |(v + e ν) i| ≤ (ρ : ℤ) + 1 := by
    intro v hv i
    obtain ⟨h1, h2⟩ := mem_hb.1 hv
    rw [Pi.add_apply, e_apply, abs_le]
    by_cases hi : i = ν
    · subst hi; simp only [ite_true]; omega
    · have := h2 i hi; simp only [hi, ite_false]; omega
  have q2 : ∀ v ∈ hb ν ρ, ∀ i, |(rf ν v) i| ≤ (ρ : ℤ) + 1 := by
    intro v hv i
    obtain ⟨h1, h2⟩ := mem_hb.1 hv
    rw [rf_apply, abs_le]
    by_cases hi : i = ν
    · subst hi; simp only [ite_true]; omega
    · have := h2 i hi; simp only [hi, ite_false]; omega
  have hw : ∀ v ∈ hb ν ρ, wd ν f v ≤ 2 * S := by
    intro v hv
    have a1 := abs_le.1 (hS _ (q1 v hv))
    have a2 := abs_le.1 (hS _ (q2 v hv))
    unfold wd; linarith [a1.2, a2.1]
  have hLw : ∀ v ∈ hb ν ρ, L μ (wd ν f) v ≤ 2 * g := by
    intro v hv
    have a1 := abs_le.1 (hg _ (q1 v hv))
    have a2 := abs_le.1 (hg _ (q2 v hv))
    rw [L_wd]; linarith [a1.2, a2.1]
  have hbd : ∀ v ∈ hb ν ρ, α * (∑ i, (v i : ℝ) ^ 2 - (v ν : ℝ) ^ 2) + β * (((v ν : ℝ) + 1) / 2) ≤ br ν α β ((ρ : ℝ) + 1) v := by
    intro v hv
    obtain ⟨⟨h1, h2⟩, -⟩ := mem_hb.1 hv
    have h1' : (0 : ℝ) ≤ v ν := by exact_mod_cast h1
    have h2' : (v ν : ℝ) ≤ ρ := by exact_mod_cast h2
    exact br_ge hβ0.le hT (by linarith) (by linarith)
  have hb0 : ∀ v ∈ hb ν ρ, 0 ≤ br ν α β ((ρ : ℝ) + 1) v := by
    intro v hv
    refine le_trans ?_ (hbd v hv)
    have h1' : (0 : ℝ) ≤ v ν := by exact_mod_cast (mem_hb.1 hv).1.1
    have := mul_nonneg hα0.le (sum_sq_ge ν v)
    positivity
  refine minP hμ (hb ν ρ) (fun v => br ν α β ((ρ : ℝ) + 1) v - wd ν f v) ?_
  intro v hv hneg
  obtain ⟨⟨h1, h2⟩, h3⟩ := mem_hb.1 hv
  have h1' : (0 : ℝ) ≤ v ν := by exact_mod_cast h1
  -- not on the outer boundary
  have k1 : v ν ≠ ρ := by
    intro h
    have h' : (v ν : ℝ) = ρ := by exact_mod_cast h
    have a1 := hbd v hv
    have a2 := mul_nonneg hα0.le (sum_sq_ge ν v)
    have a3 : 2 * S ≤ β * (((v ν : ℝ) + 1) / 2) := by
      rw [h', hβ]
      have : 4 * S / ((ρ : ℝ) + 1) * (((ρ : ℝ) + 1) / 2) = 2 * S := by field_simp; ring
      have b : 0 ≤ ((ρ : ℝ) + 1) * (2 * g + 4 * α) * (((ρ : ℝ) + 1) / 2) := by positivity
      rw [add_mul, this]; linarith
    have := hw v hv
    linarith
  have k2 : ∀ i, i ≠ ν → v i ≠ ρ ∧ v i ≠ -(ρ : ℤ) := by
    intro i hi
    have key : (v i : ℝ) ^ 2 = (ρ : ℝ) ^ 2 → False := by
      intro h
      have a1 := hbd v hv
      have a2 := mul_le_mul_of_nonneg_left (sum_sq_ge' hi v) hα0.le
      have a3 : α * (v i : ℝ) ^ 2 = 2 * S := by rw [h, hα]; field_simp
      have a4 : 0 ≤ β * (((v ν : ℝ) + 1) / 2) := by positivity
      have := hw v hv
      linarith
    refine ⟨fun h => key ?_, fun h => key ?_⟩
    · rw [h]; push_cast; ring
    · rw [h]; push_cast; ring
  constructor
  · rw [L_sub, L_br _ _ _ _ hT]
    have a1 := hLw v hv
    have a2 := mul_nonneg hμ (hb0 v hv)
    have a3 : β / ((ρ : ℝ) + 1) = 2 * g + 4 * α + 4 * S / ((ρ : ℝ) + 1) ^ 2 := by rw [hβ]; field_simp
    have a4 : 0 < 4 * S / ((ρ : ℝ) + 1) ^ 2 := by positivity
    rw [a3]; linarith
  · intro κ
    by_cases hκ : κ = ν
    · subst hκ
      constructor
      · left
        refine mem_hb.2 ⟨?_, fun i hi => ?_⟩
        · rw [Pi.add_apply, e_apply]; simp only [ite_true]; omega
        · have := h3 i hi
          rw [Pi.add_apply, e_apply]; simp only [hi, ite_false]; omega
      · by_cases h0 : v κ = 0
        · right
          have a0 : (v κ : ℝ) = 0 := by exact_mod_cast h0
          have a1 : wd κ f (v - e κ) = -wd κ f v := by
            have b1 : rf κ v = v := by
              ext i; rw [rf_apply]; split_ifs with h
              · subst h; rw [h0]; ring
              · rfl
            unfold wd
            rw [rf_sub_self, b1, sub_add_cancel]; ring
          have a2 : br κ α β ((ρ : ℝ) + 1) (v - e κ) = α * (∑ i, (v i : ℝ) ^ 2 - (v κ : ℝ) ^ 2) := by
            have b1 : ((v - e κ) κ : ℝ) = -1 := by rw [Pi.sub_apply, e_apply, h0]; simp
            have b2 : ∑ i, ((v - e κ) i : ℝ) ^ 2 - ((v - e κ) κ : ℝ) ^ 2 = ∑ i, (v i : ℝ) ^ 2 - (v κ : ℝ) ^ 2 := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ κ), add_sub_cancel_left, ← Finset.add_sum_erase _ _ (Finset.mem_univ κ), add_sub_cancel_left]
              refine Finset.sum_congr rfl fun i hi => ?_
              rw [Pi.sub_apply, e_apply, ite_eq_right (Finset.ne_of_mem_erase hi), sub_zero]
            unfold br
            rw [b2, b1]; ring
          have a3 := mul_nonneg hα0.le (sum_sq_ge κ v)
          have a4 := hb0 v hv
          rw [a1, a2]; linarith
        · left
          refine mem_hb.2 ⟨?_, fun i hi => ?_⟩
          · rw [Pi.sub_apply, e_apply]; simp only [ite_true]; omega
          · have := h3 i hi
            rw [Pi.sub_apply, e_apply]; simp only [hi, ite_false]; omega
    · have hκ' := k2 κ hκ
      have hκ3 := h3 κ hκ
      constructor
      · left
        refine mem_hb.2 ⟨?_, fun i hi => ?_⟩
        · rw [Pi.add_apply, e_apply]; simp only [Ne.symm hκ, ite_false]; omega
        · have := h3 i hi
          rw [Pi.add_apply, e_apply]; split_ifs with h
          · subst h; omega
          · omega
      · left
        refine mem_hb.2 ⟨?_, fun i hi => ?_⟩
        · rw [Pi.sub_apply, e_apply]; simp only [Ne.symm hκ, ite_false]; omega
        · have := h3 i hi
          rw [Pi.sub_apply, e_apply]; split_ifs with h
          · subst h; omega
          · omega

/-- the one-sided gradient estimate at the scale `ρ`. -/
theorem grad1 {μ S g : ℝ} (hμ : 0 ≤ μ) {ρ : ℕ} (hρ : 1 ≤ ρ) (ν : Fin 3) (f : V → ℝ)
    (hS : ∀ v : V, (∀ i, |v i| ≤ (ρ : ℤ) + 1) → |f v| ≤ S) (hg : ∀ v : V, (∀ i, |v i| ≤ (ρ : ℤ) + 1) → |L μ f v| ≤ g) :
    f (e ν) - f 0 ≤ 20 * S / ρ + 4 * ρ * g := by
  have hρ' : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have z0 : ∀ i, |(0 : V) i| ≤ (ρ : ℤ) + 1 := fun i => by simp; omega
  have z1 : ∀ i, |(e ν) i| ≤ (ρ : ℤ) + 1 := fun i => by rw [e_apply]; split_ifs <;> simp; omega
  have hS0 : 0 ≤ S := (abs_nonneg _).trans (hS 0 z0)
  have hg0 : 0 ≤ g := (abs_nonneg _).trans (hg 0 z0)
  rcases hS0.eq_or_lt with h | hpos
  · have a1 := abs_le.1 (hS 0 z0)
    have a2 := abs_le.1 (hS _ z1)
    rw [← h] at a1 a2 ⊢
    have : 0 ≤ 4 * (ρ : ℝ) * g := by positivity
    simp only [mul_zero, zero_div, zero_add]; linarith [a1.1, a2.2]
  · have h1 := wd_le hμ hpos hg0 hρ ν f hS hg rfl rfl 0 (mem_hb.2 ⟨by simp, fun i _ => by simp⟩)
    have h2 : wd ν f 0 = f (e ν) - f 0 := by
      have : rf ν 0 = 0 := by ext i; rw [rf_apply]; simp
      unfold wd; rw [this, zero_add]
    rw [h2] at h1
    refine (sub_nonneg.1 h1).trans ?_
    have hT : (0 : ℝ) < (ρ : ℝ) + 1 := by linarith
    set α := 2 * S / (ρ : ℝ) ^ 2 with hα
    have hα0 : 0 < α := by positivity
    set β := ((ρ : ℝ) + 1) * (2 * g + 4 * α) + 4 * S / ((ρ : ℝ) + 1) with hβ
    have hβ0 : 0 < β := by positivity
    have h3 : br ν α β ((ρ : ℝ) + 1) 0 ≤ β := by
      have : br ν α β ((ρ : ℝ) + 1) 0 = β * (1 - 1 / (2 * ((ρ : ℝ) + 1))) := by unfold br; simp
      rw [this]
      have : 0 ≤ 1 / (2 * ((ρ : ℝ) + 1)) := by positivity
      nlinarith
    refine h3.trans ?_
    have h4 : 4 * S / ((ρ : ℝ) + 1) ≤ 4 * S / ρ := by gcongr; linarith
    have h5 : ((ρ : ℝ) + 1) * (2 * g + 4 * α) ≤ (2 * ρ) * (2 * g + 4 * α) := by gcongr; linarith
    have h6 : (2 * (ρ : ℝ)) * (2 * g + 4 * α) = 4 * ρ * g + 16 * S / ρ := by rw [hα]; field_simp; ring
    have h7 : 16 * S / (ρ : ℝ) + 4 * S / ρ = 20 * S / ρ := by ring
    rw [hβ]; linarith

/-- **A. the gradient estimate at the scale `ρ`** on `ℤ³`, about any centre. -/
theorem gradA {μ S g : ℝ} (hμ : 0 ≤ μ) {ρ : ℕ} (hρ : 1 ≤ ρ) (ν : Fin 3) (f : V → ℝ) (c : V)
    (hS : ∀ v : V, (∀ i, |v i - c i| ≤ (ρ : ℤ) + 1) → |f v| ≤ S) (hg : ∀ v : V, (∀ i, |v i - c i| ≤ (ρ : ℤ) + 1) → |L μ f v| ≤ g) :
    |f (c + e ν) - f c| ≤ 20 * S / ρ + 4 * ρ * g := by
  have hL : ∀ v, L μ (fun v => f (c + v)) v = L μ f (c + v) := by
    intro v; unfold L; simp only [add_assoc, add_sub_assoc]
  have p1 : ∀ v : V, (∀ i, |v i| ≤ (ρ : ℤ) + 1) → ∀ i, |(c + v) i - c i| ≤ (ρ : ℤ) + 1 := fun v hv i => by
    rw [Pi.add_apply, add_sub_cancel_left]; exact hv i
  have h1 := grad1 hμ hρ ν (fun v => f (c + v)) (fun v hv => hS _ (p1 v hv)) (fun v hv => by rw [hL]; exact hg _ (p1 v hv))
  have h2 := grad1 hμ hρ ν (fun v => -f (c + v)) (fun v hv => by rw [abs_neg]; exact hS _ (p1 v hv))
    (fun v hv => by rw [L_neg μ (fun v => f (c + v)), abs_neg, hL]; exact hg _ (p1 v hv))
  simp only [add_zero] at h1 h2
  rw [abs_le]; constructor <;> linarith

/-! ## B. the value from the sum of the squares -/

/-- the box of radius `m` about `c`. -/
def bx (c : V) (m : ℕ) : Finset V := Fintype.piFinset fun i => Finset.Icc (c i - m) (c i + m)

theorem mem_bx {c v : V} {m : ℕ} : v ∈ bx c m ↔ ∀ i, |v i - c i| ≤ m := by
  unfold bx
  rw [Fintype.mem_piFinset]
  refine forall_congr' fun i => ?_
  rw [Finset.mem_Icc, abs_le]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem card_bx (c : V) (m : ℕ) : (bx c m).card = (2 * m + 1) ^ 3 := by
  unfold bx
  rw [Fintype.card_piFinset]
  have : ∀ i, (Finset.Icc (c i - m) (c i + m)).card = 2 * m + 1 := by
    intro i; rw [Int.card_Icc]; omega
  simp [this]

/-- the distance from the centre. -/
def nm (v : V) : ℕ := univ.sup fun i => (v i).natAbs

theorem nm_le {v : V} {r : ℕ} : nm v ≤ r ↔ ∀ i, (v i).natAbs ≤ r := by
  unfold nm; simp [Finset.sup_le_iff]

theorem le_nm (v : V) (i : Fin 3) : (v i).natAbs ≤ nm v := nm_le.1 le_rfl i

/-- a function with small differences in a box changes little in the box. -/
theorem path {f : V → ℝ} {c : V} {m : ℕ} {δ : ℝ} (h : ∀ v : V, (∀ i, |v i - c i| ≤ m) → ∀ ν, |f (v + e ν) - f v| ≤ δ) :
    ∀ (n : ℕ) (v : V), (∀ i, |v i - c i| ≤ m) → ∑ i, (v i - c i).natAbs = n → |f v - f c| ≤ n * δ := by
  intro n
  induction n with
  | zero =>
    intro v _ hs
    have : v = c := by
      ext i
      have := (Finset.sum_eq_zero_iff.1 hs) i (Finset.mem_univ i)
      omega
    rw [this]; simp
  | succ n ih =>
    intro v hv hs
    have hex : ∃ i, v i - c i ≠ 0 := by
      by_contra hno
      push Not at hno
      simp [hno] at hs
    obtain ⟨i, hi⟩ := hex
    have hvi := abs_le.1 (hv i)
    have hsplit : ∀ w : V, (∀ j, j ≠ i → w j = v j) → (w i - c i).natAbs + 1 = (v i - c i).natAbs → ∑ j, (w j - c j).natAbs = n := by
      intro w hw1 hw2
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hs ⊢
      have : ∑ j ∈ univ.erase i, (w j - c j).natAbs = ∑ j ∈ univ.erase i, (v j - c j).natAbs :=
        Finset.sum_congr rfl fun j hj => by rw [hw1 j (Finset.ne_of_mem_erase hj)]
      omega
    rcases lt_or_gt_of_ne hi with hlt | hgt
    · -- the point below
      have hw : ∀ j, (v + e i) j = if j = i then v i + 1 else v j := by
        intro j; rw [Pi.add_apply, e_apply]; split_ifs with h
        · rw [h]
        · ring
      have a1 := ih (v + e i) (fun j => by
        rw [hw]; split_ifs with h
        · subst h; rw [abs_le]; omega
        · exact hv j) (hsplit _ (fun j hj => by rw [hw]; simp [hj]) (by rw [hw]; simp only [ite_true]; omega))
      have a2 := h v hv i
      have a3 : |f v - f c| ≤ |f (v + e i) - f c| + |f (v + e i) - f v| := by
        rw [abs_sub_comm (f (v + e i)) (f v), add_comm]; exact abs_sub_le _ _ _
      push_cast; linarith
    · have hw : ∀ j, (v - e i) j = if j = i then v i - 1 else v j := by
        intro j; rw [Pi.sub_apply, e_apply]; split_ifs with h
        · rw [h]
        · ring
      have hw2 : ∀ j, |(v - e i) j - c j| ≤ m := fun j => by
        rw [hw]; split_ifs with h
        · subst h; rw [abs_le]; omega
        · exact hv j
      have a1 := ih (v - e i) hw2 (hsplit _ (fun j hj => by rw [hw]; simp [hj]) (by rw [hw]; simp only [ite_true]; omega))
      have a2 := h (v - e i) hw2 i
      rw [sub_add_cancel] at a2
      have a3 : |f v - f c| ≤ |f v - f (v - e i)| + |f (v - e i) - f c| := abs_sub_le _ _ _
      push_cast; linarith

theorem path' {f : V → ℝ} {c : V} {m : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (h : ∀ v : V, (∀ i, |v i - c i| ≤ m) → ∀ ν, |f (v + e ν) - f v| ≤ δ)
    (v : V) (hv : ∀ i, |v i - c i| ≤ m) : |f v - f c| ≤ 3 * m * δ := by
  refine (path h _ v hv rfl).trans ?_
  have h1 : ∑ i, (v i - c i).natAbs ≤ 3 * m := by
    refine (Finset.sum_le_card_nsmul _ _ m fun i _ => ?_).trans (by simp)
    have := hv i; rw [Int.abs_eq_natAbs] at this; omega
  have h2 : ((∑ i, (v i - c i).natAbs : ℕ) : ℝ) ≤ 3 * m := by exact_mod_cast h1
  exact mul_le_mul_of_nonneg_right h2 hδ

/-- near a maximum of the weighted square the function is large on a box of a comparable size. -/
theorem near {μ g : ℝ} (hμ : 0 ≤ μ) (hg0 : 0 ≤ g) {R : ℕ} {f : V → ℝ} (hg : ∀ v : V, (∀ i, |v i| ≤ (R : ℤ)) → |L μ f v| ≤ g)
    {v₁ : V} (hv₁ : nm v₁ ≤ R) (hmax : ∀ v, nm v ≤ R → ((R + 1 - nm v : ℕ) : ℝ) ^ 3 * f v ^ 2 ≤ ((R + 1 - nm v₁ : ℕ) : ℝ) ^ 3 * f v₁ ^ 2)
    {m : ℕ} (hm1 : 1 ≤ m) (hm : 724 * m ≤ R + 1 - nm v₁) (v : V) (hv : ∀ i, |v i - v₁ i| ≤ m) :
    |f v - f v₁| ≤ |f v₁| / 2 + 4320 * (m : ℝ) ^ 2 * g := by
  have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  -- the points within 361 m + 1
  have h0 : ∀ v : V, (∀ i, |v i - v₁ i| ≤ 361 * (m : ℤ) + 1) → nm v ≤ R ∧ |f v| ≤ 3 * |f v₁| := by
    intro v hv
    have a1 : nm v ≤ nm v₁ + (361 * m + 1) := nm_le.2 fun i => by
      have := le_nm v₁ i
      have := hv i
      rw [Int.abs_eq_natAbs] at this
      omega
    have a2 : nm v ≤ R := by omega
    refine ⟨a2, ?_⟩
    have a3 : R + 1 - nm v₁ ≤ 2 * (R + 1 - nm v) := by omega
    have a4 : 0 < R + 1 - nm v₁ := by omega
    have a3' : ((R + 1 - nm v₁ : ℕ) : ℝ) ≤ 2 * ((R + 1 - nm v : ℕ) : ℝ) := by exact_mod_cast a3
    have a4' : (0 : ℝ) < ((R + 1 - nm v₁ : ℕ) : ℝ) := by exact_mod_cast a4
    have a5 := hmax v a2
    set D := ((R + 1 - nm v₁ : ℕ) : ℝ)
    set d := ((R + 1 - nm v : ℕ) : ℝ)
    have a6 : D ^ 3 * f v ^ 2 ≤ D ^ 3 * (8 * f v₁ ^ 2) := by
      calc D ^ 3 * f v ^ 2 ≤ (2 * d) ^ 3 * f v ^ 2 := by gcongr
        _ = 8 * (d ^ 3 * f v ^ 2) := by ring
        _ ≤ 8 * (D ^ 3 * f v₁ ^ 2) := by gcongr
        _ = _ := by ring
    have a7 : f v ^ 2 ≤ 8 * f v₁ ^ 2 := le_of_mul_le_mul_left a6 (by positivity)
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, sq_abs]
    nlinarith [sq_nonneg (f v₁)]
  have h1 : ∀ v : V, (∀ i, |v i - v₁ i| ≤ m) → ∀ ν, |f (v + e ν) - f v| ≤ 20 * (3 * |f v₁|) / ((360 * m : ℕ) : ℝ) + 4 * ((360 * m : ℕ) : ℝ) * g := by
    intro v hv ν
    have b1 : ∀ w : V, (∀ i, |w i - v i| ≤ ((360 * m : ℕ) : ℤ) + 1) → ∀ i, |w i - v₁ i| ≤ 361 * (m : ℤ) + 1 := by
      intro w hw i
      have := abs_le.1 (hw i)
      have := abs_le.1 (hv i)
      rw [abs_le]; push_cast at *; omega
    refine gradA hμ (by omega) ν f v (fun w hw => (h0 w (b1 w hw)).2) fun w hw => hg w fun i => ?_
    have := nm_le.1 (h0 w (b1 w hw)).1 i
    rw [Int.abs_eq_natAbs]; omega
  have h2 := path' (by positivity) h1 v hv
  refine h2.trans (le_of_eq ?_)
  push_cast
  field_simp
  ring

/-- **B. the value at the centre from the sum of the squares over the box.** -/
theorem supB {μ g : ℝ} (hμ : 0 ≤ μ) (hg0 : 0 ≤ g) (R : ℕ) (f : V → ℝ) (hg : ∀ v : V, (∀ i, |v i| ≤ (R : ℤ)) → |L μ f v| ≤ g) :
    ((R : ℝ) + 1) ^ 3 * f 0 ^ 2 ≤ 724 ^ 3 * 16 * (∑ v ∈ bx 0 R, f v ^ 2 + ((R : ℝ) + 1) ^ 3 * (4320 * ((R : ℝ) + 1) ^ 2 * g) ^ 2) := by
  have hbx : ∀ v, v ∈ bx 0 R ↔ nm v ≤ R := by
    intro v
    rw [mem_bx, nm_le]
    refine forall_congr' fun i => ?_
    rw [Pi.zero_apply, sub_zero, Int.abs_eq_natAbs]; omega
  have hz : nm 0 = 0 := by
    have : nm 0 ≤ 0 := nm_le.2 fun i => by simp
    omega
  obtain ⟨v₁, hv₁, hmax⟩ := (bx 0 R).exists_max_image (fun v => ((R + 1 - nm v : ℕ) : ℝ) ^ 3 * f v ^ 2) ⟨0, (hbx 0).2 (by omega)⟩
  have hv₁' := (hbx v₁).1 hv₁
  have hmax' : ∀ v, nm v ≤ R → ((R + 1 - nm v : ℕ) : ℝ) ^ 3 * f v ^ 2 ≤ ((R + 1 - nm v₁ : ℕ) : ℝ) ^ 3 * f v₁ ^ 2 := fun v hv => hmax v ((hbx v).2 hv)
  obtain ⟨m, hm⟩ : ∃ m, m = (R + 1 - nm v₁) / 724 := ⟨_, rfl⟩
  have hsum0 : 0 ≤ ∑ v ∈ bx 0 R, f v ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have key : (2 * (m : ℝ) + 1) ^ 3 * f v₁ ^ 2 ≤ 16 * (∑ v ∈ bx 0 R, f v ^ 2 + (2 * (m : ℝ) + 1) ^ 3 * (4320 * (m : ℝ) ^ 2 * g) ^ 2) := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · have := Finset.single_le_sum (f := fun v => f v ^ 2) (fun v _ => sq_nonneg _) hv₁
      rw [h0]; simp only [Nat.cast_zero]
      norm_num
      nlinarith
    · have hn := near hμ hg0 hg hv₁' hmax' (m := m) h0 (by omega)
      by_cases hc : |f v₁| / 4 ≤ 4320 * (m : ℝ) ^ 2 * g
      · have h1 : f v₁ ^ 2 ≤ 16 * (4320 * (m : ℝ) ^ 2 * g) ^ 2 := by
          have : |f v₁| ^ 2 ≤ (4 * (4320 * (m : ℝ) ^ 2 * g)) ^ 2 := by
            refine pow_le_pow_left₀ (abs_nonneg _) (by linarith) 2
          rw [sq_abs] at this
          linarith
        have h2 : (2 * (m : ℝ) + 1) ^ 3 * f v₁ ^ 2 ≤ (2 * (m : ℝ) + 1) ^ 3 * (16 * (4320 * (m : ℝ) ^ 2 * g) ^ 2) := by gcongr
        linarith
      · rw [not_le] at hc
        have hsub : bx v₁ m ⊆ bx 0 R := by
          intro v hv
          rw [hbx]
          rw [mem_bx] at hv
          refine nm_le.2 fun i => ?_
          have h5 := hv i
          have := le_nm v₁ i
          rw [Int.abs_eq_natAbs] at h5
          omega
        have h1 : ∀ v ∈ bx v₁ m, f v₁ ^ 2 / 16 ≤ f v ^ 2 := by
          intro v hv
          have a1 := hn v (mem_bx.1 hv)
          have a2 : |f v₁| - |f v| ≤ |f v - f v₁| := by rw [abs_sub_comm]; exact abs_sub_abs_le_abs_sub _ _
          have a3 : |f v₁| / 4 ≤ |f v| := by linarith
          have a4 := pow_le_pow_left₀ (by positivity) a3 2
          rw [div_pow, sq_abs, sq_abs] at a4
          linarith
        have h2 := (Finset.card_nsmul_le_sum _ _ _ h1).trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _)
        rw [card_bx, nsmul_eq_mul] at h2
        push_cast at h2
        have h3 : 0 ≤ (2 * (m : ℝ) + 1) ^ 3 * (4320 * (m : ℝ) ^ 2 * g) ^ 2 := by positivity
        linarith
  have h0 := hmax' 0 (by omega)
  rw [hz, Nat.sub_zero] at h0
  push_cast at h0
  refine h0.trans ?_
  have b1 : R + 1 - nm v₁ ≤ 724 * (2 * m + 1) := by omega
  have b1' : ((R + 1 - nm v₁ : ℕ) : ℝ) ≤ 724 * (2 * (m : ℝ) + 1) := by exact_mod_cast b1
  have b2 : 2 * m + 1 ≤ R + 1 := by omega
  have b2' : 2 * (m : ℝ) + 1 ≤ (R : ℝ) + 1 := by exact_mod_cast b2
  have b3 : (m : ℝ) ≤ (R : ℝ) + 1 := by exact_mod_cast (show m ≤ R + 1 by omega)
  calc ((R + 1 - nm v₁ : ℕ) : ℝ) ^ 3 * f v₁ ^ 2 ≤ (724 * (2 * (m : ℝ) + 1)) ^ 3 * f v₁ ^ 2 := by gcongr
    _ = 724 ^ 3 * ((2 * (m : ℝ) + 1) ^ 3 * f v₁ ^ 2) := by ring
    _ ≤ 724 ^ 3 * (16 * (∑ v ∈ bx 0 R, f v ^ 2 + (2 * (m : ℝ) + 1) ^ 3 * (4320 * (m : ℝ) ^ 2 * g) ^ 2)) := by gcongr
    _ ≤ 724 ^ 3 * (16 * (∑ v ∈ bx 0 R, f v ^ 2 + ((R : ℝ) + 1) ^ 3 * (4320 * ((R : ℝ) + 1) ^ 2 * g) ^ 2)) := by gcongr
    _ = _ := by ring

open NewLeanP5 (cd dT)
open Unc (l2q opS)

/-! ## the torus -/

section
variable {n : ℕ}

/-- the torus point `x + v`, `v` an integer vector. -/
def em (x : Si n) (v : V) : Si n := fun i => x i + (v i : ZMod n)

theorem em_zero (x : Si n) : em x 0 = x := by funext i; simp [em]
theorem em_add (x : Si n) (v : V) (ν : Fin 3) : em x (v + e ν) = em x v + ev n ν := by
  funext i
  have h := AvP.add_smul_ev (em x v) 1 ν i
  rw [one_smul] at h
  rw [h]
  simp only [em, Pi.add_apply, e_apply]
  split_ifs <;> simp [add_assoc]
theorem em_sub (x : Si n) (v : V) (ν : Fin 3) : em x (v - e ν) = em x v - ev n ν := by
  rw [eq_sub_iff_add_eq, ← em_add, sub_add_cancel]
theorem em_e (x : Si n) (ν : Fin 3) : em x (e ν) = x + ev n ν := by
  have := em_add x 0 ν
  rwa [zero_add, em_zero] at this

theorem dT_em [NeZero n] (x : Si n) (v : V) {r : ℕ} (h : ∀ i, |v i| ≤ (r : ℤ)) : dT (em x v) x ≤ r := by
  refine Finset.sup_le fun i _ => (MiP.cd_cast (v i) ?_).trans ?_
  · simp [em]
  · have := h i; rw [Int.abs_eq_natAbs] at this; omega

/-- the box of side `2 R + 1 ≤ n` goes injectively into the torus. -/
theorem em_inj (x : Si n) {R : ℕ} (hR : 2 * R + 1 ≤ n) : Set.InjOn (em x) (bx 0 R : Set V) := by
  intro v hv w hw h
  have hv' := mem_bx.1 (Finset.mem_coe.1 hv)
  have hw' := mem_bx.1 (Finset.mem_coe.1 hw)
  funext i
  have h1 : (v i : ZMod n) = (w i : ZMod n) := by
    have := congrFun h i
    simpa [em] using this
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h1
  have a1 := hv' i
  have a2 := hw' i
  rw [Pi.zero_apply, sub_zero, abs_le] at a1 a2
  have : w i - v i = 0 := Int.eq_zero_of_abs_lt_dvd h1 (by rw [abs_lt]; omega)
  omega

/-- the block site moves by at most `m` when the site moves by at most `5 m`. -/
theorem dT_bl_up [NeZero n] (x x' : Si (5 * n)) (m : ℕ) (h : dT x x' ≤ 5 * m) : dT (bl x) (bl x') ≤ m := by
  refine Finset.sup_le fun i _ => ?_
  obtain ⟨k, hk, ek⟩ := MiP.cd_ex (x i) (x' i)
  have h1 := (MiP.cd_le x x' i).trans h
  have ho := (off x i).isLt
  have ho' := (off x' i).isLt
  have hx : ∀ z : Si (5 * n), z i = ((5 * (bl z i).val + (off z i : ℕ) : ℕ) : ZMod (5 * n)) := fun z => by
    conv_lhs => rw [← AvP.pt_bl_off z]
    rfl
  have h2 : ((k - (5 * ((bl x i).val : ℤ) + (off x i : ℤ)) + (5 * ((bl x' i).val : ℤ) + (off x' i : ℤ)) : ℤ) : ZMod (5 * n)) = 0 := by
    have e1 := hx x
    have e2 := hx x'
    push_cast at e1 e2 ⊢
    rw [hk, ← e1, ← e2]; ring
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h2
  obtain ⟨t, ht⟩ := h2
  push_cast at ht
  refine (MiP.cd_cast (((bl x i).val : ℤ) - ((bl x' i).val : ℤ) + n * t) ?_).trans ?_
  · push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_self]; ring
  · have h3 : k = 5 * (((bl x i).val : ℤ) - ((bl x' i).val : ℤ) + n * t) + (off x i : ℤ) - (off x' i : ℤ) := by linarith
    generalize ((bl x i).val : ℤ) - ((bl x' i).val : ℤ) + n * t = w at h3 ⊢
    omega

end

variable {M N : ℕ} [NeZero M]

theorem dT_prj_up {i : ℕ} (hi : i ≤ N) (x x' : Si (side M N)) (m : ℕ) (h : dT x x' ≤ 5 ^ (N - i) * m) : dT (prj N i x) (prj N i x') ≤ m := by
  induction hk : N - i generalizing i m with
  | zero =>
    have : i = N := by omega
    subst this
    rw [MiP.prj_self, MiP.prj_self]; simpa using h
  | succ k ih =>
    have hiN : i < N := by omega
    rw [hk] at h
    have h1 := ih (i := i + 1) (by omega) (5 * m) (by
      have : N - (i + 1) = k := by omega
      rw [this]; refine h.trans (le_of_eq (by ring))) (by omega)
    rw [MiP.prj_lt hiN, MiP.prj_lt hiN]
    exact dT_bl_up (n := side M i) _ _ m h1

theorem side_ge {h : ℕ} (hh : h ≤ N) : 5 ^ (N - h) ≤ side M N := by
  have h1 : ∀ k, 5 ^ k ≤ side M (h + k) := by
    intro k
    induction k with
    | zero => exact Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
    | succ k ih =>
      rw [pow_succ, mul_comm]
      exact Nat.mul_le_mul_left 5 ih
  have := h1 (N - h)
  rwa [Nat.add_sub_cancel' hh] at this

omit [NeZero M] in
/-- the operator in integer coordinates. -/
theorem opS_em (h : ℕ) (μ : ℝ) (φ : Si (side M N) → ℝ) (x : Si (side M N)) (v : V) :
    opS N h μ φ (em x v) = 25 ^ (N - h) * L (μ / 25 ^ (N - h)) (fun v => φ (em x v)) v := by
  unfold opS L
  simp only [em_add, em_sub]
  rw [mul_add]; congr 1; field_simp

/-- the sum of the squares over a box of one unit cube side. -/
theorem sum_box {h : ℕ} (hh : h ≤ N) (φ : Si (side M N) → ℝ) (x : Si (side M N)) {K : ℝ} {R : ℕ} (hR : 2 * R + 1 ≤ 5 ^ (N - h))
    (hK : ∀ q : Si (side M h), dT q (prj N h x) ≤ 1 → l2q h φ q ≤ K) : ∑ v ∈ bx 0 R, φ (em x v) ^ 2 ≤ 27 * (125 ^ (N - h) * K ^ 2) := by
  have hK0 : 0 ≤ K := (Real.sqrt_nonneg _).trans (hK (prj N h x) (by rw [MiP.dT_self]; omega))
  have h1 : ∀ q : Si (side M h), dT q (prj N h x) ≤ 1 → ∑ y ∈ MiP.fib N h q, φ y ^ 2 ≤ 125 ^ (N - h) * K ^ 2 := by
    intro q hq
    have a1 := (Real.sqrt_le_iff.1 (hK q hq)).2
    have a2 : (0 : ℝ) < 125 ^ (N - h) := by positivity
    have a3 : (1 / 125 : ℝ) ^ (N - h) = (125 ^ (N - h))⁻¹ := by rw [one_div, inv_pow]
    rw [a3, inv_mul_le_iff₀ a2] at a1
    exact a1
  set Q := univ.filter fun q : Si (side M h) => dT (prj N h x) q ≤ 1 with hQ
  have h2 : ∑ v ∈ bx 0 R, φ (em x v) ^ 2 = ∑ y ∈ (bx 0 R).image (em x), φ y ^ 2 := by
    rw [Finset.sum_image]
    exact em_inj x (hR.trans (side_ge hh))
  have h3 : (bx 0 R).image (em x) ⊆ Q.biUnion fun q => MiP.fib N h q := by
    intro y hy
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hy
    refine Finset.mem_biUnion.2 ⟨prj N h (em x v), ?_, MiP.mem_fib.2 rfl⟩
    rw [hQ, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [MiP.dT_comm]
    refine dT_prj_up hh _ _ 1 ((dT_em x v (r := R) fun i => ?_).trans (by omega))
    have := mem_bx.1 hv i
    rwa [Pi.zero_apply, sub_zero] at this
  have hc : (Q.card : ℝ) ≤ 27 := by
    have := MiP.cubesT.ball (prj N h x) 1
    exact_mod_cast this
  calc ∑ v ∈ bx 0 R, φ (em x v) ^ 2 = _ := h2
    _ ≤ ∑ y ∈ Q.biUnion fun q => MiP.fib N h q, φ y ^ 2 := Finset.sum_le_sum_of_subset_of_nonneg h3 fun _ _ _ => sq_nonneg _
    _ ≤ ∑ q ∈ Q, ∑ y ∈ MiP.fib N h q, φ y ^ 2 := by
      rw [Finset.sum_biUnion]
      intro a _ b _ hab
      refine Finset.disjoint_left.2 fun y hy hy' => hab ?_
      rw [← MiP.mem_fib.1 hy, ← MiP.mem_fib.1 hy']
    _ ≤ ∑ q ∈ Q, 125 ^ (N - h) * K ^ 2 := by
      refine Finset.sum_le_sum fun q hq => h1 q ?_
      rw [MiP.dT_comm]; exact (Finset.mem_filter.1 hq).2
    _ = Q.card * (125 ^ (N - h) * K ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by gcongr

/-- the right side in integer coordinates. -/
theorem L_em {h : ℕ} (hh : h ≤ N) {μ : ℝ} (φ : Si (side M N) → ℝ) (x : Si (side M N)) {G : ℝ}
    (hG : ∀ y, dT (prj N h y) (prj N h x) ≤ 1 → |opS N h μ φ y| ≤ G) (v : V) (hv : ∀ i, |v i| ≤ ((5 ^ (N - h) : ℕ) : ℤ)) :
    |L (μ / 25 ^ (N - h)) (fun v => φ (em x v)) v| ≤ G / 25 ^ (N - h) := by
  have a1 := hG (em x v) (dT_prj_up hh _ _ 1 ((dT_em x v hv).trans (by omega)))
  have a2 : (0 : ℝ) < 25 ^ (N - h) := by positivity
  rw [opS_em, abs_mul, abs_of_pos a2] at a1
  rwa [le_div_iff₀ a2, mul_comm]

/-- **the value at a point** from the L² means and the operator on the unit cubes within 1. -/
theorem supC {h : ℕ} (hh : h ≤ N) {μ : ℝ} (hμ : 0 ≤ μ) (φ : Si (side M N) → ℝ) (x : Si (side M N)) {K G : ℝ}
    (hK : ∀ q : Si (side M h), dT q (prj N h x) ≤ 1 → l2q h φ q ≤ K) (hG : ∀ y, dT (prj N h y) (prj N h x) ≤ 1 → |opS N h μ φ y| ≤ G) :
    |φ x| ≤ 4 * 10 ^ 8 * (K + G) := by
  have hK0 : 0 ≤ K := (Real.sqrt_nonneg _).trans (hK (prj N h x) (by rw [MiP.dT_self]; omega))
  have hG0 : 0 ≤ G := (abs_nonneg _).trans (hG x (by rw [MiP.dT_self]; omega))
  obtain ⟨R, hR⟩ : ∃ R, 5 ^ (N - h) = 2 * R + 1 := (Odd.pow (by decide) : Odd (5 ^ (N - h)))
  have h1 := supB (μ := μ / 25 ^ (N - h)) (g := G / 25 ^ (N - h)) (by positivity) (by positivity) R (fun v => φ (em x v))
    fun v hv => L_em hh φ x hG v fun i => (hv i).trans (by exact_mod_cast (show R ≤ 5 ^ (N - h) by omega))
  have h2 := sum_box hh φ x hR.ge hK
  simp only [em_zero] at h1
  have e25 : (25 : ℝ) ^ (N - h) = (2 * R + 1) ^ 2 := by
    have : ((5 ^ (N - h) : ℕ) : ℝ) = ((2 * R + 1 : ℕ) : ℝ) := by rw [hR]
    push_cast at this
    rw [← this, ← pow_mul, mul_comm, pow_mul]; norm_num
  have e125 : (125 : ℝ) ^ (N - h) = (2 * R + 1) ^ 3 := by
    have : ((5 ^ (N - h) : ℕ) : ℝ) = ((2 * R + 1 : ℕ) : ℝ) := by rw [hR]
    push_cast at this
    rw [← this, ← pow_mul, mul_comm, pow_mul]; norm_num
  rw [e25] at h1
  rw [e125] at h2
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have h3 : ((R : ℝ) + 1) ^ 2 * (G / (2 * R + 1) ^ 2) ≤ G := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity), mul_comm]
    gcongr; linarith
  have h4 : (4320 * ((R : ℝ) + 1) ^ 2 * (G / (2 * R + 1) ^ 2)) ^ 2 ≤ (4320 * G) ^ 2 := by
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    rw [mul_assoc]; linarith
  have h5 : (2 * (R : ℝ) + 1) ^ 3 ≤ 8 * ((R : ℝ) + 1) ^ 3 := by
    calc (2 * (R : ℝ) + 1) ^ 3 ≤ (2 * ((R : ℝ) + 1)) ^ 3 := by gcongr; linarith
      _ = _ := by ring
  have h6 : ((R : ℝ) + 1) ^ 3 * φ x ^ 2 ≤ ((R : ℝ) + 1) ^ 3 * (724 ^ 3 * 16 * (216 * K ^ 2 + (4320 * G) ^ 2)) := by
    refine h1.trans ?_
    calc _ ≤ 724 ^ 3 * 16 * (27 * ((8 * ((R : ℝ) + 1) ^ 3) * K ^ 2) + ((R : ℝ) + 1) ^ 3 * (4320 * G) ^ 2) := by
          refine mul_le_mul_of_nonneg_left (add_le_add (h2.trans ?_) ?_) (by positivity)
          · gcongr
          · exact mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = _ := by ring
  have h7 : φ x ^ 2 ≤ 724 ^ 3 * 16 * (216 * K ^ 2 + (4320 * G) ^ 2) := le_of_mul_le_mul_left h6 (by positivity)
  refine abs_le_of_sq_le_sq (h7.trans ?_) (by positivity)
  have h8 : 0 ≤ K * G := mul_nonneg hK0 hG0
  nlinarith [sq_nonneg K, sq_nonneg G]

/-- **C. the value and the difference quotients at a point.** -/
theorem allC {h : ℕ} (hh : h ≤ N) {μ : ℝ} (hμ : 0 ≤ μ) (φ : Si (side M N) → ℝ) (x : Si (side M N)) {K G : ℝ}
    (hK : ∀ q : Si (side M h), dT q (prj N h x) ≤ 2 → l2q h φ q ≤ K) (hG : ∀ y, dT (prj N h y) (prj N h x) ≤ 2 → |opS N h μ φ y| ≤ G) :
    |φ x| ≤ 2 * 10 ^ 10 * (K + G) ∧ ∀ ν, (5 : ℝ) ^ (N - h) * |φ (x + ev _ ν) - φ x| ≤ 2 * 10 ^ 10 * (K + G) := by
  have hK0 : 0 ≤ K := (Real.sqrt_nonneg _).trans (hK (prj N h x) (by rw [MiP.dT_self]; omega))
  have hG0 : 0 ≤ G := (abs_nonneg _).trans (hG x (by rw [MiP.dT_self]; omega))
  -- the values within one unit
  have h1 : ∀ v : V, (∀ i, |v i| ≤ ((5 ^ (N - h) : ℕ) : ℤ)) → |φ (em x v)| ≤ 4 * 10 ^ 8 * (K + G) := by
    intro v hv
    have a1 : dT (prj N h (em x v)) (prj N h x) ≤ 1 := dT_prj_up hh _ _ 1 ((dT_em x v hv).trans (by omega))
    refine supC hh hμ φ (em x v) (fun q hq => hK q ((MiP.dT_tri _ (prj N h (em x v)) _).trans (by omega))) fun y hy => hG y ((MiP.dT_tri _ (prj N h (em x v)) _).trans (by omega))
  have hs1 : 1 ≤ 5 ^ (N - h) := Nat.one_le_pow _ _ (by norm_num)
  have h0 := h1 0 fun i => by simp
  rw [em_zero] at h0
  refine ⟨h0.trans (by nlinarith), fun ν => ?_⟩
  rcases Nat.eq_zero_or_pos (N - h) with hk | hk
  · have h2 := h1 (e ν) fun i => by
      rw [e_apply, hk]; split_ifs <;> simp
    rw [em_e] at h2
    rw [hk, pow_zero, one_mul]
    refine (abs_sub _ _).trans ?_
    nlinarith
  · have hs5 : 5 ≤ 5 ^ (N - h) := by
      calc 5 = 5 ^ 1 := by norm_num
        _ ≤ _ := Nat.pow_le_pow_right (by norm_num) hk
    obtain ⟨ρ, hρ⟩ : ∃ ρ, 5 ^ (N - h) = ρ + 1 := ⟨5 ^ (N - h) - 1, by omega⟩
    have h2 := gradA (μ := μ / 25 ^ (N - h)) (S := 4 * 10 ^ 8 * (K + G)) (g := G / 25 ^ (N - h)) (by positivity) (ρ := ρ) (by omega) ν (fun v => φ (em x v)) 0
      (fun v hv => h1 v fun i => by
        have := hv i
        rw [Pi.zero_apply, sub_zero] at this
        rw [hρ]; exact_mod_cast this)
      (fun v hv => L_em hh φ x (fun y hy => hG y (hy.trans (by omega))) v fun i => by
        have := hv i
        rw [Pi.zero_apply, sub_zero] at this
        rw [hρ]; exact_mod_cast this)
    simp only [zero_add, em_e, em_zero] at h2
    have e5 : (5 : ℝ) ^ (N - h) = ρ + 1 := by
      have : ((5 ^ (N - h) : ℕ) : ℝ) = ((ρ + 1 : ℕ) : ℝ) := by rw [hρ]
      push_cast at this; exact this
    have e25 : (25 : ℝ) ^ (N - h) = (ρ + 1) ^ 2 := by
      rw [← e5, ← pow_mul, mul_comm, pow_mul]; norm_num
    have hρ1 : (1 : ℝ) ≤ ρ := by exact_mod_cast (show 1 ≤ ρ by omega)
    rw [e25] at h2
    rw [e5]
    set S := 4 * 10 ^ 8 * (K + G) with hS
    have hS0 : 0 ≤ S := by positivity
    have b1 : ((ρ : ℝ) + 1) * (20 * S / ρ) ≤ 40 * S := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
    have b2 : ((ρ : ℝ) + 1) * (4 * ρ * (G / (ρ + 1) ^ 2)) ≤ 4 * G := by
      have : ((ρ : ℝ) + 1) * (4 * ρ * (G / (ρ + 1) ^ 2)) = 4 * G * (ρ / (ρ + 1)) := by field_simp
      rw [this]
      have : (ρ : ℝ) / (ρ + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      nlinarith
    calc ((ρ : ℝ) + 1) * |φ (x + ev _ ν) - φ x| ≤ (ρ + 1) * (20 * S / ρ + 4 * ρ * (G / (ρ + 1) ^ 2)) := by gcongr
      _ = (ρ + 1) * (20 * S / ρ) + (ρ + 1) * (4 * ρ * (G / (ρ + 1) ^ 2)) := by ring
      _ ≤ 40 * S + 4 * G := add_le_add b1 b2
      _ ≤ _ := by rw [hS]; nlinarith

end

end ScT

namespace Unc

/-- **the scalar tool holds** (`M₁ = 1`). -/
theorem scTool : ScTool :=
  ⟨1, 2 * 10 ^ 10, one_pos, by norm_num, fun _ _ _ _ _ hh _ hμ φ x₀ _ _ hK hG => ScT.allC hh hμ φ x₀ hK hG⟩

end Unc

end PaperLean

#print axioms PaperLean.Unc.scTool
