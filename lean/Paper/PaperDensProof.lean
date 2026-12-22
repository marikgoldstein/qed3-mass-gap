import PaperVertProof
import PaperSwiProof
import PaperLawProof

/-!
# The densities of a step with removed regions (L8)

- `densReg1 (hFo : FormFl) (hSh : ShiftBd) (hGr : GradBd) : DensReg1` : the first part (proved).
- `densFold : DensFold` : the hole-free densities at a reference and at the critical configuration of the folded data (proved, no hypothesis).
- `densReg_two (hFo : FormFl) (hSh : ShiftBd) (hGr : GradBd) (hHo : HolSide) (hNe : NearCmp) : DensReg` : the whole statement from TWO open statements: `HolSide` (the hole-free integrand around a family of references, in the labels of the step, has data of the class; no regions) and `NearCmp` (near `x₁` the form and the rest of the step with regions agree with those of the hole-free side).
- `DeP.part_two` : two integrands whose data agree near a cube have nearly the same density there (one comparison switch); `DeP.step_fun` : the step integral for functions.
-/

set_option autoImplicit false
set_option linter.all false

open Finset MeasureTheory Matrix
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

namespace DeP

open NewLeanP5 (cd dT)

attribute [local implicit_reducible] side

variable {M κ : ℕ} [NeZero M] {g : Geom M κ}

/-- the network of the regions, read on the lattice of height `i`. -/
theorem net_low {J : Fam g} {i : ℕ} (hi : i ≤ g.N) (hne : ∀ c : ↥J, (ovW i c.1).Nonempty) (x : Si (side M g.N)) (S : Finset ↥J) :
    5 ^ (g.N - i) * netp dT (fun c : ↥J => ovW i c.1) (prj g.N i x) S ≤ netp dT (fun c : ↥J => plW c.1) x S + 5 ^ (g.N - i) * (2 * S.card + 1) := by
  obtain ⟨G, h1, h2⟩ := netp_spec (d := dT) (pl := fun c : ↥J => plW c.1) (fun c => plW_ne c.1) x S
  choose! z hz1 hz2 using h2
  have hz3 : ∀ c ∈ S, prj g.N i (z c) ∈ ovW i c.1 := fun c hc => by
    have h3 := hz1 c hc
    unfold plW at h3
    split_ifs at h3 with h4
    · rw [VeP.mem_ovW] at h3 ⊢
      rw [← VeP.up_prj g.N i hi]; exact h3
    · exfalso
      obtain ⟨y, hy⟩ := hne c
      obtain ⟨x', hx'⟩ := MiP.fib_ne (M := M) hi y
      exact h4 ⟨x', by rw [VeP.mem_ovW, VeP.up_prj g.N i hi, hx']; exact VeP.mem_ovW.1 hy⟩
  let cb : ↥J → Si (side M i) := fun c => prj g.N i (z c)
  have h3 := TaP.net_prj hi cb x S
  have h4 : netp dT (fun c => MiP.fib g.N i (cb c)) x S ≤ netp dT (fun c : ↥J => plW c.1) x S := by
    rw [← h1]
    exact Nat.sInf_le ⟨G, rfl, fun c hc => ⟨z c, MiP.mem_fib.2 rfl, hz2 c hc⟩⟩
  have h5 : netp dT (fun c : ↥J => ovW i c.1) (prj g.N i x) S ≤ netp dT (fun c => {cb c}) (prj g.N i x) S := by
    obtain ⟨G', k1, k2⟩ := netp_spec (d := dT) (pl := fun c => ({cb c} : Finset (Si (side M i)))) (fun c => ⟨_, Finset.mem_singleton_self _⟩) (prj g.N i x) S
    rw [← k1]
    refine Nat.sInf_le ⟨G', rfl, fun c hc => ?_⟩
    obtain ⟨y, hy, k3⟩ := k2 c hc
    rw [Finset.mem_singleton.1 hy] at k3
    exact ⟨cb c, hz3 c hc, k3⟩
  exact (Nat.mul_le_mul_left _ h5).trans (h3.trans (Nat.add_le_add_right h4 _))

/-- the regions of a family are not empty and far from each other at every height. -/
theorem ovW_ne {σ : Fam g} (hF : IsFam g σ) {i : ℕ} {c : Str g.p} (hc : c ∈ σ) : (ovW i c).Nonempty := by
  obtain ⟨z, hz⟩ := (hF.1 c hc).2.1
  obtain ⟨x, hx⟩ := MiP.fib_ne (M := M) (Nat.zero_le i) (show Si (side M 0) from z)
  refine ⟨x, VeP.mem_ovW.2 ?_⟩
  rw [VeP.up_prj i 0 (Nat.zero_le i), hx]
  exact hz

theorem ovW_far {σ : Fam g} (hF : IsFam g σ) {i : ℕ} {c c' : Str g.p} (hc : c ∈ σ) (hc' : c' ∈ σ) (hne : c ≠ c') {x x' : Si (side M i)} (hx : x ∈ ovW i c) (hx' : x' ∈ ovW i c') : 5 ^ i * g.r + 1 ≤ dT x x' := by
  have h1 : g.r < dT (up M i x) (up M i x') := hF.2 c hc c' hc' hne _ (VeP.mem_ovW.1 hx) _ (VeP.mem_ovW.1 hx')
  have h2 := GeP.dT_unit i x x'
  have h3 : 5 ^ i * (g.r + 1) ≤ 5 ^ i * dT (up M i x) (up M i x') := Nat.mul_le_mul_left _ h1
  rw [mul_add, mul_one] at h3
  omega

/-- **the sum over the sets of regions.** -/
theorem ratio_ex {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1) (b : ℝ) (hb : 1 ≤ b) : ∃ (C : ℝ) (r₀ : ℕ), 1 ≤ C ∧ ∀ (M κ : ℕ) [NeZero M] (g : Geom M κ) (J : Fam g) (h : ℕ), h < g.N → IsFam g J → r₀ ≤ g.r →
    ∀ (hr : 0 ≤ γ / 20) (hr' : 0 ≤ γ / 80) (x : Si (side M g.N)), ∑ S : Finset ↥J, b ^ S.card * (regW h J (γ / 20) hr).wt x S / (regW (h + 1) J (γ / 80) hr').wt x S ≤ C := by
  obtain ⟨Kn, hKn, hNet⟩ := netSum (γ / 400) (by positivity)
  set b' : ℝ := b * 2 with hb'
  obtain ⟨r₀, hr₀⟩ : ∃ r₀ : ℕ, b' * (1 : ℕ) * Kn * Real.exp (-(γ / 400 / 4) * (r₀ : ℝ)) ≤ 1 / 2 := by
    have h1 : 0 < b' * (1 : ℕ) * Kn := by rw [hb']; push_cast; positivity
    obtain ⟨n, hn⟩ := exists_nat_ge (Real.log (2 * (b' * (1 : ℕ) * Kn)) / (γ / 400 / 4))
    refine ⟨n, ?_⟩
    rw [div_le_iff₀ (by positivity)] at hn
    have h2 : Real.exp (-(γ / 400 / 4) * (n : ℝ)) ≤ (2 * (b' * (1 : ℕ) * Kn))⁻¹ := by
      rw [← Real.exp_log (show 0 < 2 * (b' * (1 : ℕ) * Kn) by positivity), ← Real.exp_neg]
      exact Real.exp_le_exp.2 (by linarith)
    calc _ ≤ b' * (1 : ℕ) * Kn * (2 * (b' * (1 : ℕ) * Kn))⁻¹ := mul_le_mul_of_nonneg_left h2 h1.le
      _ = 1 / 2 := by rw [mul_inv, mul_comm (2 : ℝ)⁻¹, ← mul_assoc, mul_inv_cancel₀ h1.ne']; norm_num
  refine ⟨2 + 2 * (2 * (b' * (1 : ℕ) * Kn)), r₀, by have : 0 ≤ b' * (1 : ℕ) * Kn := by rw [hb']; push_cast; positivity
                                                    linarith, ?_⟩
  intro M κ _ g J h hh hF hr hrp hrp' x
  have hne : ∀ c : ↥J, (ovW (h + 1) c.1).Nonempty := fun c => ovW_ne hF c.2
  have hdis : ∀ c c' : ↥J, c ≠ c' → ∀ z ∈ ovW (h + 1) c.1, ∀ y ∈ ovW (h + 1) c'.1, r₀ ≤ dT z y := fun c c' hcc z hz y hy => by
    have h1 := ovW_far hF c.2 c'.2 (fun e => hcc (Subtype.ext e)) hz hy
    have h2 : 1 * g.r ≤ 5 ^ (h + 1) * g.r := Nat.mul_le_mul_right _ (Nat.one_le_pow _ _ (by norm_num))
    omega
  have hone : ∀ q : Si (side M (h + 1)), (univ.filter fun c : ↥J => q ∈ ovW (h + 1) c.1).card ≤ 1 := fun q => by
    refine Finset.card_le_one.2 fun c hc c' hc' => ?_
    by_contra hcc
    have h1 := ovW_far hF c.2 c'.2 (fun e => hcc (Subtype.ext e)) (Finset.mem_filter.1 hc).2 (Finset.mem_filter.1 hc').2
    rw [MiP.dT_self] at h1
    omega
  have hN : ∑ S ∈ (univ : Finset (Finset ↥J)).filter (fun S => S.Nonempty), b' ^ S.card * Real.exp (-(γ / 400) * (netp dT (fun c : ↥J => ovW (h + 1) c.1) (prj g.N (h + 1) x) S : ℝ)) ≤ 2 * (b' * (1 : ℕ) * Kn) := by
    have h0 := (hNet (Q := Si (side M (h + 1))) (I := ↥J) dT (fun c : ↥J => ovW (h + 1) c.1) 1 r₀ b' MiP.cubesT hne (fun q => (le_of_eq (by congr!)).trans (hone q)) hdis (by positivity) hr₀).1 (prj g.N (h + 1) x)
    convert h0
  have h5 : (0 : ℝ) < (1 / 5 : ℝ) ^ (g.N - (h + 1)) := by positivity
  have hterm : ∀ S : Finset ↥J, b ^ S.card * (regW h J (γ / 20) hrp).wt x S / (regW (h + 1) J (γ / 80) hrp').wt x S ≤ 2 * (b' ^ S.card * Real.exp (-(γ / 400) * (netp dT (fun c : ↥J => ovW (h + 1) c.1) (prj g.N (h + 1) x) S : ℝ))) := fun S => by
    have e1 : (regW h J (γ / 20) hrp).wt x S = Real.exp (γ / 20 * (1 / 5 : ℝ) ^ (g.N - h) * (netp dT (fun c : ↥J => plW c.1) x S : ℝ)) := by
      show (∏ _c ∈ S, (1 : ℝ)) * _ = _
      rw [Finset.prod_const_one, one_mul]
    have e2 : (regW (h + 1) J (γ / 80) hrp').wt x S = Real.exp (γ / 80 * (1 / 5 : ℝ) ^ (g.N - (h + 1)) * (netp dT (fun c : ↥J => plW c.1) x S : ℝ)) := by
      show (∏ _c ∈ S, (1 : ℝ)) * _ = _
      rw [Finset.prod_const_one, one_mul]
    have e3 : (1 / 5 : ℝ) ^ (g.N - h) = 1 / 5 * (1 / 5 : ℝ) ^ (g.N - (h + 1)) := by rw [← pow_succ']; congr 1; omega
    have h6 : (5 : ℝ) ^ (g.N - (h + 1)) * (netp dT (fun c : ↥J => ovW (h + 1) c.1) (prj g.N (h + 1) x) S : ℝ) ≤ (netp dT (fun c : ↥J => plW c.1) x S : ℝ) + 5 ^ (g.N - (h + 1)) * (2 * S.card + 1) := by
      exact_mod_cast net_low (J := J) hh hne x S
    have h7 : (netp dT (fun c : ↥J => ovW (h + 1) c.1) (prj g.N (h + 1) x) S : ℝ) ≤ (1 / 5 : ℝ) ^ (g.N - (h + 1)) * (netp dT (fun c : ↥J => plW c.1) x S : ℝ) + (2 * S.card + 1) := by
      have h8 := mul_le_mul_of_nonneg_left h6 h5.le
      have h9 : (1 / 5 : ℝ) ^ (g.N - (h + 1)) * 5 ^ (g.N - (h + 1)) = 1 := TaP.pow_cancel _
      calc _ = (1 / 5 : ℝ) ^ (g.N - (h + 1)) * 5 ^ (g.N - (h + 1)) * (netp dT (fun c : ↥J => ovW (h + 1) c.1) (prj g.N (h + 1) x) S : ℝ) := by rw [h9, one_mul]
        _ = (1 / 5 : ℝ) ^ (g.N - (h + 1)) * (5 ^ (g.N - (h + 1)) * (netp dT (fun c : ↥J => ovW (h + 1) c.1) (prj g.N (h + 1) x) S : ℝ)) := by ring
        _ ≤ _ := h8
        _ = _ := by rw [mul_add, ← mul_assoc _ ((5 : ℝ) ^ (g.N - (h + 1))), h9, one_mul]
    rw [e1, e2, mul_div_assoc, ← Real.exp_sub, e3]
    set n₁ : ℝ := (netp dT (fun c : ↥J => plW c.1) x S : ℝ)
    set n₂ : ℝ := (netp dT (fun c : ↥J => ovW (h + 1) c.1) (prj g.N (h + 1) x) S : ℝ)
    set f : ℝ := (1 / 5 : ℝ) ^ (g.N - (h + 1))
    have h10 : γ / 20 * (1 / 5 * f) * n₁ - γ / 80 * f * n₁ ≤ -(γ / 400) * n₂ + (γ / 400 * 2) * S.card + γ / 400 := by nlinarith
    have hl2 : (1 / 2 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
    have h11 : Real.exp (γ / 400 * 2 * S.card) ≤ 2 ^ S.card := by
      rw [← Real.exp_log (show (0 : ℝ) < 2 ^ S.card by positivity), Real.log_pow]
      refine Real.exp_le_exp.2 ?_
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    have h12 : Real.exp (γ / 400) ≤ 2 := by
      rw [← Real.exp_log (show (0 : ℝ) < 2 by norm_num)]
      exact Real.exp_le_exp.2 (by linarith)
    calc _ ≤ b ^ S.card * (Real.exp (-(γ / 400) * n₂) * (2 ^ S.card * 2)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine (Real.exp_le_exp.2 h10).trans ?_
          rw [Real.exp_add, Real.exp_add, mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul h11 h12 (Real.exp_pos _).le (by positivity)) (Real.exp_pos _).le
      _ = _ := by rw [hb', mul_pow]; ring
  refine (Finset.sum_le_sum fun S _ => hterm S).trans ?_
  rw [← Finset.mul_sum]
  have h13 : ∑ S : Finset ↥J, b' ^ S.card * Real.exp (-(γ / 400) * (netp dT (fun c : ↥J => ovW (h + 1) c.1) (prj g.N (h + 1) x) S : ℝ)) =
      1 + ∑ S ∈ (univ : Finset (Finset ↥J)).filter (fun S => S.Nonempty), b' ^ S.card * Real.exp (-(γ / 400) * (netp dT (fun c : ↥J => ovW (h + 1) c.1) (prj g.N (h + 1) x) S : ℝ)) := by
    rw [← Finset.sum_filter_add_sum_filter_not univ (fun S : Finset ↥J => S.Nonempty), add_comm]
    congr 1
    have : (univ : Finset (Finset ↥J)).filter (fun S => ¬S.Nonempty) = {∅} := by ext S; simp [Finset.not_nonempty_iff_eq_empty]
    rw [this, Finset.sum_singleton, netp_empty]; simp
  rw [h13]
  linarith

/-! ## the step integral for functions -/

section
variable {Q L Jt : Type} [Fintype Q] [Fintype L] [Fintype Jt]

/-- the conclusion of `StepSwitchV` for given constants. -/
def StpC (cH CH ν₀ γ κ₁ ε₀ Pm C₀ : ℝ) (n₀ n : ℕ) : Prop :=
    ∀ (Q L : Type) [Fintype Q] [Fintype L] (d : Q → Q → ℕ) (cb : L → Q), Cubes Q d → (∀ q, (univ.filter fun u => cb u = q).card ≤ n₀ ∧ ∃ u, cb u = q) →
      ∀ (s : Sys Q) (J : Type) [Fintype J] (w w' w₂ : Wts Q J) (C' : ℝ), (s.prod w.swi).Lip d 1 γ → 1 ≤ C' → (∀ q, ∑ S : Finset J, (2 * (n : ℝ)) ^ S.card * w'.wt q S / w.wt q S ≤ C') →
        ∀ (D : SDatKV s w L) (P₀ P ε : ℝ), Pm ≤ P₀ → P₀ ≤ P → 0 ≤ ε → ε ≤ ε₀ → D.OK w₂ d cb cH CH ν₀ γ κ₁ P₀ P ε →
          (∀ t : ℝ, 0 ≤ t → ∀ ω, Integrable (fun y : L → ℝ => D.wgt y ω * Complex.exp (-(t / 2 * ∑ u, y u ^ 2 : ℝ))) ∧ ∫ y : L → ℝ, D.wgt y ω * Complex.exp (-(t / 2 * ∑ u, y u ^ 2 : ℝ)) ≠ 0) ∧
          (∀ ω, ∫ y : L → ℝ, D.wgt y ω = (((2 * Real.pi) ^ ((Fintype.card L : ℝ) / 2) : ℝ) : ℂ) * Complex.exp (-∑ q, densF cb (fun y => D.wgt y ω) q)) ∧
          ∀ q, (s.prod w'.swi).NB q (fun ω => densF cb (fun y => D.wgt y (pairO (fstO ω) (sndO ω))) q) (C₀ * C')

/-- the parts of a function that reads the parameters in `T₀` only. -/
def prt {I : Type} (T₀ : Finset I) (f f₀ : ℂ) (T : Finset I) : ℂ := if T = ∅ then f₀ else if T = T₀ then f - f₀ else 0

/-- **the step integral for functions**: windows that read few parameters, a perturbation of the form with small norms, vertices. -/
theorem step_fun {cH CH ν₀ γ κ₁ ε₀ Pm C₀ : ℝ} {n₀ n : ℕ} (hcH : cH ≤ 1) (hCH : 1 ≤ CH) (HS : StpC cH CH ν₀ γ κ₁ ε₀ Pm C₀ n₀ n) {d : Q → Q → ℕ} {cb : L → Q} (hQ : Cubes Q d) (hcb : ∀ q, (univ.filter fun u => cb u = q).card ≤ n₀ ∧ ∃ u, cb u = q)
    {s : Sys Q} {w w' w₂ : Wts Q Jt} {C' : ℝ} (hL : (s.prod w.swi).Lip d 1 γ) (hC' : 1 ≤ C') (hsum : ∀ q, ∑ S : Finset Jt, (2 * (n : ℝ)) ^ S.card * w'.wt q S / w.wt q S ≤ C')
    {P₀ P ε : ℝ} (hP₀ : Pm ≤ P₀) (hP : P₀ ≤ P) (hε : 0 ≤ ε) (hε₀ : ε ≤ ε₀)
    (HK : (Jt → Bool) → Matrix L L ℝ) (k1 : ∀ K, (HK K).IsSymm) (k2 : ∀ K, ∀ y : L → ℝ, cH * (y ⬝ᵥ y) ≤ y ⬝ᵥ (HK K *ᵥ y)) (k3 : ∀ K, ∀ y : L → ℝ, y ⬝ᵥ (HK K *ᵥ y) ≤ CH * (y ⬝ᵥ y))
    (k4 : ∀ q S, 2 ^ S.card * w.wt q S ≤ w₂.wt q S) (k5 : ∀ u u', w₂.swi.NB (cb u) (fun K => ((HK (fun j => K j) u u' : ℝ) : ℂ)) (CH * Real.exp (-ν₀ * (d (cb u) (cb u') : ℝ))))
    (M1 : L → L → (s.prod w.swi).Om → ℂ) (m1 : ∀ u u', (s.prod w.swi).NB (cb u) (M1 u u') (ε * Real.exp (-(6 * γ) * (d (cb u) (cb u') : ℝ))))
    (V : Finset Q → (L → ℝ) → (s.prod w.swi).Om → ℂ) (vb : Finset Q → ℝ) (len : Finset Q → ℕ) (v1 : GOK vb len d γ κ₁ P ε) (v2 : ∀ y ω, V ∅ y ω = 0) (v3 : ∀ B ω, ReadsL (labs cb B) fun y => V B y ω)
    (v4 : ∀ B ω, Measurable fun y => V B y ω) (v5 : ∀ B, B.Nonempty → ∃ q ∈ B, ∀ y : L → ℝ, (∀ u ∈ labs cb B, |y u| ≤ P) → (s.prod w.swi).NB q (V B y) (vb B * ∑ u ∈ labs cb B, |y u|))
    (X : Q → (L → ℝ) → (s.prod w.swi).Om → ℝ) (Tq : Q → Finset (s.prod w.swi).I) (ω₁ : (s.prod w.swi).Om) (x1 : ∀ q y, ∀ ω ω', (∀ i ∈ Tq q, ω i = ω' i) → X q y ω = X q y ω') (x2 : ∀ q ω, ReadsL (labs cb {q}) fun y => X q y ω)
    (x3 : ∀ q ω, Measurable fun y => X q y ω) (x4 : ∀ q y ω, (∀ u ∈ labs cb {q}, |y u| ≤ P₀) → X q y ω = 1) (x5 : ∀ q y ω, (∃ u ∈ labs cb {q}, P < |y u|) → X q y ω = 0) (x6 : ∀ q y ω, 0 ≤ X q y ω ∧ X q y ω ≤ 1)
    (x7 : ∀ q, 1 + (s.prod w.swi).wt q (Tq q) ≤ Real.exp P₀)
    (I : (L → ℝ) → (s.prod w.swi).Om → ℂ) (hI : ∀ y ω, I y ω = ((∏ q, X q y ω : ℝ) : ℂ) * Complex.exp (-(1 / 2 * ∑ u, ∑ u', (((HK (swiV w ω) u u' : ℝ) : ℂ) + M1 u u' ω) * ((y u * y u' : ℝ) : ℂ) + ∑ A, V A y ω))) :
    (∀ t : ℝ, 0 ≤ t → ∀ ω, Integrable (fun y : L → ℝ => I y ω * Complex.exp (-(t / 2 * ∑ u, y u ^ 2 : ℝ))) ∧ ∫ y : L → ℝ, I y ω * Complex.exp (-(t / 2 * ∑ u, y u ^ 2 : ℝ)) ≠ 0) ∧
      (∀ ω, ∫ y : L → ℝ, I y ω = (((2 * Real.pi) ^ ((Fintype.card L : ℝ) / 2) : ℝ) : ℂ) * Complex.exp (-∑ q, densF cb (fun y => I y ω) q)) ∧
      ∀ q, (s.prod w'.swi).NB q (fun ω => densF cb (fun y => I y (pairO (fstO ω) (sndO ω))) q) (C₀ * C') := by
  choose H1 h1 a1 a2 a3 a4 using m1
  let XT : Q → Finset (s.prod w.swi).I → (L → ℝ) → (s.prod w.swi).Om → ℂ := fun q T y ω => prt (Tq q) (X q y ω : ℂ) (X q y ω₁ : ℂ) T
  have hXsum : ∀ q y ω, ∑ T, XT q T y ω = (X q y ω : ℂ) := fun q y ω => by
    by_cases h0 : Tq q = ∅
    · have e : ∀ T, XT q T y ω = if T = ∅ then (X q y ω : ℂ) else 0 := fun T => by
        show prt _ _ _ _ = _
        unfold prt
        rw [h0, x1 q y ω ω₁ fun i hi => by rw [h0] at hi; exact absurd hi (Finset.notMem_empty _)]
        split_ifs <;> rfl
      rw [Finset.sum_congr rfl fun T _ => e T, Finset.sum_ite_eq' univ ∅ fun _ => (X q y ω : ℂ)]
      exact ite_eq_left (Finset.mem_univ _)
    · have e : ∀ T, XT q T y ω = (if T = ∅ then (X q y ω₁ : ℂ) else 0) + if T = Tq q then (X q y ω : ℂ) - X q y ω₁ else 0 := fun T => by
        show prt _ _ _ _ = _
        unfold prt
        by_cases h1 : T = ∅
        · rw [ite_eq_left h1, ite_eq_left h1, ite_eq_right (by rw [h1]; exact fun h => h0 h.symm), add_zero]
        · rw [ite_eq_right h1, ite_eq_right h1, zero_add]
      rw [Finset.sum_congr rfl fun T _ => e T, Finset.sum_add_distrib, Finset.sum_ite_eq' univ ∅ fun _ => (X q y ω₁ : ℂ), Finset.sum_ite_eq' univ (Tq q) fun _ => (X q y ω : ℂ) - X q y ω₁,
        ite_eq_left (Finset.mem_univ _), ite_eq_left (Finset.mem_univ _)]
      ring
  let D : SDatKV s w L := ⟨HK, ⟨1, fun T u u' => H1 u u' T, fun T u u' => h1 u u' T, V, vb, len, XT, fun q T => if T = ∅ ∨ T = Tq q then 1 else 0⟩⟩
  have hD : D.OK w₂ d cb cH CH ν₀ γ κ₁ P₀ P ε := by
    refine ⟨k1, k2, k3, k4, k5, rfl, ⟨?_, v1, v2, v3, v4, v5⟩⟩
    have hyy : ∀ y : L → ℝ, 0 ≤ y ⬝ᵥ y := fun y => Finset.sum_nonneg fun i _ => mul_self_nonneg _
    refine ⟨Matrix.isSymm_one, fun y => ?_, fun y => ?_, fun u u' => ?_, fun T u u' => (a1 u u' T).2, fun T u u' ω => a2 u u' T ω, fun u u' => a4 u u', fun q T y ω ω' hω => ?_, fun q T ω y y' hy => ?_, fun q T ω => ?_, fun q T y ω hy => ?_, fun q T y ω hy => ?_, fun q T => ?_, fun q T y ω => ?_, fun q => ?_⟩
    · rw [Matrix.one_mulVec]; exact mul_le_of_le_one_left (hyy y) hcH
    · rw [Matrix.one_mulVec]; exact le_mul_of_one_le_left (hyy y) hCH
    · by_cases hu : u = u'
      · subst hu
        show |(1 : Matrix L L ℝ) u u| ≤ _
        rw [Matrix.one_apply_eq, abs_one, hQ.self]; simpa using hCH
      · show |(1 : Matrix L L ℝ) u u'| ≤ _
        rw [Matrix.one_apply_ne hu, abs_zero]; positivity
    · show prt _ _ _ _ = prt _ _ _ _
      unfold prt
      split_ifs with h1 h2
      · rfl
      · rw [x1 q y ω ω' fun i hi => hω i (by rw [h2]; exact hi)]
      · rfl
    · show prt _ _ _ _ = prt _ _ _ _
      have e1 : X q y ω = X q y' ω := x2 q ω y y' hy
      have e2 : X q y ω₁ = X q y' ω₁ := x2 q ω₁ y y' hy
      rw [e1, e2]
    · show Measurable fun y => prt _ _ _ _
      unfold prt
      split_ifs
      · exact Complex.measurable_ofReal.comp (x3 q ω₁)
      · exact (Complex.measurable_ofReal.comp (x3 q ω)).sub (Complex.measurable_ofReal.comp (x3 q ω₁))
      · exact measurable_const
    · show prt _ _ _ _ = _
      unfold prt
      rw [x4 q y ω hy, x4 q y ω₁ hy, sub_self, Complex.ofReal_one]
      split_ifs <;> rfl
    · show prt _ _ _ _ = _
      unfold prt
      rw [x5 q y ω hy, x5 q y ω₁ hy, sub_self, Complex.ofReal_zero]
      split_ifs <;> rfl
    · show (0 : ℝ) ≤ if _ then 1 else 0
      split_ifs <;> norm_num
    · show ‖prt _ _ _ _‖ ≤ if _ then 1 else 0
      unfold prt
      obtain ⟨b1, b2⟩ := x6 q y ω
      obtain ⟨b3, b4⟩ := x6 q y ω₁
      split_ifs with h1 h2 h3 h4
      · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg b3]; exact b4
      · exact absurd (Or.inl h1) h2
      · rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]; constructor <;> linarith
      · exact absurd (Or.inr h3) h4
      · rw [norm_zero]; exact zero_le_one
      · rw [norm_zero]
    · refine le_trans ?_ (x7 q)
      have e : ∀ T, (s.prod w.swi).wt q T * (if T = ∅ ∨ T = Tq q then (1 : ℝ) else 0) ≤ (if T = ∅ then 1 else 0) + if T = Tq q then (s.prod w.swi).wt q (Tq q) else 0 := fun T => by
        have h0 := (s.prod w.swi).one_le q (Tq q)
        by_cases h1 : T = ∅
        · rw [ite_eq_left (Or.inl h1), ite_eq_left h1, h1, (s.prod w.swi).wt_empty, mul_one]
          split_ifs <;> linarith
        · by_cases h2 : T = Tq q
          · rw [ite_eq_left (Or.inr h2), ite_eq_right h1, ite_eq_left h2, h2]; linarith
          · rw [ite_eq_right (not_or.2 ⟨h1, h2⟩), ite_eq_right h1, ite_eq_right h2]; simp
      refine (Finset.sum_le_sum fun T _ => e T).trans (le_of_eq ?_)
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq' univ ∅ fun _ => (1 : ℝ), Finset.sum_ite_eq' univ (Tq q) fun _ => (s.prod w.swi).wt q (Tq q), ite_eq_left (Finset.mem_univ _), ite_eq_left (Finset.mem_univ _)]
  have hw : ∀ y ω, D.wgt y ω = I y ω := fun y ω => by
    rw [hI]
    show (∏ q, ∑ T, XT q T y ω) * _ = _
    rw [Finset.prod_congr rfl fun q _ => hXsum q y ω, Complex.ofReal_prod]
    congr 3
    congr 2
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun u' _ => ?_
    rw [a3 u u' ω]
  obtain ⟨r1, r2, r3⟩ := HS Q L d cb hQ hcb s Jt w w' w₂ C' hL hC' hsum D P₀ P ε hP₀ hP hε hε₀ hD
  refine ⟨fun t ht ω => ?_, fun ω => ?_, fun q => (r3 q).congr fun ω => ?_⟩
  · have h1 := r1 t ht ω
    simp only [hw] at h1
    exact h1
  · have h1 := r2 ω
    simp only [hw] at h1
    exact h1
  · congr 1; funext y; exact (hw y _).symm

end

end DeP

end

end PaperLean

set_option autoImplicit false
set_option linter.all false

open Finset MeasureTheory Matrix
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

namespace DeP

open NewLeanP5 (cd dT)

attribute [local implicit_reducible] side

variable [LamR]
variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {A : RBase} {K cR η Cd Cc c₁ cs m : ℝ} {h : ℕ} {K₁ J : Fam g} {w : Wd M} {s : Sys (Si (side M g.N))}

/-- the constants and the numbers of the module of admissible families. -/
def Fx (A : RBase) (K cR : ℝ) (P : RPar g) : Prop := ∃ Cd Cc c₁ cs m η : ℝ, AdS.Kst A Cd Cc c₁ cs m ∧ AdS.Kch A Cd Cc m K cR η ∧ P.Good A K cR η

theorem fx : RLem fun A K cR => fun {_ _} _ {_} P => Fx A K cR P :=
  AdS.rlem_k _ _ AdS.rlem_true fun A Cd Cc c₁ cs m K cR η h1 h2 M κ _ g P hP _ => ⟨Cd, Cc, c₁, cs, m, η, h1, h2, hP⟩

/-- **regularity at the live sites.** -/
theorem rgl_live (H : AdS.Kst A Cd Cc c₁ cs m) (Q : AdS.Kch A Cd Cc m K cR η) (hP : P.Good A K cR η) (hh : h < g.N) (hs : SysH g.N h (9 / 10 * A.γ) s) {Y : s.Om → (↥J → Bool) → Yy (side M h)}
    (hY : P.Adm K cR 1 h s K₁ J w Y) (ω : s.Om) (k : ↥J → Bool) {x : Si (side M (h + 1))} (hx : x ∉ HO (stK K₁ J k) h) : P.p.Rgl h (P.s h) P.c₇ (Y ω k) (bl (n := side M h) x) := by
  obtain ⟨G, -, -, -⟩ := AdS.gd_of H Q hP (by omega)
  obtain ⟨Nn, -, -⟩ := AdS.nums H Q hP hh
  have hgM : 64 * A.γ ≤ A.gM := H.ok.γ_le
  have hγ := H.ok.γ_pos
  have hsM : SysH g.N h A.gM s := CoP.sys_mono hs (by linarith)
  have g2 := G.s2 h hh; have g3 := G.r3 h hh
  obtain ⟨lam, F, b1, b2, b3⟩ := hY.A3 k (bl (n := side M h) x) (AdS.near_live G hh hx (by rw [MiP.dT_self]; exact Nat.zero_le _)).1
  have hF : AdS.Rf P.p h s F cR := ⟨fun ω => (b3 ω).crit, fun ω => (b3 ω).real, MiP.FBd.mono' b1 (by rw [one_mul])⟩
  have ha := (AdS.fam_db Nn.C hsM hF ω (bl (n := side M h) x)).1
  have h9 := AdS.Cdc_le Nn.C
  have hin : ∀ v, dT v (bl (n := side M h) x) ≤ P.s h → dT v (bl (n := side M h) x) ≤ P.rh h := fun v hv => by omega
  have hN : AdS.Nr P h (P.s h) (P.Omg K h) (F ω) (Y ω k) lam (bl (n := side M h) x) := AdS.nr_of hh.le (b3 ω) hin (fun b => (ha b).trans (by linarith)) fun p hp => by
    rw [AdS.ref_pl (fun b h1 h2 => AdS.ref_u hh.le (b3 ω) (hin _ h1) (hin _ h2)) hp ((AdS.cuR_le ha p).trans (by linarith))]
    refine AdS.cu_avg hh.le p fun p' hp' => (b2 ω p' ?_).trans (by rw [one_mul])
    have a1 : dT p.1 (bl (n := side M h) x) ≤ P.s h := by simpa using hp 0 0
    have a2 := MiP.dT_tri (prj g.N h p'.1) p.1 (bl (n := side M h) x)
    omega
  exact (AdS.cen_nr Nn.C Nn.C' (AdS.Rf.pt (hF.cr ω) (hF.re ω) (TaP.fbd_pt hF.bd ω)) hN).1

/-- **the window of a site** as a function of the state. -/
def wv (P : RPar g) (h : ℕ) (K₁ J : Fam g) (S : (↥J → Bool) → Lb (side M h) → ℝ) (q : Si (side M (h + 1))) (k : ↥J → Bool) (η : Lb (side M h) → ℝ) : ℝ :=
  if q ∈ HO (stK K₁ J k) h then P.wn h q η else P.wn h q fun u => S k u + η u

/-- a function of the states that does not depend on the states outside `Z`. -/
theorem st_dep {α : Type} {Jt : Type} [Fintype Jt] (φ : (Jt → Bool) → α) (Z : Finset Jt) (H : ∀ k k' : Jt → Bool, ∀ c, c ∉ Z → (∀ c', c' ≠ c → k c' = k' c') → φ k = φ k') (k k' : Jt → Bool) (e : ∀ c ∈ Z, k c = k' c) : φ k = φ k' := by
  have h1 := TyR.sw_const (fun k₁ : Jt → Bool => φ fun c => if c ∈ Z then k c else k₁ c) (fun k₁ k₂ c hc => by
    by_cases hcZ : c ∈ Z
    · congr 1; funext c'
      by_cases h2 : c' ∈ Z
      · simp only [ite_eq_left h2]
      · simp only [ite_eq_right h2]; exact hc c' fun e => h2 (e ▸ hcZ)
    · refine H _ _ c hcZ fun c' hc' => ?_
      by_cases h2 : c' ∈ Z
      · simp only [ite_eq_left h2]
      · simp only [ite_eq_right h2]; exact hc c' hc') k k'
  have e1 : (fun c => if c ∈ Z then k c else k c) = k := funext fun c => by split_ifs <;> rfl
  have e2 : (fun c => if c ∈ Z then k c else k' c) = k' := funext fun c => by
    by_cases h2 : c ∈ Z
    · rw [ite_eq_left h2]; exact e c h2
    · rw [ite_eq_right h2]
  simp only [e1, e2] at h1
  exact h1

/-- the held set at a cube changes with the regions over the cube only. -/
theorem ho_one (hF : IsFam g (K₁ ∪ J)) (hh : h < g.N) {q : Si (side M (h + 1))} {k k' : ↥J → Bool} {c : ↥J} (hc : q ∉ ovW (h + 1) c.1) (e : ∀ c', c' ≠ c → k c' = k' c') (hq : q ∈ HO (stK K₁ J k) h) : q ∈ HO (stK K₁ J k') h := by
  rw [GeP.HO_union (VeP.fam_sub hF (VeP.stK_sub K₁ J k)) hh, Finset.mem_biUnion] at hq
  rw [GeP.HO_union (VeP.fam_sub hF (VeP.stK_sub K₁ J k')) hh, Finset.mem_biUnion]
  obtain ⟨d, h1, h2⟩ := hq
  refine ⟨d, ?_, h2⟩
  rw [VeP.mem_stK] at h1 ⊢
  rcases h1 with h1 | ⟨h1, h3⟩
  · exact Or.inl h1
  · refine Or.inr ⟨h1, ?_⟩
    rw [← e ⟨d, h1⟩ fun e1 => ?_]
    · exact h3
    · refine hc ?_
      rw [← e1]; exact VeP.mem_ovW.2 (GeP.HO_single_WW d hh h2)

theorem wv_dep (hK : 1 ≤ K) (hP : P.Good A K cR 1) (hh : h < g.N) (hF : IsFam g (K₁ ∪ J)) {S : (↥J → Bool) → Lb (side M h) → ℝ} (hS : P.ShOK K h K₁ J S) (q : Si (side M (h + 1))) (η : Lb (side M h) → ℝ) (k k' : ↥J → Bool)
    (e : ∀ c ∈ univ.filter (fun c : ↥J => q ∈ ovW (h + 1) c.1), k c = k' c) : wv P h K₁ J S q k η = wv P h K₁ J S q k' η := by
  refine st_dep (fun k => wv P h K₁ J S q k η) _ (fun k k' c hc hk => ?_) k k' e
  have hc' : q ∉ ovW (h + 1) c.1 := fun h1 => hc (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩)
  have h1 : q ∈ HO (stK K₁ J k) h ↔ q ∈ HO (stK K₁ J k') h := ⟨ho_one hF hh hc' hk, ho_one hF hh hc' fun c' h1 => (hk c' h1).symm⟩
  have h2 : ∀ u : Lb (side M h), cbL u = q → S k u = S k' u := fun u hu => hS.loc k k' c hk u fun z hz => by
    have h2 := TyR.geo1d hK hP hh hc' (x := cbL u) (by rw [hu, MiP.dT_self]; exact Nat.zero_le _) (TyR.ho_ovR c.1 hh hz)
    exact lt_of_le_of_lt (le_max_right _ _) h2
  show (if _ then _ else _) = if _ then _ else _
  by_cases h3 : q ∈ HO (stK K₁ J k) h
  · rw [ite_eq_left h3, ite_eq_left (h1.1 h3)]
  · rw [ite_eq_right h3, ite_eq_right fun h4 => h3 (h1.2 h4)]
    exact LaP.wn_rd P q fun u hu => by rw [h2 u hu]

theorem wn_big {q : Si (side M (h + 1))} {l : Lb (side M h) → ℝ} {u : Lb (side M h)} (hu : cbL u = q) (h1 : P.P1 h < |l u|) : P.wn h q l = 0 := by
  by_contra h2
  exact absurd (LaP.wn_le P h2 u hu) (not_le.2 h1)

theorem wn_small {q : Si (side M (h + 1))} {l : Lb (side M h) → ℝ} (h0 : 0 ≤ P.P1 h) (h1 : ∀ u, cbL u = q → |l u| ≤ 5 / 8 * P.P1 h) : P.wn h q l = 1 := by
  refine (LaP.wn_iff P q l).1.2 ⟨?_, fun b hb => (h1 (Sum.inr b) hb).trans (by linarith)⟩
  rw [Real.sqrt_le_left h0]
  have a1 := sq_le_sq' (abs_le.1 (h1 (Sum.inl (q, 0)) rfl)).1 (abs_le.1 (h1 (Sum.inl (q, 0)) rfl)).2
  have a2 := sq_le_sq' (abs_le.1 (h1 (Sum.inl (q, 1)) rfl)).1 (abs_le.1 (h1 (Sum.inl (q, 1)) rfl)).2
  nlinarith [sq_nonneg (P.P1 h)]

theorem mem_labs {q : Si (side M (h + 1))} {u : Lb (side M h)} : u ∈ labs (VeP.cbh M h) {q} ↔ cbL u = q := by
  unfold labs; simp [VeP.cbh]

/-- the windows at one state: local, measurable, 1 for small labels, 0 for large ones. -/
theorem wv_loc (S : (↥J → Bool) → Lb (side M h) → ℝ) (q : Si (side M (h + 1))) (k : ↥J → Bool) : ReadsL (labs (VeP.cbh M h) {q}) fun η => wv P h K₁ J S q k η := fun η η' e => by
  have e' : ∀ u : Lb (side M h), cbL u = q → η u = η' u := fun u hu => e u (mem_labs.2 hu)
  show (if _ then _ else _) = if _ then _ else _
  split_ifs
  · exact LaP.wn_rd P q e'
  · exact LaP.wn_rd P q fun u hu => by rw [e' u hu]
theorem wv_meas (S : (↥J → Bool) → Lb (side M h) → ℝ) (q : Si (side M (h + 1))) (k : ↥J → Bool) : Measurable fun η => wv P h K₁ J S q k η := by
  unfold wv
  split_ifs
  · exact LaP.ms_wn q
  · exact (LaP.ms_wn q).comp (measurable_pi_iff.2 fun u => (measurable_pi_apply u).const_add _)
theorem wv_01 (S : (↥J → Bool) → Lb (side M h) → ℝ) (q : Si (side M (h + 1))) (k : ↥J → Bool) (η : Lb (side M h) → ℝ) : 0 ≤ wv P h K₁ J S q k η ∧ wv P h K₁ J S q k η ≤ 1 := by
  have h1 : ∀ l, 0 ≤ P.wn h q l ∧ P.wn h q l ≤ 1 := fun l => by rcases (LaP.wn_iff P q l).2 with e | e <;> rw [e] <;> norm_num
  unfold wv; split_ifs <;> exact h1 _
theorem wv_one (h0 : 0 ≤ P.P1 h) {S : (↥J → Bool) → Lb (side M h) → ℝ} (hS : ∀ k u, |S k u| ≤ P.P1 h / 8) (q : Si (side M (h + 1))) (k : ↥J → Bool) (η : Lb (side M h) → ℝ) (hη : ∀ u ∈ labs (VeP.cbh M h) {q}, |η u| ≤ P.P1 h / 2) : wv P h K₁ J S q k η = 1 := by
  unfold wv; split_ifs
  · exact wn_small h0 fun u hu => (hη u (mem_labs.2 hu)).trans (by linarith)
  · exact wn_small h0 fun u hu => (abs_add_le _ _).trans (by linarith [hη u (mem_labs.2 hu), hS k u])
theorem wv_zero (h0 : 0 ≤ P.P1 h) {S : (↥J → Bool) → Lb (side M h) → ℝ} (hS : ∀ k u, |S k u| ≤ P.P1 h / 8) (q : Si (side M (h + 1))) (k : ↥J → Bool) (η : Lb (side M h) → ℝ) (hη : ∃ u ∈ labs (VeP.cbh M h) {q}, 9 / 8 * P.P1 h < |η u|) : wv P h K₁ J S q k η = 0 := by
  obtain ⟨u, hu, h1⟩ := hη
  rw [mem_labs] at hu
  unfold wv; split_ifs
  · exact wn_big hu (by linarith)
  · refine wn_big hu ?_
    have h2 : |η u| ≤ |S k u + η u| + |S k u| := by
      calc |η u| = |(S k u + η u) - S k u| := by congr 1; ring
        _ ≤ _ := abs_sub _ _
    linarith [hS k u]

end DeP

end

end PaperLean

set_option autoImplicit false
set_option linter.all false

open Finset MeasureTheory Matrix
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

/-- **L8, first part.** The integral over the labels is `(2π)^(n/2)` times the exponential of minus the sum of the densities; the densities are bounded by an absolute constant. -/
def DensReg1 [LamR] : Prop := RPre fun _ _ _ _ _ Cd A K cR => fun {M _} _ {g} P => ∀ h, h < g.N → P.RegInd A K cR (h + 1) → ∀ (K₁ J : Fam g) (w : Wd M) (s : Sys (Si (side M g.N))) (r : ℝ) (hr : 0 ≤ r) (Y : s.Om → (↥J → Bool) → Yy (side M h)),
  IsFam g (K₁ ∪ J) → Disjoint K₁ J → AdmSys A.γ h s J r hr → P.Adm K cR 1 h s K₁ J w Y →
    (∀ ω k, Integrable (P.wgS h (P.Fh (h + 1)) (stK K₁ J k) (Y ω k) w) ∧
      ∫ η, P.wgS h (P.Fh (h + 1)) (stK K₁ J k) (Y ω k) w η = (2 * Real.pi) ^ ((Fintype.card (Lb (side M h)) : ℝ) / 2) * Real.exp (-∑ x, P.dnS h (P.Fh (h + 1)) (stK K₁ J k) (Y ω k) w x)) ∧
    ∀ (hr' : 0 ≤ A.γ / 20) (x₁ : Si (side M (h + 1))) (x), prj g.N (h + 1) x = x₁ →
      (sysJ h s J (A.γ / 20) hr').NB x (fun ω => ((P.dnS h (P.Fh (h + 1)) (stK K₁ J (kapO ω)) (Y (ordO ω) (kapO ω)) w x₁ : ℝ) : ℂ)) Cd

namespace DeP

open NewLeanP5 (cd dT)

variable [LamR]
variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {A : RBase} {K cR : ℝ} {h : ℕ} {K₁ J : Fam g} {w : Wd M} {s : Sys (Si (side M g.N))}

/-- the integrand of the step where the windows do not vanish. -/
theorem wgS_wv (hh : h < g.N) (S : (↥J → Bool) → Lb (side M h) → ℝ) (ω : s.Om) (k : ↥J → Bool) {Y : s.Om → (↥J → Bool) → Yy (side M h)} (hS : P.shf h (stK K₁ J k) (Y ω k) w = S k)
    (hR : ∀ x, x ∉ HO (stK K₁ J k) h → P.p.Rgl h (P.s h) P.c₇ (Y ω k) (bl (n := side M h) x)) (η : Lb (side M h) → ℝ) :
    P.wgS h (P.Fh (h + 1)) (stK K₁ J k) (Y ω k) w η = (∏ q, wv P h K₁ J S q k η) * Real.exp (-(P.EK h (P.Fh (h + 1)) (stK K₁ J k) (Y ω k) w η - P.EK h (P.Fh (h + 1)) (stK K₁ J k) (Y ω k) w 0 +
      1 / 2 * ∑ u ∈ univ.filter (fun u => cbL u ∈ HO (stK K₁ J k) h), η u ^ 2)) := by
  unfold RPar.wgS
  congr 1
  · refine Finset.prod_congr rfl fun x _ => ?_
    unfold wv
    by_cases hx : x ∈ HO (stK K₁ J k) h
    · rw [ite_eq_left hx, ite_eq_left hx]
    · rw [ite_eq_right hx, ite_eq_right hx, ite_eq_left (hR x hx), hS]
  · congr 1; ring


/-- the hypotheses of the vertices and of the form at one step, for given data. -/
structure VDat (P : RPar g) (A : RBase) (h : ℕ) (K₁ J : Fam g) (w : Wd M) (s : Sys (Si (side M g.N))) (Y : s.Om → (↥J → Bool) → Yy (side M h)) (S : (↥J → Bool) → Lb (side M h) → ℝ) (ω₀ : s.Om) (hr' : 0 ≤ A.γ / 80) (cH CH ν₀ κ₁ ε : ℝ) : Prop where
  f1 : ∀ k, (P.fmK h (stK K₁ J k) (Y ω₀ k) w (S k)).IsSymm ∧ (∀ y : Lb (side M h) → ℝ, cH * (y ⬝ᵥ y) ≤ y ⬝ᵥ (P.fmK h (stK K₁ J k) (Y ω₀ k) w (S k) *ᵥ y)) ∧ ∀ y : Lb (side M h) → ℝ, y ⬝ᵥ (P.fmK h (stK K₁ J k) (Y ω₀ k) w (S k) *ᵥ y) ≤ CH * (y ⬝ᵥ y)
  f2 : ∀ u u' x, prj g.N (h + 1) x = cbL u →
      (regW2 (h + 1) J (A.γ / 80) hr').swi.NB x (fun k => ((P.fmK h (stK K₁ J fun c => k c) (Y ω₀ fun c => k c) w (S fun c => k c) u u' : ℝ) : ℂ)) (CH * Real.exp (-ν₀ * (dT (cbL u) (cbL u') : ℝ))) ∧
      (sysJ (h + 1) s J (A.γ / 80) hr').NB x (fun ω => ((P.fmK h (stK K₁ J (kapO ω)) (Y (ordO ω) (kapO ω)) w (S (kapO ω)) u u' - P.fmK h (stK K₁ J (kapO ω)) (Y ω₀ (kapO ω)) w (S (kapO ω)) u u' : ℝ) : ℂ))
        (ε * Real.exp (-(6 / 5 * A.γ) * (dT (cbL u) (cbL u') : ℝ)))
  v : ∃ (V : Finset (Si (side M (h + 1))) → (Lb (side M h) → ℝ) → (sysJ (h + 1) s J (A.γ / 80) hr').Om → ℂ) (vb : Finset (Si (side M (h + 1))) → ℝ) (len : Finset (Si (side M (h + 1))) → ℕ),
      GOK vb len dT (sigS A.γ) κ₁ (P.PP h) ε ∧ (∀ η ω, V ∅ η ω = 0) ∧ (∀ B ω, ReadsL (labs (cbL (n := side M h)) B) fun η => V B η ω) ∧ (∀ B ω, Measurable fun η => V B η ω) ∧
      (∀ B, B.Nonempty → ∃ q ∈ B, ∀ x, prj g.N (h + 1) x = q → ∀ η : Lb (side M h) → ℝ, (∀ u ∈ labs (cbL (n := side M h)) B, |η u| ≤ P.PP h) →
        (sysJ (h + 1) s J (A.γ / 80) hr').NB x (V B η) (vb B * ∑ u ∈ labs (cbL (n := side M h)) B, |η u|)) ∧
      ∀ (η : Lb (side M h) → ℝ), (∀ u, |η u| ≤ P.PP h) → ∀ ω : (sysJ (h + 1) s J (A.γ / 80) hr').Om, let σ := stK K₁ J (kapO ω)
        ((P.EK h (P.Fh (h + 1)) σ (Y (ordO ω) (kapO ω)) w η - P.EK h (P.Fh (h + 1)) σ (Y (ordO ω) (kapO ω)) w 0 + 1 / 2 * ∑ u ∈ univ.filter (fun u => cbL u ∈ HO σ h), η u ^ 2 : ℝ) : ℂ) =
          ((1 / 2 * (η ⬝ᵥ (P.fmK h σ (Y (ordO ω) (kapO ω)) w (S (kapO ω)) *ᵥ η)) : ℝ) : ℂ) + ∑ B, V B η ω

end DeP

namespace DeP

open NewLeanP5 (cd dT)

attribute [local implicit_reducible] side

variable [LamR]
variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {A : RBase} {K cR : ℝ} {h : ℕ} {K₁ J : Fam g} {w : Wd M} {s : Sys (Si (side M g.N))}

/-- a point of a system of parameters and regions. -/
def uq (N h : ℕ) (q : Si (side M (h + 1))) : Si (side M N) := upv N (h + 1) q

/-- the integrand is real: from the complex formula to the real one. -/
theorem real_form {Q L : Type} [Fintype Q] [Fintype L] (cb : L → Q) (f : (L → ℝ) → ℝ) {C : ℝ} (h1 : Integrable fun y => ((f y : ℝ) : ℂ))
    (h2 : ∫ y, ((f y : ℝ) : ℂ) = ((C : ℝ) : ℂ) * Complex.exp (-∑ q, densF cb (fun y => ((f y : ℝ) : ℂ)) q)) : Integrable f ∧ ∫ y, f y = C * Real.exp (-∑ q, (densF cb (fun y => ((f y : ℝ) : ℂ)) q).re) := by
  have h3 : Integrable f := by simpa using h1.re
  refine ⟨h3, ?_⟩
  have h4 : ∀ q, densF cb (fun y => ((f y : ℝ) : ℂ)) q = (((densF cb (fun y => ((f y : ℝ) : ℂ)) q).re : ℝ) : ℂ) := fun q => by
    apply Complex.ext
    · simp
    · rw [Complex.ofReal_im]; exact OnS.densF_real cb (fun y => Complex.ofReal_im _) q
  rw [Finset.sum_congr rfl fun q _ => h4 q, ← Complex.ofReal_sum, ← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_mul, integral_complex_ofReal] at h2
  exact_mod_cast h2

theorem pair_eta {Q : Type} {s s' : Sys Q} (ω : (s.prod s').Om) : (pairO (fstO ω) (sndO ω) : (s.prod s').Om) = ω := by
  funext i; cases i <;> rfl

/-- weights seen from other cubes. -/
def wco {Q Q' L : Type} (w : Wts Q L) (f : Q' → Q) : Wts Q' L where
  wt := fun q T => w.wt (f q) T
  wt_empty := fun q => w.wt_empty (f q)
  one_le := fun q => w.one_le (f q)
  wt_mono := fun q => w.wt_mono (f q)
  wt_union := fun q => w.wt_union (f q)

/-- the regions with the rate `γ/80` of the next height, `γ/20` of this height, with the factor 2. -/
abbrev w80 (γ : ℝ) (h : ℕ) (J : Fam g) (hr : 0 ≤ γ / 80) : Wts (Si (side M (h + 1))) ↥J := wco (regW (h + 1) J (γ / 80) hr) (uq g.N h)
abbrev w20 (γ : ℝ) (h : ℕ) (J : Fam g) (hr : 0 ≤ γ / 20) : Wts (Si (side M (h + 1))) ↥J := wco (regW h J (γ / 20) hr) (uq g.N h)
abbrev w2 (γ : ℝ) (h : ℕ) (J : Fam g) (hr : 0 ≤ γ / 80) : Wts (Si (side M (h + 1))) ↥J := wco (regW2 (h + 1) J (γ / 80) hr) (uq g.N h)

theorem prj_uq (hh : h < g.N) (q : Si (side M (h + 1))) : prj g.N (h + 1) (uq g.N h q) = q := OnS.prj_upv hh q

theorem lip_uq (hh : h < g.N) {γ : ℝ} (hγ : 0 ≤ γ) {s₁ : Sys (Si (side M g.N))} (hs : SysH g.N (h + 1) γ s₁) : (s₁.comap (uq g.N h)).Lip dT 1 γ := fun q q' T => by
  have h1 := hs (uq g.N h q) (uq g.N h q') T
  refine h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) zero_le_one) (zero_le_one.trans (s₁.one_le _ _)))
  have h2 : (dT (uq g.N h q) (uq g.N h q') : ℝ) ≤ 5 ^ (g.N - (h + 1)) * dT q q' := by exact_mod_cast OnS.dT_upv hh q q'
  calc _ ≤ γ * (1 / 5 : ℝ) ^ (g.N - (h + 1)) * (5 ^ (g.N - (h + 1)) * dT q q') := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = γ * ((1 / 5 : ℝ) ^ (g.N - (h + 1)) * 5 ^ (g.N - (h + 1))) * dT q q' := by ring
    _ = _ := by rw [TaP.pow_cancel, mul_one]

/-- the weight of the regions over a cube is 1. -/
theorem wt_over (hF : IsFam g J) (hh : h < g.N) {γ : ℝ} (hr : 0 ≤ γ / 80) (q : Si (side M (h + 1))) : (w80 γ h J hr).wt q (univ.filter fun c : ↥J => q ∈ ovW (h + 1) c.1) = 1 := by
  show (∏ _c ∈ _, (1 : ℝ)) * Real.exp (_ * (netp dT (fun c : ↥J => plW c.1) (uq g.N h q) (univ.filter fun c : ↥J => q ∈ ovW (h + 1) c.1) : ℝ)) = 1
  have h3 : netp dT (fun c : ↥J => plW c.1) (uq g.N h q) (univ.filter fun c : ↥J => q ∈ ovW (h + 1) c.1) = 0 := by
    refine Nat.sInf_eq_zero.mpr (Or.inl ⟨∅, Finset.sum_empty, fun c hc => ⟨uq g.N h q, ?_, Relation.ReflTransGen.refl⟩⟩)
    have h1 : uq g.N h q ∈ ovW g.N c.1 := by
      rw [VeP.mem_ovW, VeP.up_prj g.N (h + 1) hh, prj_uq hh]; exact VeP.mem_ovW.1 (Finset.mem_filter.1 hc).2
    show _ ∈ plW c.1
    unfold plW; rw [ite_eq_left ⟨_, h1⟩]; exact h1
  rw [h3]; simp

theorem w2_le {γ : ℝ} (hr : 0 ≤ γ / 80) (q : Si (side M (h + 1))) (S : Finset ↥J) : 2 ^ S.card * (w80 γ h J hr).wt q S ≤ (w2 γ h J hr).wt q S := by
  show 2 ^ S.card * ((∏ _c ∈ S, (1 : ℝ)) * _) ≤ (∏ _c ∈ S, (2 : ℝ)) * _
  rw [Finset.prod_const_one, one_mul, Finset.prod_const]

/-- the switches in a point of the system. -/
theorem kap_eq {γ : ℝ} {hr : 0 ≤ γ / 80} (ω : ((s.comap (uq g.N h)).prod (w80 γ h J hr).swi).Om) : swiV (w80 γ h J hr) ω = kapO (h := h + 1) (s := s) (J := J) (r := γ / 80) (hr := hr) ω := rfl

/-- a quadratic form as a double sum. -/
theorem qf_sum {L : Type} [Fintype L] (H : Matrix L L ℝ) (H1 : L → L → ℂ) (M' : Matrix L L ℝ) (e : ∀ u u', ((H u u' : ℝ) : ℂ) + H1 u u' = ((M' u u' : ℝ) : ℂ)) (y : L → ℝ) :
    1 / 2 * ∑ u, ∑ u', (((H u u' : ℝ) : ℂ) + H1 u u') * ((y u * y u' : ℝ) : ℂ) = ((1 / 2 * (y ⬝ᵥ (M' *ᵥ y)) : ℝ) : ℂ) := by
  have h1 : y ⬝ᵥ (M' *ᵥ y) = ∑ u, ∑ u', M' u u' * (y u * y u') := by
    show ∑ u, y u * ∑ u', M' u u' * y u' = _
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u' _ => by ring
  rw [h1]; push_cast
  congr 1
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun u' _ => ?_
  rw [e]

theorem hcb5 : ∀ q : Si (side M (h + 1)), (univ.filter fun u : Lb (side M h) => VeP.cbh M h u = q).card ≤ 5 ∧ ∃ u : Lb (side M h), VeP.cbh M h u = q := fun q =>
  ⟨(Finset.card_le_card fun u hu => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hu).2⟩).trans ((flucCoord (side M h)).2.2.2.2 q).2, Sum.inl (q, 0), rfl⟩

/-- **the first claim for given data.** -/
theorem part_one {cH CH ν₀ κ₁ ε₀ Pm C₀ C' ε : ℝ} {n : ℕ} (hcH : cH ≤ 1) (hCH : 1 ≤ CH) (hγ : 0 < A.γ) (hγ1 : A.γ ≤ 1) (HS : StpC cH CH ν₀ (sigS A.γ) κ₁ ε₀ Pm C₀ 5 n) (hK : 1 ≤ K) (hP : P.Good A K cR 1) (hh : h < g.N) (hF : IsFam g (K₁ ∪ J))
    {r : ℝ} {hr : 0 ≤ r} (hs : AdmSys A.γ h s J r hr) {Y : s.Om → (↥J → Bool) → Yy (side M h)} {S : (↥J → Bool) → Lb (side M h) → ℝ} (hS : P.ShOK K h K₁ J S) (hSe : ∀ ω k, P.shf h (stK K₁ J k) (Y ω k) w = S k)
    (hR : ∀ ω k x, x ∉ HO (stK K₁ J k) h → P.p.Rgl h (P.s h) P.c₇ (Y ω k) (bl (n := side M h) x)) {ω₀ : s.Om} {hr' : 0 ≤ A.γ / 80} (hε : 0 ≤ ε) (hε₀ : ε ≤ ε₀) (D : VDat P A h K₁ J w s Y S ω₀ hr' cH CH ν₀ κ₁ ε)
    (hr'' : 0 ≤ A.γ / 20) (hC' : 1 ≤ C') (hsum : ∀ x : Si (side M g.N), ∑ S : Finset ↥J, (2 * (n : ℝ)) ^ S.card * (regW h J (A.γ / 20) hr'').wt x S / (regW (h + 1) J (A.γ / 80) hr').wt x S ≤ C')
    (hP1 : 2 * Pm ≤ P.P1 h) (hP2 : 2 ≤ P.P1 h) :
    (∀ ω k, Integrable (P.wgS h (P.Fh (h + 1)) (stK K₁ J k) (Y ω k) w) ∧
      ∫ η, P.wgS h (P.Fh (h + 1)) (stK K₁ J k) (Y ω k) w η = (2 * Real.pi) ^ ((Fintype.card (Lb (side M h)) : ℝ) / 2) * Real.exp (-∑ x, P.dnS h (P.Fh (h + 1)) (stK K₁ J k) (Y ω k) w x)) ∧
    ∀ q : Si (side M (h + 1)), (sysJ h s J (A.γ / 20) hr'').NB (uq g.N h q) (fun ω => ((P.dnS h (P.Fh (h + 1)) (stK K₁ J (kapO ω)) (Y (ordO ω) (kapO ω)) w q : ℝ) : ℂ)) (C₀ * C') := by
  obtain ⟨V, vb, len, v1, v2, v3, v4, v5, v6⟩ := D.v
  have hFJ : IsFam g J := VeP.fam_sub hF Finset.subset_union_right
  have h1e : P.P1 h = K ^ 2 * P.pk (h + 1) := hP.P1_eq h
  have hSl : ∀ k u, |S k u| ≤ P.P1 h / 8 := fun k u => by rw [h1e]; exact hS.le k u
  have hP10 : 0 ≤ P.P1 h := by linarith
  have hPP : P.PP h = 9 / 8 * P.P1 h := rfl
  let sJ : Sys (Si (side M (h + 1))) := (s.comap (uq g.N h)).prod (w80 A.γ h J hr').swi
  let ko : sJ.Om → ↥J → Bool := fun ω => kapO (h := h + 1) (s := s) (J := J) (r := A.γ / 80) (hr := hr') ω
  let oo : sJ.Om → s.Om := fun ω => ordO (h := h + 1) (s := s) (J := J) (r := A.γ / 80) (hr := hr') ω
  let I : (Lb (side M h) → ℝ) → sJ.Om → ℂ := fun η ω => ((P.wgS h (P.Fh (h + 1)) (stK K₁ J (ko ω)) (Y (oo ω) (ko ω)) w η : ℝ) : ℂ)
  obtain ⟨r1, r2, r3⟩ := step_fun (Q := Si (side M (h + 1))) (L := Lb (side M h)) (Jt := ↥J) hcH hCH HS (d := dT) (cb := VeP.cbh M h) MiP.cubesT (fun q => ⟨(le_of_eq (by congr!)).trans (hcb5 q).1, (hcb5 q).2⟩) (s := s.comap (uq g.N h)) (w := w80 A.γ h J hr') (w' := w20 A.γ h J hr'') (w₂ := w2 A.γ h J hr')
    (lip_uq hh (by unfold sigS; positivity) (VeP.sysH1 hγ.le hh hs hr')) hC' (fun q => hsum (uq g.N h q)) (P₀ := P.P1 h / 2) (P := P.PP h) (by linarith) (by rw [hPP]; linarith) hε hε₀
    (fun k => P.fmK h (stK K₁ J k) (Y ω₀ k) w (S k)) (fun k => (D.f1 k).1) (fun k => (D.f1 k).2.1) (fun k => (D.f1 k).2.2) (fun q T => w2_le hr' q T) (fun u u' => (D.f2 u u' (uq g.N h (cbL u)) (prj_uq hh _)).1)
    (fun u u' ω => ((P.fmK h (stK K₁ J (ko ω)) (Y (oo ω) (ko ω)) w (S (ko ω)) u u' - P.fmK h (stK K₁ J (ko ω)) (Y ω₀ (ko ω)) w (S (ko ω)) u u' : ℝ) : ℂ))
    (fun u u' => by
      have h2 := (D.f2 u u' (uq g.N h (cbL u)) (prj_uq hh _)).2
      refine Sys.NB.mono (s := sJ) (q := cbL u) h2 (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hε)
      refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
      unfold sigS; linarith)
    V vb len v1 v2 v3 v4 (fun B hB => by
      obtain ⟨q, hq, h2⟩ := v5 B hB
      exact ⟨q, hq, fun y hy => h2 (uq g.N h q) (prj_uq hh q) y hy⟩)
    (fun q y ω => wv P h K₁ J S q (ko ω) y) (fun q => (univ.filter fun c : ↥J => q ∈ ovW (h + 1) c.1).map ⟨Sum.inr, Sum.inr_injective⟩) (pairO ω₀ fun _ => false)
    (fun q y ω ω' e => wv_dep hK hP hh hF hS q y _ _ fun c hc => e (Sum.inr c) (Finset.mem_map_of_mem _ hc)) (fun q ω => wv_loc S q (ko ω)) (fun q ω => wv_meas S q (ko ω)) (fun q y ω hy => wv_one hP10 hSl q (ko ω) y hy)
    (fun q y ω hy => wv_zero hP10 hSl q (ko ω) y hy) (fun q y ω => wv_01 S q (ko ω) y) (fun q => by
      have h2 := NeP.wt_inR (s := s.comap (uq g.N h)) (s' := (w80 A.γ h J hr').swi) q (univ.filter fun c : ↥J => q ∈ ovW (h + 1) c.1)
      have h3 : ((s.comap (uq g.N h)).prod (w80 A.γ h J hr').swi).wt q ((univ.filter fun c : ↥J => q ∈ ovW (h + 1) c.1).map ⟨Sum.inr, Sum.inr_injective⟩) = 1 := h2.trans (wt_over hFJ hh hr' q)
      rw [h3]
      have := Real.add_one_le_exp (P.P1 h / 2)
      linarith) I (fun y ω => by
      show ((P.wgS _ _ _ _ _ _ : ℝ) : ℂ) = _
      rw [wgS_wv hh S (oo ω) (ko ω) (hSe _ _) (hR _ _) y, Complex.ofReal_mul]
      by_cases hz : (∏ q, wv P h K₁ J S q (ko ω) y) = 0
      · rw [hz]; simp
      · have hy : ∀ u, |y u| ≤ P.PP h := fun u => by
          by_contra hc
          exact hz (Finset.prod_eq_zero (Finset.mem_univ (cbL u)) (wv_zero hP10 hSl _ (ko ω) y ⟨u, mem_labs.2 rfl, not_le.1 hc⟩))
        have h2 := v6 y hy ω
        congr 1
        rw [Complex.ofReal_exp, Complex.ofReal_neg]
        refine congrArg (fun z => Complex.exp (-z)) ?_
        refine h2.trans (congrArg (· + ∑ B, V B y ω) ?_)
        exact (qf_sum _ _ _ (fun u u' => by
          show ((P.fmK h (stK K₁ J (ko ω)) (Y ω₀ (ko ω)) w (S (ko ω)) u u' : ℝ) : ℂ) + ((_ - _ : ℝ) : ℂ) = _
          rw [← Complex.ofReal_add, add_sub_cancel]) y).symm)
  constructor
  · intro ω k
    have h2 := (r1 0 le_rfl (pairO ω k)).1
    have h3 := r2 (pairO ω k)
    refine real_form (VeP.cbh M h) (fun η => P.wgS h (P.Fh (h + 1)) (stK K₁ J k) (Y ω k) w η) ?_ h3
    refine h2.congr (Filter.Eventually.of_forall fun y => ?_)
    show I y (pairO ω k) * _ = I y (pairO ω k)
    simp
  · intro q
    refine (TyR.NB_re (r3 q)).congr fun ω => ?_
    show ((P.dnS h (P.Fh (h + 1)) (stK K₁ J (kapO ω)) (Y (ordO ω) (kapO ω)) w q : ℝ) : ℂ) = _
    rfl

end DeP

namespace DeP

open NewLeanP5 (cd dT)

variable [LamR]
variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {A : RBase} {K cR : ℝ} {h : ℕ} {J : Fam g} {s : Sys (Si (side M g.N))}

theorem num_one (hK : 1 ≤ K) (hP : P.Good A K cR 1) (hh : h < g.N) : K ≤ P.P1 h ∧ K ≤ g.r := by
  have hLL : 1 ≤ P.LL (h + 1) := GeP.LL_ge hP hh
  have hpk : 1 ≤ P.pk (h + 1) := one_le_pow₀ hLL
  constructor
  · rw [hP.P1_eq h]
    calc K = K * 1 := (mul_one K).symm
      _ ≤ K ^ 2 * P.pk (h + 1) := mul_le_mul (by nlinarith) hpk zero_le_one (by positivity)
  · have h8 := hP.rh_low 1 le_rfl (by omega)
    have h9 : 1 ≤ P.LL 1 := GeP.LL_ge hP (by omega)
    rw [hP.rh_zero.2]
    exact (le_mul_of_one_le_right (by linarith) h9).trans h8

/-- the system of the parameters and of the regions with the rate `γ/20`. -/
theorem sys20 {γ : ℝ} (hγ : 0 ≤ γ) (hh : h < g.N) (hs : SysH g.N h (9 / 10 * γ) s) (hr' : 0 ≤ γ / 20) : SysH g.N h γ (sysJ h s J (γ / 20) hr') := by
  have h2 : (regW h J (γ / 20) hr').swi.Lip dT 1 (γ / 20 * (1 / 5 : ℝ) ^ (g.N - h)) := netWts_lip (d := dT) (pl := fun c : ↥J => plW c.1) (fun _ : ↥J => (1 : ℝ)) (γ / 20 * (1 / 5 : ℝ) ^ (g.N - h)) (fun c => plW_ne c.1) (fun _ => le_refl 1) (by positivity) _
  have h4 := (prodNB s (regW h J (γ / 20) hr').swi (MiP.lft (M := M) (N := g.N) (i := h) hh.le 0)).2.2.2.1 dT 1 1 _ _ zero_le_one zero_le_one hs h2
  rw [one_mul] at h4
  refine TaP.lip_mono h4 ?_
  have h5 : (0 : ℝ) < (1 / 5 : ℝ) ^ (g.N - h) := by positivity
  nlinarith

end DeP

set_option maxHeartbeats 1000000 in
open DeP in
/-- **L8, first part.** -/
theorem densReg1 [LamR] (hFo : FormFl) (hSh : ShiftBd) (hGr : GradBd) : DensReg1 := by
  have hV := vertBd regLaw hSh hGr
  intro δ Mc gM k h1 h2 h3 h4 h5 h6 h7
  obtain ⟨cH, CH, ν₀, a1, a2, a3, a4, γ₀, a5, hFo⟩ := hFo δ Mc gM k h1 h2 h3 h4 h5 h6 h7
  obtain ⟨_, _, _, _, _, _, _, γ₁, b5, hV⟩ := hV δ Mc gM k h1 h2 h3 h4 h5 h6 h7
  obtain ⟨_, _, _, _, _, _, _, γ₂, c5, hSF⟩ := VeP.rlem_and hSh fx δ Mc gM k h1 h2 h3 h4 h5 h6 h7
  obtain ⟨ν₁, d1, hSt⟩ := stepSwitchV cH CH ν₀ 5 a1 a2 a3 a4
  refine ⟨cH, CH, ν₀, a1, a2, a3, a4, min (min γ₀ γ₁) (min γ₂ (min 1 (ν₁ / 2))), lt_min (lt_min a5 b5) (lt_min c5 (lt_min one_pos (by positivity))), fun A e1 e2 e3 e4 e5 e6 _ _ _ _ => ?_⟩
  have g1 : A.γ ≤ γ₀ := e6.trans ((min_le_left _ _).trans (min_le_left _ _))
  have g2 : A.γ ≤ γ₁ := e6.trans ((min_le_left _ _).trans (min_le_right _ _))
  have g3 : A.γ ≤ γ₂ := e6.trans ((min_le_right _ _).trans (min_le_left _ _))
  have g4 : A.γ ≤ 1 := e6.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have g5 : A.γ ≤ ν₁ / 2 := e6.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hγ := e1.γ_pos
  obtain ⟨κ₁, ε₀, Pm, C₀, n, s1, s2, s3, s4, s5, hSt⟩ := hSt (sigS A.γ) (by unfold sigS; positivity) (by unfold sigS; linarith)
  obtain ⟨C', r₀, r1, hrat⟩ := ratio_ex hγ g4 (2 * (n : ℝ)) (by have : (1 : ℝ) ≤ n := by exact_mod_cast s5
                                                                linarith)
  obtain ⟨_, K₀, _, k2, hFo⟩ := hFo A e1 e2 e3 e4 e5 g1 κ₁ ε₀ s1 s2
  obtain ⟨_, K₁, _, l2, hV⟩ := hV A e1 e2 e3 e4 e5 g2 κ₁ ε₀ s1 s2
  obtain ⟨_, K₂, _, m2, hSF⟩ := hSF A e1 e2 e3 e4 e5 g3 κ₁ ε₀ s1 s2
  have hC0 : 0 < C₀ * C' := by positivity
  refine ⟨max 1 (3 * (C₀ * C')), max (max K₀ K₁) (max K₂ (r₀ + 2 * Pm + 2)), le_max_left _ _, k2.trans ((le_max_left _ _).trans (le_max_left _ _)), fun K hK => ?_⟩
  obtain ⟨cR₀, k3, hFo⟩ := hFo K (((le_max_left _ _).trans (le_max_left _ _)).trans hK)
  obtain ⟨cR₁, l3, hV⟩ := hV K (((le_max_right _ _).trans (le_max_left _ _)).trans hK)
  obtain ⟨cR₂, m3, hSF⟩ := hSF K (((le_max_left _ _).trans (le_max_right _ _)).trans hK)
  have hK3 : (r₀ : ℝ) + 2 * Pm + 2 ≤ K := ((le_max_right _ _).trans (le_max_right _ _)).trans hK
  have hr0 : (0 : ℝ) ≤ r₀ := Nat.cast_nonneg _
  have hK0 : 1 ≤ K := by linarith
  refine ⟨min (min cR₀ cR₁) (min cR₂ (ε₀ / K)), lt_min (lt_min k3 l3) (lt_min m3 (by positivity)), fun cR n1 n2 => ?_⟩
  obtain ⟨η₀, k4, hFo⟩ := hFo cR n1 (n2.trans ((min_le_left _ _).trans (min_le_left _ _)))
  obtain ⟨η₁, l4, hV⟩ := hV cR n1 (n2.trans ((min_le_left _ _).trans (min_le_right _ _)))
  obtain ⟨η₂, m4, hSF⟩ := hSF cR n1 (n2.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hKc : K * cR ≤ ε₀ := by
    have := n2.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by linarith)] at this; linarith
  refine ⟨min (min η₀ η₁) (min η₂ 1), lt_min (lt_min k4 l4) (lt_min m4 one_pos), fun M κ _ g P hP => ?_⟩
  have hη : 0 < min (min η₀ η₁) (min η₂ 1) := lt_min (lt_min k4 l4) (lt_min m4 one_pos)
  replace hFo := hFo M κ g P (TyR.Good_mono hη ((min_le_left _ _).trans (min_le_left _ _)) hP)
  replace hV := hV M κ g P (TyR.Good_mono hη ((min_le_left _ _).trans (min_le_right _ _)) hP)
  obtain ⟨hSh, Cd, Cc, c₁, cs, m, η, q1, q2, q3⟩ := hSF M κ g P (TyR.Good_mono hη ((min_le_right _ _).trans (min_le_left _ _)) hP)
  have hP1 := TyR.Good_mono hη ((min_le_right _ _).trans (min_le_right _ _)) hP
  intro h hh hI K₁ J w s r hr Y hF hdis hs hY
  obtain ⟨hP1K, hrK⟩ := num_one hK0 hP1 hh
  have hrg : r₀ ≤ g.r := by
    have h10 : (r₀ : ℝ) ≤ g.r := by linarith
    exact_mod_cast h10
  have hsh : SysH g.N h (9 / 10 * A.γ) s := TyR.sys_fst hs.2
  have hr80 : 0 ≤ A.γ / 80 := by positivity
  have hr20 : 0 ≤ A.γ / 20 := by positivity
  have key : ∀ ω₀ : s.Om, _ := fun ω₀ => by
    have hSh' := hSh h hh K₁ J w s r hr Y hF hdis hs hY ω₀
    have hf := hFo h hh K₁ J w s r hr Y hF hdis hs hY (fun k => P.shf h (stK K₁ J k) (Y ω₀ k) w) hSh'.2.1 ω₀ hr80
    have hv := hV h hh hI K₁ J w s r hr Y hF hdis hs hY ω₀ hr80
    exact part_one (S := fun k => P.shf h (stK K₁ J k) (Y ω₀ k) w) (Y := Y) (w := w) (hr := hr) (ω₀ := ω₀) (hr' := hr80) (ε := ε₀) a2 a3 hγ g4 hSt hK0 hP1 hh hF hs hSh'.2.1 (fun ω k => funext fun u => hSh'.1 ω k u)
      (fun ω k x hx => rgl_live q1 q2 q3 hh hsh hY ω k hx) s2.le le_rfl
      ⟨hf.1, fun u u' x hx => ⟨(hf.2 u u' x hx).1, (hf.2 u u' x hx).2.mono (mul_le_mul_of_nonneg_right hKc (Real.exp_pos _).le)⟩, hv⟩ hr20 r1
      (fun x => hrat M κ g J h hh (VeP.fam_sub hF Finset.subset_union_right) hrg hr20 hr80 x) (by linarith) (by linarith [s3])
  refine ⟨fun ω k => (key ω).1 ω k, fun hr' x₁ x hx => ?_⟩
  by_cases hne : Nonempty s.Om
  · obtain ⟨ω₀⟩ := hne
    have h8 := (key ω₀).2 x₁
    have h9 := MiP.mvb (sys20 hγ.le hh hsh hr') hγ.le g4 hh.le (x := x) (x' := uq g.N h x₁) (by
      rw [EnG.prj_step hh, EnG.prj_step hh, prj_uq hh, hx]) h8
    exact h9.mono (le_max_right _ _)
  · refine VeP.nbz x (zero_le_one.trans (le_max_left _ _)) |>.congr fun ω => absurd ⟨ordO ω⟩ hne

end

end PaperLean


set_option autoImplicit false
set_option linter.all false

open Finset MeasureTheory Matrix
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

namespace DeP

open NewLeanP5 (cd dT)

section
variable {Q Jt : Type} [Fintype Jt]

/-- the embedding of the parameters without the last switch, and the restriction of sets. -/
def emE {I Jt : Type} : I ⊕ Jt ↪ I ⊕ (Jt ⊕ Unit) := ⟨fun i => Sum.elim Sum.inl (fun c => Sum.inr (Sum.inl c)) i, fun i i' h => by rcases i with i | i <;> rcases i' with i' | i' <;> simp_all⟩
def prE {I Jt : Type} [Fintype I] [Fintype Jt] (T : Finset (I ⊕ (Jt ⊕ Unit))) : Finset (I ⊕ Jt) := univ.filter fun i => emE i ∈ T
theorem emE_inl {I Jt : Type} (i : I) : emE (Jt := Jt) (Sum.inl i : I ⊕ Jt) = Sum.inl i := rfl
theorem emE_inr {I Jt : Type} (i : Jt) : emE (I := I) (Sum.inr i : I ⊕ Jt) = Sum.inr (Sum.inl i) := rfl
theorem mem_prE {I Jt : Type} [Fintype I] [Fintype Jt] {T : Finset (I ⊕ (Jt ⊕ Unit))} {i : I ⊕ Jt} : i ∈ prE T ↔ emE i ∈ T := by unfold prE; exact Finset.mem_filter.trans ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩
theorem em_lft {I Jt : Type} [Fintype I] [Fintype Jt] (T : Finset (I ⊕ Jt)) : lft (T.map emE) = lft T ∧ lft (rgt (T.map emE)) = rgt T ∧ (Sum.inr () : Jt ⊕ Unit) ∉ rgt (T.map emE) := by
  refine ⟨?_, ?_, ?_⟩
  · ext i; simp only [NeP.mem_lft, Finset.mem_map, Sum.exists, emE_inl, emE_inr]; simp
  · ext i; simp only [NeP.mem_lft, NeP.mem_rgt, Finset.mem_map, Sum.exists, emE_inl, emE_inr]; simp
  · simp only [NeP.mem_rgt, Finset.mem_map, Sum.exists, emE_inl, emE_inr]; simp
theorem pr_lft {I Jt : Type} [Fintype I] [Fintype Jt] (T : Finset (I ⊕ (Jt ⊕ Unit))) : lft (prE T) = lft T ∧ rgt (prE T) = lft (rgt T) := by
  constructor
  · ext i; simp only [NeP.mem_lft, mem_prE, emE_inl]
  · ext i; simp only [NeP.mem_lft, NeP.mem_rgt, mem_prE, emE_inr]

/-- weights with one more switch, with the weight `φ`. -/
def bw (w : Wts Q Jt) (φ : Q → ℝ) (hφ : ∀ q, 1 ≤ φ q) : Wts Q (Jt ⊕ Unit) where
  wt := fun q S => w.wt q (lft S) * if Sum.inr () ∈ S then φ q else 1
  wt_empty := fun q => by
    have : lft (∅ : Finset (Jt ⊕ Unit)) = ∅ := by ext i; simp [lft]
    rw [this, w.wt_empty]; simp
  one_le := fun q S => one_le_mul_of_one_le_of_one_le (w.one_le q _) (by split_ifs; exacts [hφ q, le_rfl])
  wt_mono := fun q S T h => by
    have h0 := w.one_le q (lft T)
    refine mul_le_mul (w.wt_mono q _ _ (lft_mono h)) ?_ (by split_ifs; exacts [zero_le_one.trans (hφ q), zero_le_one]) (by linarith)
    split_ifs with h1 h2
    · exact le_rfl
    · exact absurd (h h1) h2
    · exact hφ q
    · exact le_rfl
  wt_union := fun q S T => by
    have h1 := w.wt_union q (lft S) (lft T)
    have a1 := w.one_le q (lft S); have a2 := w.one_le q (lft T); have h3 := hφ q
    have e0 : lft (S ∪ T) = lft S ∪ lft T := by ext i; simp [lft]
    have h2 : (if Sum.inr () ∈ S ∪ T then φ q else 1) ≤ (if Sum.inr () ∈ S then φ q else 1) * if Sum.inr () ∈ T then φ q else 1 := by
      by_cases b1 : Sum.inr () ∈ S <;> by_cases b2 : Sum.inr () ∈ T <;> simp [b1, b2] <;> nlinarith
    calc _ ≤ (w.wt q (lft S) * w.wt q (lft T)) * ((if Sum.inr () ∈ S then φ q else 1) * if Sum.inr () ∈ T then φ q else 1) := by
          refine mul_le_mul ((le_of_eq (congrArg (w.wt q) ?_)).trans h1) ?_ (by split_ifs <;> linarith) (by positivity)
          · ext i; simp [lft]
          · convert h2
      _ = _ := by ring

variable {s : Sys Q} {w : Wts Q Jt} {φ : Q → ℝ} {hφ : ∀ q, 1 ≤ φ q}

/-- the point without the switch; the switch. -/
def red (ω : (s.prod (bw w φ hφ).swi).Om) : (s.prod w.swi).Om := pairO (fstO ω) fun c => sndO ω (Sum.inl c)
def bit (ω : (s.prod (bw w φ hφ).swi).Om) : Bool := sndO ω (Sum.inr ())
def ext (ω : (s.prod w.swi).Om) (b : Bool) : (s.prod (bw w φ hφ).swi).Om := pairO (fstO ω) fun c => match c with
  | Sum.inl c => (sndO ω c : Bool)
  | Sum.inr _ => b

theorem red_ext (ω : (s.prod w.swi).Om) (b : Bool) : red (ext (hφ := hφ) ω b) = ω := by funext i; cases i <;> rfl
theorem bit_ext (ω : (s.prod w.swi).Om) (b : Bool) : bit (ext (hφ := hφ) ω b) = b := rfl

theorem nb_red {x : Q} {F : (s.prod w.swi).Om → ℂ} {B : ℝ} (h : (s.prod w.swi).NB x F B) : (s.prod (bw w φ hφ).swi).NB x (fun ω => F (red ω)) B := by
  refine VeP.nb_emb (s := s.prod (bw w φ hφ).swi) (s' := s.prod w.swi) (emE (I := s.I) (Jt := Jt)) red ?_ (fun T => le_of_eq ?_) h
  · rintro ω ω' (i | i) e
    · exact e
    · exact e
  · obtain ⟨e1, e2, e3⟩ := em_lft (I := s.I) (Jt := Jt) T
    calc _ = s.wt x (lft (T.map (emE (I := s.I) (Jt := Jt)))) * (w.wt x (lft (rgt (T.map (emE (I := s.I) (Jt := Jt))))) * if (Sum.inr () : Jt ⊕ Unit) ∈ rgt (T.map (emE (I := s.I) (Jt := Jt))) then φ x else 1) := rfl
      _ = s.wt x (lft (I := s.I) (I' := Jt) T) * w.wt x (rgt (I := s.I) (I' := Jt) T) := by rw [e1, e2, ite_eq_right e3, mul_one]
      _ = _ := rfl

/-- **a function that is chosen by the switch.** -/
theorem nb_if {x : Q} {F G : (s.prod w.swi).Om → ℂ} {B B' : ℝ} (h : (s.prod w.swi).NB x F B) (h' : (s.prod w.swi).NB x (fun ω => G ω - F ω) B') :
    (s.prod (bw w φ hφ).swi).NB x (fun ω => if bit ω = true then G (red ω) else F (red ω)) (B + φ x * B') := by
  have h1 : (s.prod (bw w φ hφ).swi).NB x (fun ω => if bit ω = true then (1 : ℂ) else 0) (φ x) := by
    refine (Sys.NB.of_reads x ({Sum.inr (Sum.inr ())} : Finset (s.I ⊕ (Jt ⊕ Unit))) zero_le_one (fun ω ω' e => ?_) fun ω => ?_).mono (le_of_eq ?_)
    · have : bit ω = bit ω' := e _ (Finset.mem_singleton_self _)
      rw [this]
    · split_ifs <;> simp
    · show s.wt x (lft ({Sum.inr (Sum.inr ())} : Finset (s.I ⊕ (Jt ⊕ Unit)))) * (w.wt x (lft (rgt ({Sum.inr (Sum.inr ())} : Finset (s.I ⊕ (Jt ⊕ Unit))))) * if Sum.inr () ∈ rgt ({Sum.inr (Sum.inr ())} : Finset (s.I ⊕ (Jt ⊕ Unit))) then φ x else 1) * 1 = _
      have e1 : lft ({Sum.inr (Sum.inr ())} : Finset (s.I ⊕ (Jt ⊕ Unit))) = ∅ := by ext i; simp [lft]
      have e2 : lft (rgt ({Sum.inr (Sum.inr ())} : Finset (s.I ⊕ (Jt ⊕ Unit)))) = ∅ := by ext i; simp [lft, rgt]
      have e3 : (Sum.inr () : Jt ⊕ Unit) ∈ rgt ({Sum.inr (Sum.inr ())} : Finset (s.I ⊕ (Jt ⊕ Unit))) := by simp [rgt]
      rw [e1, e2, ite_eq_left e3, s.wt_empty, w.wt_empty]; ring
  refine ((nb_red (hφ := hφ) h).add (h1.mul (nb_red (hφ := hφ) h'))).congr fun ω => ?_
  split_ifs <;> ring

/-- **the difference of the two states of the switch.** -/
theorem nb_diff {x : Q} {F : (s.prod (bw w φ hφ).swi).Om → ℂ} {B : ℝ} (h : (s.prod (bw w φ hφ).swi).NB x F B) :
    (s.prod w.swi).NB x (fun ω => F (ext ω false) - F (ext ω true)) (2 * B / φ x) := by
  have hp : 0 < φ x := zero_lt_one.trans_le (hφ x)
  obtain ⟨f, b, h1, h2, h3, h4⟩ := h
  -- the parts that read the switch
  let pr : Finset (s.I ⊕ (Jt ⊕ Unit)) → Finset (s.I ⊕ Jt) := fun T => prE T
  have hwt : ∀ T : Finset (s.I ⊕ (Jt ⊕ Unit)), Sum.inr (Sum.inr ()) ∈ T → (s.prod w.swi).wt x (pr T) = (s.prod (bw w φ hφ).swi).wt x T / φ x := fun T hT => by
    show s.wt x (lft (pr T)) * w.wt x (rgt (pr T)) = s.wt x (lft T) * (w.wt x (lft (rgt T)) * if Sum.inr () ∈ rgt T then φ x else 1) / φ x
    have e1 : lft (pr T) = lft T := (pr_lft T).1
    have e2 : rgt (pr T) = lft (rgt T) := (pr_lft T).2
    rw [e1, e2, ite_eq_left (NeP.mem_rgt.2 hT)]; field_simp
  have hf : ∀ T, (s.prod w.swi).NB x (fun ω => f T (ext ω false) - f T (ext ω true)) ((s.prod (bw w φ hφ).swi).wt x T * b T * (2 / φ x)) := fun T => by
    have hb := (h1 T).1
    by_cases hT : (Sum.inr (Sum.inr ()) : s.I ⊕ (Jt ⊕ Unit)) ∈ T
    · refine (Sys.NB.of_reads x (pr T) (M := 2 * b T) (by positivity) (fun ω ω' e => ?_) fun ω => ?_).mono (le_of_eq ?_)
      · have h5 : ∀ c, f T (ext ω c) = f T (ext (hφ := hφ) ω' c) := fun c => (h1 T).2 _ _ fun i hi => by
          rcases i with i | i | i
          · exact e (Sum.inl i) (mem_prE.2 hi)
          · exact e (Sum.inr i) (mem_prE.2 hi)
          · rfl
        rw [h5, h5]
      · refine (norm_sub_le _ _).trans ?_
        linarith [h2 T (ext ω false), h2 T (ext ω true)]
      · rw [hwt T hT]; ring
    · refine (VeP.nbz x ?_).congr fun ω => ?_
      · have := (s.prod (bw w φ hφ).swi).one_le x T
        positivity
      · rw [(h1 T).2 (ext ω false) (ext ω true) fun i hi => ?_, sub_self]
        rcases i with i | i | i
        · rfl
        · rfl
        · exact absurd hi hT
  refine ((Sys.NB.sum univ fun T _ => hf T).congr fun ω => ?_).mono ?_
  · rw [h3, h3, Finset.sum_sub_distrib]
  · rw [← Finset.sum_mul]
    calc _ ≤ B * (2 / φ x) := mul_le_mul_of_nonneg_right h4 (by positivity)
      _ = _ := by ring

/-- the sum over the sets of switches. -/
theorem sum_bw {w' : Wts Q Jt} {b C : ℝ} (hb : 0 ≤ b) {q : Q} (h : ∑ S : Finset Jt, b ^ S.card * w'.wt q S / w.wt q S ≤ C) :
    ∑ S : Finset (Jt ⊕ Unit), b ^ S.card * (bw w' φ hφ).wt q S / (bw w φ hφ).wt q S ≤ C * (1 + b) := by
  have hp : 0 < φ q := zero_lt_one.trans_le (hφ q)
  let e : Finset (Jt ⊕ Unit) ≃ Finset Jt × Bool :=
    { toFun := fun S => (lft S, decide (Sum.inr () ∈ S))
      invFun := fun p => p.1.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ if p.2 = true then {Sum.inr ()} else ∅
      left_inv := fun S => by
        ext i; rcases i with i | i
        · by_cases h0 : Sum.inr () ∈ S <;> simp [lft, h0]
        · by_cases h0 : Sum.inr () ∈ S <;> simp [h0]
      right_inv := fun p => by
        rcases p with ⟨S, b⟩
        refine Prod.ext ?_ ?_
        · ext i; cases b <;> simp [lft]
        · cases b <;> simp }
  have hcard : ∀ p : Finset Jt × Bool, (e.symm p).card = p.1.card + if p.2 = true then 1 else 0 := fun p => by
    rcases p with ⟨S, b⟩
    show (S.map _ ∪ if b = true then {Sum.inr ()} else ∅).card = _
    cases b
    · simp
    · rw [Finset.card_union_of_disjoint (by simp)]; simp
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  have h1 : ∀ S : Finset Jt, ∑ c : Bool, b ^ (e.symm (S, c)).card * (bw w' φ hφ).wt q (e.symm (S, c)) / (bw w φ hφ).wt q (e.symm (S, c)) = b ^ S.card * w'.wt q S / w.wt q S * (1 + b) := fun S => by
    have a1 : ∀ c, lft (e.symm (S, c)) = S := fun c => congrArg Prod.fst (e.apply_symm_apply (S, c))
    have a2 : ∀ c, decide (Sum.inr () ∈ e.symm (S, c)) = c := fun c => congrArg Prod.snd (e.apply_symm_apply (S, c))
    have a3 : ∀ (v : Wts Q Jt) c, (bw v φ hφ).wt q (e.symm (S, c)) = v.wt q S * if c = true then φ q else 1 := fun v c => by
      show v.wt q (lft _) * _ = _
      rw [a1]; congr 1
      have := a2 c
      cases c <;> simp at this <;> simp [this]
    have hw : 0 < w.wt q S := zero_lt_one.trans_le (w.one_le q S)
    rw [Fintype.sum_bool, a3, a3, a3, a3, hcard, hcard]
    simp only [ite_true, Bool.false_eq_true, ite_false, pow_succ, pow_zero, add_zero, mul_one]
    field_simp
    ring
  rw [Finset.sum_congr rfl fun S _ => h1 S, ← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right h (by linarith)

theorem lip_bw {d : Q → Q → ℕ} {γ δ : ℝ} (h : (s.prod w.swi).Lip d 1 γ) (h' : ∀ q q', φ q ≤ Real.exp (δ * (d q q' : ℝ)) * φ q') (hδ : 0 ≤ δ) : (s.prod (bw w φ hφ).swi).Lip d 1 (γ + δ) := fun q q' T => by
  let pr : Finset (s.I ⊕ Jt) := prE (I := s.I) (Jt := Jt) T
  have hw : ∀ q, (s.prod (bw w φ hφ).swi).wt q T = (s.prod w.swi).wt q pr * if Sum.inr () ∈ rgt T then φ q else 1 := fun q => by
    show s.wt q (lft T) * (w.wt q (lft (rgt T)) * _) = s.wt q (lft pr) * w.wt q (rgt pr) * _
    have e1 : lft pr = lft (I := s.I) (I' := Jt ⊕ Unit) T := (pr_lft (I := s.I) (Jt := Jt) T).1
    have e2 : rgt pr = lft (rgt (I := s.I) (I' := Jt ⊕ Unit) T) := (pr_lft (I := s.I) (Jt := Jt) T).2
    have e3 : ∀ a b c : ℝ, a * (b * c) = a * b * c := fun a b c => (mul_assoc a b c).symm
    rw [e1, e2]
    by_cases hT : (Sum.inr () : Jt ⊕ Unit) ∈ rgt (I := s.I) (I' := Jt ⊕ Unit) T
    · refine (congrArg _ (congrArg _ (ite_eq_left hT))).trans ((e3 _ _ _).trans (congrArg _ (ite_eq_left hT).symm))
    · refine (congrArg _ (congrArg _ (ite_eq_right hT))).trans ((e3 _ _ _).trans (congrArg _ (ite_eq_right hT).symm))
  have h1 := h q q' pr
  have h2 : (if Sum.inr () ∈ rgt T then φ q else 1) ≤ Real.exp (δ * (d q q' : ℝ)) * if Sum.inr () ∈ rgt T then φ q' else 1 := by
    split_ifs
    · exact h' q q'
    · rw [mul_one]; exact Real.one_le_exp (by positivity)
  have h3 := (s.prod w.swi).one_le q pr
  have h4 := (s.prod w.swi).one_le q' pr
  rw [hw, hw, add_mul, Real.exp_add]
  calc _ ≤ (1 * Real.exp (γ * (d q q' : ℝ)) * (s.prod w.swi).wt q' pr) * (Real.exp (δ * (d q q' : ℝ)) * if Sum.inr () ∈ rgt T then φ q' else 1) :=
        mul_le_mul h1 h2 (by split_ifs; exacts [zero_le_one.trans (hφ q), zero_le_one]) (by positivity)
    _ = _ := by ring

theorem bw_le {w₂ : Wts Q Jt} (h : ∀ q S, 2 ^ S.card * w.wt q S ≤ w₂.wt q S) (hφ' : ∀ q, 1 ≤ 2 * φ q) (q : Q) (S : Finset (Jt ⊕ Unit)) : 2 ^ S.card * (bw w φ hφ).wt q S ≤ (bw w₂ (fun q => 2 * φ q) hφ').wt q S := by
  show 2 ^ S.card * (w.wt q (lft S) * if _ then φ q else 1) ≤ w₂.wt q (lft S) * if _ then 2 * φ q else 1
  have hp := hφ q
  have hc : S.card ≤ (lft S).card + if Sum.inr () ∈ S then 1 else 0 := by
    have h1 : S ⊆ (lft S).map ⟨Sum.inl, Sum.inl_injective⟩ ∪ if Sum.inr () ∈ S then {Sum.inr ()} else ∅ := fun i hi => by
      rcases i with i | i
      · exact Finset.mem_union_left _ (Finset.mem_map_of_mem _ (NeP.mem_lft.2 hi))
      · refine Finset.mem_union_right _ ?_
        rw [ite_eq_left hi]; simp
    refine (Finset.card_le_card h1).trans ((Finset.card_union_le _ _).trans ?_)
    rw [Finset.card_map]; split_ifs <;> simp
  have h2 := h q (lft S)
  have h3 : (2 : ℝ) ^ S.card ≤ 2 ^ (lft S).card * if Sum.inr () ∈ S then 2 else 1 := by
    refine (pow_le_pow_right₀ one_le_two hc).trans (le_of_eq ?_)
    rw [pow_add]; split_ifs <;> simp
  have h4 := w.one_le q (lft S)
  calc _ ≤ (2 ^ (lft S).card * if Sum.inr () ∈ S then 2 else 1) * (w.wt q (lft S) * if Sum.inr () ∈ S then φ q else 1) := mul_le_mul_of_nonneg_right h3 (by split_ifs <;> positivity)
    _ = (2 ^ (lft S).card * w.wt q (lft S)) * if Sum.inr () ∈ S then 2 * φ q else 1 := by split_ifs <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h2 (by split_ifs <;> positivity)

end

end DeP

end

end PaperLean

set_option autoImplicit false
set_option linter.all false

open Finset MeasureTheory Matrix
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

namespace DeP

open NewLeanP5 (cd dT)

section
variable [LamR]
variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {A : RBase} {K cR : ℝ} {h : ℕ} {K₁ J : Fam g} {w : Wd M} {s : Sys (Si (side M g.N))}

/-- the weight of the comparison switch. -/
def phi (γ R : ℝ) (x₁ q : Si (side M (h + 1))) : ℝ := Real.exp (γ / 200 * max 0 (R - dT q x₁))

theorem phi_ge {γ R : ℝ} (hγ : 0 ≤ γ) (x₁ q : Si (side M (h + 1))) : 1 ≤ phi γ R x₁ q := Real.one_le_exp (by have := le_max_left 0 (R - dT q x₁); positivity)

theorem phi_lip {γ R : ℝ} (hγ : 0 ≤ γ) (x₁ q q' : Si (side M (h + 1))) : phi γ R x₁ q ≤ Real.exp (γ / 200 * (dT q q' : ℝ)) * phi γ R x₁ q' := by
  unfold phi
  rw [← Real.exp_add, ← mul_add]
  refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (max_le ?_ ?_) (by positivity))
  · have := le_max_left 0 (R - dT q' x₁); positivity
  · have h1 : (dT q' x₁ : ℝ) ≤ dT q q' + dT q x₁ := by
      have := MiP.dT_tri q' q x₁
      rw [MiP.dT_comm q' q] at this
      exact_mod_cast this
    have := le_max_right 0 (R - dT q' x₁)
    linarith

theorem phi_far {γ R : ℝ} {x₁ q : Si (side M (h + 1))} (hq : R ≤ dT q x₁) : phi γ R x₁ q = 1 := by
  unfold phi; rw [max_eq_left (by linarith), mul_zero, Real.exp_zero]

/-- **the hole-free side and the agreement near `x₁`.** `Mo` : the form, `Ro` : the rest at every cube, as functions of the parameters; the numbers `C₂` (class), `ε₂`, `lam`. -/
structure Agr (P : RPar g) (A : RBase) (h : ℕ) (K₁ J : Fam g) (w : Wd M) (s : Sys (Si (side M g.N))) (Y : s.Om → (↥J → Bool) → Yy (side M h)) (S : (↥J → Bool) → Lb (side M h) → ℝ) (ω₀ : s.Om) (hr' : 0 ≤ A.γ / 80)
    (Mo : s.Om → Matrix (Lb (side M h)) (Lb (side M h)) ℝ) (Ro : Si (side M (h + 1)) → (Lb (side M h) → ℝ) → s.Om → ℝ) (x₁ : Si (side M (h + 1))) (R cH CH ν₀ ε₂ lam : ℝ) : Prop where
  c1 : (Mo ω₀).IsSymm ∧ (∀ y : Lb (side M h) → ℝ, cH * (y ⬝ᵥ y) ≤ y ⬝ᵥ (Mo ω₀ *ᵥ y)) ∧ ∀ y : Lb (side M h) → ℝ, y ⬝ᵥ (Mo ω₀ *ᵥ y) ≤ CH * (y ⬝ᵥ y)
  c2 : ∀ u u', |Mo ω₀ u u'| ≤ CH * Real.exp (-ν₀ * (dT (cbL u) (cbL u') : ℝ))
  c3 : ∀ u u' x, prj g.N (h + 1) x = cbL u → s.NB x (fun ω => ((Mo ω u u' - Mo ω₀ u u' : ℝ) : ℂ)) (ε₂ * Real.exp (-(6 / 5 * A.γ) * (dT (cbL u) (cbL u') : ℝ)))
  r1 : ∀ q (φ : (Lb (side M h) → ℝ) → (Lb (side M h) → ℝ)), Measurable φ → (∀ η u, |φ η u| ≤ P.PP h) → ∀ ω, Measurable fun η => Ro q (φ η) ω
  r2 : ∀ q (U : Finset (Si (side M (h + 1)))), U.Nonempty → ∀ η : Lb (side M h) → ℝ, (∀ u, |η u| ≤ P.PP h) → ∀ x, prj g.N (h + 1) x = q →
    s.NB x (VeP.Mix (VeP.cbh M h) U (fun η ω => ((Ro q η ω : ℝ) : ℂ)) η) (10 * lam ^ U.card * VeP.Eb P A h q U η)
  a1 : ∀ q : Si (side M (h + 1)), (dT q x₁ : ℝ) < R → (∀ k, q ∉ HO (stK K₁ J k) h) ∧ ∀ k u, cbL u = q → S k u = 0
  a2 : ∀ u u' : Lb (side M h), (dT (cbL u) x₁ : ℝ) < R → ∀ x, prj g.N (h + 1) x = cbL u →
    (regW2 (h + 1) J (A.γ / 80) hr').swi.NB x (fun k => ((Mo ω₀ u u' - P.fmK h (stK K₁ J fun c => k c) (Y ω₀ fun c => k c) w (S fun c => k c) u u' : ℝ) : ℂ)) (CH * Real.exp (-ν₀ * (dT (cbL u) (cbL u') : ℝ)) / phi A.γ R x₁ (cbL u))
  a3 : ∀ u u' : Lb (side M h), (dT (cbL u) x₁ : ℝ) < R → ∀ x, prj g.N (h + 1) x = cbL u →
    (sysJ (h + 1) s J (A.γ / 80) hr').NB x (fun ω => (((Mo (ordO ω) u u' - Mo ω₀ u u') - (P.fmK h (stK K₁ J (kapO ω)) (Y (ordO ω) (kapO ω)) w (S (kapO ω)) u u' - P.fmK h (stK K₁ J (kapO ω)) (Y ω₀ (kapO ω)) w (S (kapO ω)) u u') : ℝ) : ℂ))
      (ε₂ * Real.exp (-(6 / 5 * A.γ) * (dT (cbL u) (cbL u') : ℝ)) / phi A.γ R x₁ (cbL u))
  a4 : ∀ q : Si (side M (h + 1)), (dT q x₁ : ℝ) < R → ∀ U : Finset (Si (side M (h + 1))), U.Nonempty → ∀ η : Lb (side M h) → ℝ, (∀ u, |η u| ≤ P.PP h) → ∀ x, prj g.N (h + 1) x = q →
    (sysJ (h + 1) s J (A.γ / 80) hr').NB x (VeP.Mix (VeP.cbh M h) U (fun η ω => ((Ro q η (ordO ω) - VeP.Rq P h (stK K₁ J (kapO ω)) (Y (ordO ω) (kapO ω)) w q η : ℝ) : ℂ)) η) (lam ^ U.card * VeP.Eb P A h q U η / phi A.γ R x₁ q)


theorem nb_wt {Q : Type} {S : Sys Q} {x x' : Q} {c : ℝ} (h : ∀ T, S.wt x T ≤ c * S.wt x' T) {F : S.Om → ℂ} {B : ℝ} (hc : 0 ≤ c) (H : S.NB x' F B) : S.NB x F (c * B) := by
  obtain ⟨f, b, h1, h2, h3, h4⟩ := H
  refine ⟨f, b, h1, h2, h3, ?_⟩
  calc _ ≤ ∑ T, c * (S.wt x' T * b T) := Finset.sum_le_sum fun T _ => by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (h T) (h1 T).1
    _ = c * ∑ T, S.wt x' T * b T := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left h4 hc

theorem wt_bw {Q Jt : Type} [Fintype Jt] {s : Sys Q} {w : Wts Q Jt} {φ : Q → ℝ} {hφ : ∀ q, 1 ≤ φ q} {x x' : Q} {a b : ℝ} (ha : 0 ≤ a) (hb : 1 ≤ b) (h : ∀ T, (s.prod w.swi).wt x T ≤ a * (s.prod w.swi).wt x' T) (h' : φ x ≤ b * φ x')
    (T : Finset (s.prod (bw w φ hφ).swi).I) : (s.prod (bw w φ hφ).swi).wt x T ≤ a * b * (s.prod (bw w φ hφ).swi).wt x' T := by
  have hd := lip_bw (s := s) (w := w) (φ := φ) (hφ := hφ) (d := fun _ _ => 0) (γ := 0) (δ := 0)
  let pr : Finset (s.I ⊕ Jt) := prE (I := s.I) (Jt := Jt) T
  have hw : ∀ q, (s.prod (bw w φ hφ).swi).wt q T = (s.prod w.swi).wt q pr * if Sum.inr () ∈ rgt T then φ q else 1 := fun q => by
    show s.wt q (lft T) * (w.wt q (lft (rgt T)) * _) = s.wt q (lft pr) * w.wt q (rgt pr) * _
    have e1 : lft pr = lft (I := s.I) (I' := Jt ⊕ Unit) T := (pr_lft (I := s.I) (Jt := Jt) T).1
    have e2 : rgt pr = lft (rgt (I := s.I) (I' := Jt ⊕ Unit) T) := (pr_lft (I := s.I) (Jt := Jt) T).2
    have e3 : ∀ a b c : ℝ, a * (b * c) = a * b * c := fun a b c => (mul_assoc a b c).symm
    rw [e1, e2]
    by_cases hT : (Sum.inr () : Jt ⊕ Unit) ∈ rgt (I := s.I) (I' := Jt ⊕ Unit) T
    · refine (congrArg _ (congrArg _ (ite_eq_left hT))).trans ((e3 _ _ _).trans (congrArg _ (ite_eq_left hT).symm))
    · refine (congrArg _ (congrArg _ (ite_eq_right hT))).trans ((e3 _ _ _).trans (congrArg _ (ite_eq_right hT).symm))
  have h2 : (if Sum.inr () ∈ rgt T then φ x else 1) ≤ b * if Sum.inr () ∈ rgt T then φ x' else 1 := by
    split_ifs
    · exact h'
    · rw [mul_one]; exact hb
  have h4 := (s.prod w.swi).one_le x' pr
  rw [hw, hw]
  calc _ ≤ (a * (s.prod w.swi).wt x' pr) * (b * if Sum.inr () ∈ rgt T then φ x' else 1) :=
        mul_le_mul (h pr) h2 (by split_ifs; exacts [zero_le_one.trans (hφ x), zero_le_one]) (by positivity)
    _ = _ := by ring

theorem nb_pt {Q Jt : Type} [Fintype Jt] {w : Wts Q Jt} {x : Q} {F : ((SysPt Q).prod w.swi).Om → ℂ} {B : ℝ} (h : ((SysPt Q).prod w.swi).NB x F B) (pt : (SysPt Q).Om) : w.swi.NB x (fun ω => F (pairO pt ω)) B := by
  let e : (SysPt Q).I ⊕ Jt ↪ Jt := ⟨Sum.elim (fun i => i.elim) id, fun i i' h => by
    rcases i with i | i
    · exact i.elim
    · rcases i' with i' | i'
      · exact i'.elim
      · exact congrArg Sum.inr h⟩
  refine VeP.nb_emb (s := w.swi) (s' := (SysPt Q).prod w.swi) e (fun ω => pairO pt ω) (fun ω ω' i hi => ?_) (fun T => ?_) h
  · rcases i with i | i
    · exact i.elim
    · exact hi
  · show w.wt x (Finset.map e T) ≤ (SysPt Q).wt x (lft T) * w.wt x (rgt T)
    refine (w.wt_mono x _ _ fun i hi => ?_).trans (le_mul_of_one_le_left (zero_le_one.trans (w.one_le _ _)) ((SysPt Q).one_le _ _))
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hi
    rcases a with a | a
    · exact a.elim
    · exact NeP.mem_rgt.2 ha

/-- the rate of the parameters and the regions. -/
theorem sysH2 {r : ℝ} {hr : 0 ≤ r} (hA : 0 ≤ A.γ) (hh : h < g.N) (hs : AdmSys A.γ h s J r hr) (hr' : 0 ≤ A.γ / 80) : SysH g.N (h + 1) (77 / 400 * A.γ) (sysJ (h + 1) s J (A.γ / 80) hr') := by
  have h0 : s.Lip dT 1 (9 / 10 * A.γ * (1 / 5 : ℝ) ^ (g.N - h)) := TyR.sys_fst hs.2
  have h2 : (regW (h + 1) J (A.γ / 80) hr').swi.Lip dT 1 (A.γ / 80 * (1 / 5 : ℝ) ^ (g.N - (h + 1))) := netWts_lip (d := dT) (pl := fun c : ↥J => plW c.1) (fun _ : ↥J => (1 : ℝ)) (A.γ / 80 * (1 / 5 : ℝ) ^ (g.N - (h + 1))) (fun c => plW_ne c.1) (fun _ => le_refl 1) (by positivity) _
  have h4 := (prodNB s (regW (h + 1) J (A.γ / 80) hr').swi (MiP.lft (M := M) (N := g.N) (i := h + 1) hh 0)).2.2.2.1 dT 1 1 _ _ zero_le_one zero_le_one h0 h2
  rw [one_mul] at h4
  refine TaP.lip_mono h4 (le_of_eq ?_)
  have e : (1 / 5 : ℝ) ^ (g.N - h) = 1 / 5 * (1 / 5 : ℝ) ^ (g.N - (h + 1)) := by rw [← pow_succ']; congr 1; omega
  rw [e]; ring

/-- the conclusion of `vert_mk` for given constants. -/
def VmC (κ₁ ε σ β lam₀ : ℝ) : Prop := ∀ (Q' Q L : Type) [Fintype Q] [Fintype L] (d : Q → Q → ℕ) (cb : L → Q), Cubes Q d → ∀ (S : Sys Q') (pr : Q' → Q),
    (∀ q q' (F : S.Om → ℂ) (B : ℝ), (∀ x, pr x = q' → S.NB x F B) → ∀ x, pr x = q → S.NB x F (Real.exp (σ * (d q q' : ℝ)) * B)) → ∀ (P lam : ℝ), 0 < P → 0 ≤ lam → lam ≤ lam₀ →
      ∀ R : Q → (L → ℝ) → S.Om → ℂ, (∀ q (φ : (L → ℝ) → (L → ℝ)), Measurable φ → (∀ η u, |φ η u| ≤ P) → ∀ ω, Measurable fun η => R q (φ η) ω) →
        (∀ q (U : Finset Q), U.Nonempty → ∀ η : L → ℝ, (∀ u, |η u| ≤ P) → ∀ x, pr x = q → S.NB x (VeP.Mix cb U (R q) η) (lam ^ U.card * Real.exp (-β * (VeP.nq d q U : ℝ)) * (P⁻¹ * ∑ u ∈ labs cb U, |η u|))) →
          ∃ (V : Finset Q → (L → ℝ) → S.Om → ℂ) (vb : Finset Q → ℝ) (len : Finset Q → ℕ),
            GOK vb len d σ κ₁ P ε ∧ (∀ η ω, V ∅ η ω = 0) ∧ (∀ B ω, ReadsL (labs cb B) fun η => V B η ω) ∧ (∀ B ω, Measurable fun η => V B η ω) ∧
            (∀ B, B.Nonempty → ∃ q ∈ B, ∀ x, pr x = q → ∀ η : L → ℝ, S.NB x (V B η) (vb B * ∑ u ∈ labs cb B, |η u|)) ∧
            ∀ η : L → ℝ, (∀ u, |η u| ≤ P) → ∀ ω, ∑ B, V B η ω = ∑ q, (R q η ω - R q 0 ω)

theorem vmC {κ₁ ε σ β : ℝ} (hκ : 0 < κ₁) (hε : 0 < ε) (hσ : 0 ≤ σ) (hβ : 3 * σ < β) : ∃ lam₀ : ℝ, 0 < lam₀ ∧ VmC κ₁ ε σ β lam₀ := VeP.vert_mk hκ hε hσ hβ

/-- the fine weight of the comparison switch. -/
def phf (N : ℕ) (γ R : ℝ) (x₁ : Si (side M (h + 1))) (x : Si (side M N)) : ℝ := phi γ R x₁ (prj N (h + 1) x)

/-- the system with the comparison switch: the norms at two sites. -/
theorem move2 {r : ℝ} {hr : 0 ≤ r} (hA : 0 ≤ A.γ) (hh : h < g.N) (hs : AdmSys A.γ h s J r hr) (hr' : 0 ≤ A.γ / 80) {R : ℝ} (x₁ : Si (side M (h + 1))) (hφ : ∀ x, 1 ≤ phf g.N A.γ R x₁ x)
    (q q' : Si (side M (h + 1))) (F : (s.prod (bw (regW (h + 1) J (A.γ / 80) hr') (phf g.N A.γ R x₁) hφ).swi).Om → ℂ) (B : ℝ) (hB : ∀ x, prj g.N (h + 1) x = q' → (s.prod (bw (regW (h + 1) J (A.γ / 80) hr') (phf g.N A.γ R x₁) hφ).swi).NB x F B)
    (x : Si (side M g.N)) (hx : prj g.N (h + 1) x = q) : (s.prod (bw (regW (h + 1) J (A.γ / 80) hr') (phf g.N A.γ R x₁) hφ).swi).NB x F (Real.exp (sigS A.γ * (dT q q' : ℝ)) * B) := by
  obtain ⟨x', h1, h2⟩ := VeP.lift_dT (M := M) (N := g.N) _ (h + 1) rfl hh x q'
  rw [hx] at h2
  have h4 : (dT x x' : ℝ) ≤ 5 ^ (g.N - (h + 1)) * dT q q' := by exact_mod_cast h2
  have h5 : ∀ T, (s.prod (regW (h + 1) J (A.γ / 80) hr').swi).wt x T ≤ Real.exp (77 / 400 * A.γ * (dT q q' : ℝ)) * (s.prod (regW (h + 1) J (A.γ / 80) hr').swi).wt x' T := fun T => by
    have h6 := sysH2 hA hh hs hr' x x' T
    refine h6.trans (mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans (Sys.one_le _ _ _)))
    rw [one_mul]
    refine Real.exp_le_exp.2 ?_
    calc _ ≤ 77 / 400 * A.γ * (1 / 5 : ℝ) ^ (g.N - (h + 1)) * (5 ^ (g.N - (h + 1)) * dT q q') := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = 77 / 400 * A.γ * ((1 / 5 : ℝ) ^ (g.N - (h + 1)) * 5 ^ (g.N - (h + 1))) * dT q q' := by ring
      _ = _ := by rw [TaP.pow_cancel, mul_one]
  have h6 : phf g.N A.γ R x₁ x ≤ Real.exp (A.γ / 200 * (dT q q' : ℝ)) * phf g.N A.γ R x₁ x' := by
    unfold phf; rw [hx, h1]; exact phi_lip hA x₁ q q'
  have h7 := nb_wt (fun T => wt_bw (hφ := hφ) (Real.exp_pos _).le (Real.one_le_exp (by positivity)) h5 h6 T) (by positivity) (hB x' h1)
  refine h7.mono (le_of_eq ?_)
  rw [← Real.exp_add]; congr 2; unfold sigS; ring


theorem mix_if {Q L Ω : Type} [Fintype Q] [Fintype L] {cb : L → Q} {U : Finset Q} {f f' : (L → ℝ) → Ω → ℂ} (c : Ω → Prop) [DecidablePred c] (η : L → ℝ) (ω : Ω) :
    VeP.Mix cb U (fun η ω => if c ω then f η ω else f' η ω) η ω = if c ω then VeP.Mix cb U f η ω else VeP.Mix cb U f' η ω := by
  by_cases h : c ω
  · rw [ite_eq_left h]; unfold VeP.Mix
    exact Finset.sum_congr rfl fun U' _ => congrArg _ (ite_eq_left h)
  · rw [ite_eq_right h]; unfold VeP.Mix
    exact Finset.sum_congr rfl fun U' _ => congrArg _ (ite_eq_right h)
theorem mix_sub {Q L Ω : Type} [Fintype Q] [Fintype L] {cb : L → Q} {U : Finset Q} (f f' : (L → ℝ) → Ω → ℂ) (η : L → ℝ) (ω : Ω) :
    VeP.Mix cb U f η ω - VeP.Mix cb U f' η ω = VeP.Mix cb U (fun η ω => f η ω - f' η ω) η ω := by
  unfold VeP.Mix; rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun U' _ => (mul_sub _ _ _).symm

/-- **the side with regions.** -/
structure OffD (P : RPar g) (A : RBase) (K : ℝ) (h : ℕ) (K₁ J : Fam g) (w : Wd M) (s : Sys (Si (side M g.N))) (Y : s.Om → (↥J → Bool) → Yy (side M h)) (S : (↥J → Bool) → Lb (side M h) → ℝ) (ω₀ : s.Om) (hr' : 0 ≤ A.γ / 80) (cH CH ν₀ ε₂ lam : ℝ) : Prop where
  hS : P.ShOK K h K₁ J S
  hSe : ∀ ω k, P.shf h (stK K₁ J k) (Y ω k) w = S k
  hR : ∀ ω k x, x ∉ HO (stK K₁ J k) h → P.p.Rgl h (P.s h) P.c₇ (Y ω k) (bl (n := side M h) x)
  f1 : ∀ k, (P.fmK h (stK K₁ J k) (Y ω₀ k) w (S k)).IsSymm ∧ (∀ y : Lb (side M h) → ℝ, cH * (y ⬝ᵥ y) ≤ y ⬝ᵥ (P.fmK h (stK K₁ J k) (Y ω₀ k) w (S k) *ᵥ y)) ∧ ∀ y : Lb (side M h) → ℝ, y ⬝ᵥ (P.fmK h (stK K₁ J k) (Y ω₀ k) w (S k) *ᵥ y) ≤ CH * (y ⬝ᵥ y)
  f2 : ∀ u u' x, prj g.N (h + 1) x = cbL u →
      (regW2 (h + 1) J (A.γ / 80) hr').swi.NB x (fun k => ((P.fmK h (stK K₁ J fun c => k c) (Y ω₀ fun c => k c) w (S fun c => k c) u u' : ℝ) : ℂ)) (CH * Real.exp (-ν₀ * (dT (cbL u) (cbL u') : ℝ))) ∧
      (sysJ (h + 1) s J (A.γ / 80) hr').NB x (fun ω => ((P.fmK h (stK K₁ J (kapO ω)) (Y (ordO ω) (kapO ω)) w (S (kapO ω)) u u' - P.fmK h (stK K₁ J (kapO ω)) (Y ω₀ (kapO ω)) w (S (kapO ω)) u u' : ℝ) : ℂ))
        (ε₂ * Real.exp (-(6 / 5 * A.γ) * (dT (cbL u) (cbL u') : ℝ)))
  hC2 : ∀ q ω k, VeP.nearQ P h (stK K₁ J k) q → VeP.C2 (VeP.fq P h (stK K₁ J k) (Y ω k) w q)
  hcore : ∀ q (U : Finset (Si (side M (h + 1)))), U.Nonempty → ∀ η : Lb (side M h) → ℝ, (∀ u, |η u| ≤ P.PP h) → ∀ x, prj g.N (h + 1) x = q →
      (sysJ (h + 1) s J (A.γ / 80) hr').NB x (VeP.Mix (VeP.cbh M h) U (fun η ω => ((VeP.Rq P h (stK K₁ J (kapO ω)) (Y (ordO ω) (kapO ω)) w q η : ℝ) : ℂ)) η) (10 * lam ^ U.card * VeP.Eb P A h q U η)

attribute [local implicit_reducible] side

/-- the vertices of both integrands. -/
theorem vert_two {cH CH ν₀ κ₁ ε₀ ε₂ lam lam₀ R : ℝ} (hγ : 0 < A.γ) (HV : VmC κ₁ ε₀ (sigS A.γ) (69 / 100 * A.γ) lam₀) (hh : h < g.N) {r : ℝ} {hr : 0 ≤ r} (hs : AdmSys A.γ h s J r hr) {Y : s.Om → (↥J → Bool) → Yy (side M h)} {S : (↥J → Bool) → Lb (side M h) → ℝ}
    (hreg : VeP.RegP P) {ω₀ : s.Om} {hr' : 0 ≤ A.γ / 80} (D : OffD P A K h K₁ J w s Y S ω₀ hr' cH CH ν₀ ε₂ lam) (hl0 : 0 ≤ lam) (hl1 : 30 * lam ≤ lam₀) (hP2 : 2 ≤ P.P1 h) {x₁ : Si (side M (h + 1))} {Mo : s.Om → Matrix (Lb (side M h)) (Lb (side M h)) ℝ} {Ro : Si (side M (h + 1)) → (Lb (side M h) → ℝ) → s.Om → ℝ}
    (G : Agr P A h K₁ J w s Y S ω₀ hr' Mo Ro x₁ R cH CH ν₀ ε₂ lam) (hφ1 : ∀ x : Si (side M g.N), 1 ≤ phf g.N A.γ R x₁ x) :
    ∃ (V : Finset (Si (side M (h + 1))) → (Lb (side M h) → ℝ) → (s.prod (bw (regW (h + 1) J (A.γ / 80) hr') (phf g.N A.γ R x₁) hφ1).swi).Om → ℂ) (vb : Finset (Si (side M (h + 1))) → ℝ) (len : Finset (Si (side M (h + 1))) → ℕ),
      GOK vb len dT (sigS A.γ) κ₁ (P.PP h) ε₀ ∧ (∀ η ω, V ∅ η ω = 0) ∧ (∀ B ω, ReadsL (labs (VeP.cbh M h) B) fun η => V B η ω) ∧ (∀ B ω, Measurable fun η => V B η ω) ∧
      (∀ B, B.Nonempty → ∃ q ∈ B, ∀ x, prj g.N (h + 1) x = q → ∀ η : Lb (side M h) → ℝ, (s.prod (bw (regW (h + 1) J (A.γ / 80) hr') (phf g.N A.γ R x₁) hφ1).swi).NB x (V B η) (vb B * ∑ u ∈ labs (VeP.cbh M h) B, |η u|)) ∧
      ∀ η : Lb (side M h) → ℝ, (∀ u, |η u| ≤ P.PP h) → ∀ ω, ∑ B, V B η ω = ∑ q, ((if bit ω = true then ((Ro q η (fstO ω) : ℝ) : ℂ) else ((VeP.Rq P h (stK K₁ J fun c => sndO ω (Sum.inl c)) (Y (fstO ω) fun c => sndO ω (Sum.inl c)) w q η : ℝ) : ℂ)) -
        if bit ω = true then ((Ro q 0 (fstO ω) : ℝ) : ℂ) else ((VeP.Rq P h (stK K₁ J fun c => sndO ω (Sum.inl c)) (Y (fstO ω) fun c => sndO ω (Sum.inl c)) w q 0 : ℝ) : ℂ)) := by
  have hPP : P.PP h = 9 / 8 * P.P1 h := rfl
  have hPP0 : 0 < P.PP h := by rw [hPP]; linarith
  have hφ1 : ∀ x : Si (side M g.N), 1 ≤ phf g.N A.γ R x₁ x := fun x => phi_ge hγ.le _ _
  let S₂ : Sys (Si (side M g.N)) := s.prod (bw (regW (h + 1) J (A.γ / 80) hr') (phf g.N A.γ R x₁) hφ1).swi
  let ko : S₂.Om → ↥J → Bool := fun ω => kapO (h := h + 1) (s := s) (J := J) (r := A.γ / 80) (hr := hr') (red ω)
  let oo : S₂.Om → s.Om := fun ω => ordO (h := h + 1) (s := s) (J := J) (r := A.γ / 80) (hr := hr') (red ω)
  let bi : S₂.Om → Bool := fun ω => bit ω
  -- the vertices
  let Rr : Si (side M (h + 1)) → (Lb (side M h) → ℝ) → S₂.Om → ℂ := fun q η ω => if bi ω = true then ((Ro q η (oo ω) : ℝ) : ℂ) else ((VeP.Rq P h (stK K₁ J (ko ω)) (Y (oo ω) (ko ω)) w q η : ℝ) : ℂ)
  have hEb : ∀ q U (η : Lb (side M h) → ℝ), 0 ≤ VeP.Eb P A h q U η := fun q U η => by
    have := VeP.sum_abs_nn (labs (VeP.cbh M h) U) η
    unfold VeP.Eb; positivity
  exact HV (Si (side M g.N)) (Si (side M (h + 1))) (Lb (side M h)) dT (VeP.cbh M h) MiP.cubesT S₂ (prj g.N (h + 1)) (fun q q' F B hB x hx => move2 hγ.le hh hs hr' x₁ hφ1 q q' F B hB x hx)
    (P.PP h) (30 * lam) hPP0 (by positivity) hl1 Rr (fun q φ hφ hb' ω => by
      show Measurable fun η => if bi ω = true then ((Ro q (φ η) (oo ω) : ℝ) : ℂ) else ((VeP.Rq P h (stK K₁ J (ko ω)) (Y (oo ω) (ko ω)) w q (φ η) : ℝ) : ℂ)
      by_cases hb : bi ω = true
      · simp only [ite_eq_left hb]; exact Complex.measurable_ofReal.comp (G.r1 q φ hφ hb' _)
      · simp only [ite_eq_right hb]; exact Complex.measurable_ofReal.comp (VeP.Rq_meas hreg hh _ _ w q hφ)) (fun q U hU η hη x hx => by
      have b1 := D.hcore q U hU η hη x hx
      have b2 := NeP.fst_NB (s' := (regW (h + 1) J (A.γ / 80) hr').swi) (G.r2 q U hU η hη x hx)
      have hE := hEb q U η
      have hlU : 0 ≤ lam ^ U.card := pow_nonneg hl0 _
      have h30 : 30 * lam ^ U.card ≤ (30 * lam) ^ U.card := by
        rw [mul_pow]
        refine mul_le_mul_of_nonneg_right ?_ hlU
        simpa using pow_le_pow_right₀ (show (1 : ℝ) ≤ 30 by norm_num) hU.card_pos
      have hfin : ∀ B, B ≤ 30 * lam ^ U.card * VeP.Eb P A h q U η → B ≤ (30 * lam) ^ U.card * Real.exp (-(69 / 100 * A.γ) * (VeP.nq dT q U : ℝ)) * ((P.PP h)⁻¹ * ∑ u ∈ labs (VeP.cbh M h) U, |η u|) := fun B hB => by
        refine hB.trans ((mul_le_mul_of_nonneg_right h30 hE).trans (le_of_eq ?_))
        unfold VeP.Eb; ring
      have hφx : phf g.N A.γ R x₁ x = phi A.γ R x₁ q := by unfold phf; rw [hx]
      have key : ∀ B', (sysJ (h + 1) s J (A.γ / 80) hr').NB x (fun ω => VeP.Mix (VeP.cbh M h) U (fun η ω => ((Ro q η (ordO ω) : ℝ) : ℂ)) η ω - VeP.Mix (VeP.cbh M h) U (fun η ω => ((VeP.Rq P h (stK K₁ J (kapO ω)) (Y (ordO ω) (kapO ω)) w q η : ℝ) : ℂ)) η ω) B' →
          S₂.NB x (VeP.Mix (VeP.cbh M h) U (Rr q) η) (10 * lam ^ U.card * VeP.Eb P A h q U η + phf g.N A.γ R x₁ x * B') := fun B' hB' => by
        refine (nb_if (hφ := hφ1) b1 hB').congr fun ω => ?_
        refine (mix_if (cb := VeP.cbh M h) (U := U) (f := fun η ω => ((Ro q η (oo ω) : ℝ) : ℂ)) (f' := fun η ω => ((VeP.Rq P h (stK K₁ J (ko ω)) (Y (oo ω) (ko ω)) w q η : ℝ) : ℂ)) (fun ω => bi ω = true) η ω).trans ?_
        by_cases hb : bi ω = true
        · exact (ite_eq_left hb).trans (ite_eq_left hb).symm
        · exact (ite_eq_right hb).trans (ite_eq_right hb).symm
      by_cases hq : (dT q x₁ : ℝ) < R
      · have b3 := key _ ((G.a4 q hq U hU η hη x hx).congr fun ω => by
          rw [mix_sub]; congr 1; funext η ω; push_cast; ring)
        refine b3.mono (hfin _ ?_)
        have hp : 0 < phi A.γ R x₁ q := zero_lt_one.trans_le (phi_ge hγ.le _ _)
        rw [hφx, mul_div_cancel₀ _ hp.ne']
        have : 0 ≤ lam ^ U.card * VeP.Eb P A h q U η := by positivity
        linarith
      · have b3 := key _ (Sys.NB.sub b2 b1)
        refine b3.mono (hfin _ ?_)
        rw [hφx, phi_far (not_lt.1 hq)]
        exact le_of_eq (by ring))

end

end DeP

end

end PaperLean

set_option autoImplicit false
set_option linter.all false

open Finset MeasureTheory Matrix
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

namespace DeP

open NewLeanP5 (cd dT)

attribute [local implicit_reducible] side

section
variable [LamR]
variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {A : RBase} {K cR : ℝ} {h : ℕ} {K₁ J : Fam g} {w : Wd M} {s : Sys (Si (side M g.N))}

/-- the form of the two integrands, as a function of the states and of the comparison switch. -/
theorem hk_two {cH CH ν₀ ε₂ lam R : ℝ} (hCH : 1 ≤ CH) (hγ : 0 < A.γ) (hh : h < g.N) {Y : s.Om → (↥J → Bool) → Yy (side M h)} {S : (↥J → Bool) → Lb (side M h) → ℝ} {ω₀ : s.Om} {hr' : 0 ≤ A.γ / 80} (D : OffD P A K h K₁ J w s Y S ω₀ hr' cH CH ν₀ ε₂ lam)
    {x₁ : Si (side M (h + 1))} {Mo : s.Om → Matrix (Lb (side M h)) (Lb (side M h)) ℝ} {Ro : Si (side M (h + 1)) → (Lb (side M h) → ℝ) → s.Om → ℝ} (G : Agr P A h K₁ J w s Y S ω₀ hr' Mo Ro x₁ R cH CH ν₀ ε₂ lam)
    (hφ2 : ∀ q : Si (side M (h + 1)), 1 ≤ 2 * phf g.N A.γ R x₁ (uq g.N h q)) (u u' : Lb (side M h)) :
    (bw (w2 A.γ h J hr') (fun q => 2 * phf g.N A.γ R x₁ (uq g.N h q)) hφ2).swi.NB (cbL u) (fun κ => (((if κ (Sum.inr ()) = true then Mo ω₀ else P.fmK h (stK K₁ J fun c => κ (Sum.inl c)) (Y ω₀ fun c => κ (Sum.inl c)) w (S fun c => κ (Sum.inl c))) u u' : ℝ) : ℂ))
      (5 * CH * Real.exp (-ν₀ * (dT (cbL u) (cbL u') : ℝ))) := by
  have hx := prj_uq hh (cbL u : Si (side M (h + 1)))
  set E : ℝ := CH * Real.exp (-ν₀ * (dT (cbL u) (cbL u') : ℝ)) with hE
  have hE0 : 0 ≤ E := by rw [hE]; have : 0 ≤ CH := by linarith
                         positivity
  have pt : (SysPt (Si (side M (h + 1)))).Om := fun i => i.elim
  have b1 : (w2 A.γ h J hr').swi.NB (cbL u) (fun k => ((P.fmK h (stK K₁ J fun c => k c) (Y ω₀ fun c => k c) w (S fun c => k c) u u' : ℝ) : ℂ)) E := (D.f2 u u' (uq g.N h (cbL u)) hx).1
  have b2 := NeP.snd_NB (s := SysPt (Si (side M (h + 1)))) b1
  have key : ∀ B', (w2 A.γ h J hr').swi.NB (cbL u) (fun k => ((Mo ω₀ u u' - P.fmK h (stK K₁ J fun c => k c) (Y ω₀ fun c => k c) w (S fun c => k c) u u' : ℝ) : ℂ)) B' →
      (bw (w2 A.γ h J hr') (fun q => 2 * phf g.N A.γ R x₁ (uq g.N h q)) hφ2).swi.NB (cbL u) (fun κ => (((if κ (Sum.inr ()) = true then Mo ω₀ else P.fmK h (stK K₁ J fun c => κ (Sum.inl c)) (Y ω₀ fun c => κ (Sum.inl c)) w (S fun c => κ (Sum.inl c))) u u' : ℝ) : ℂ))
        (E + 2 * phf g.N A.γ R x₁ (uq g.N h (cbL u)) * B') := fun B' hB' => by
    have b3 := NeP.snd_NB (s := SysPt (Si (side M (h + 1)))) hB'
    have b4 := nb_pt (nb_if (hφ := hφ2) (F := fun ω : ((SysPt (Si (side M (h + 1)))).prod (w2 A.γ h J hr').swi).Om => ((P.fmK h (stK K₁ J fun c => sndO ω c) (Y ω₀ fun c => sndO ω c) w (S fun c => sndO ω c) u u' : ℝ) : ℂ)) (G := fun _ => ((Mo ω₀ u u' : ℝ) : ℂ)) b2 (b3.congr fun ω => by push_cast; rfl)) pt
    refine b4.congr fun κ => ?_
    by_cases hb : κ (Sum.inr ()) = true
    · rw [ite_eq_left hb]; exact (ite_eq_left hb).symm
    · rw [ite_eq_right hb]; exact (ite_eq_right hb).symm
  have hφq : phf g.N A.γ R x₁ (uq g.N h (cbL u)) = phi A.γ R x₁ (cbL u) := by unfold phf; rw [hx]
  have hfin : E + 4 * E = 5 * CH * Real.exp (-ν₀ * (dT (cbL u) (cbL u') : ℝ)) := by rw [hE]; ring
  rw [← hfin]
  by_cases hq : (dT (cbL u : Si (side M (h + 1))) x₁ : ℝ) < R
  · refine (key _ (G.a2 u u' hq _ hx)).mono ?_
    have hp : 0 < phi A.γ R x₁ (cbL u) := zero_lt_one.trans_le (phi_ge hγ.le _ _)
    rw [hφq, ← hE, mul_assoc, mul_div_cancel₀ _ hp.ne']; linarith
  · have b5 : (w2 A.γ h J hr').swi.NB (cbL u) (fun _ => ((Mo ω₀ u u' : ℝ) : ℂ)) E := (Sys.NB.const _ _).mono (by rw [Complex.norm_real]; exact G.c2 u u')
    refine (key _ ((b5.sub b1).congr fun ω => by push_cast; rfl)).mono ?_
    rw [hφq, phi_far (not_lt.1 hq)]; linarith

/-- the perturbation of the form. -/
theorem m1_two {cH CH ν₀ ε₀ ε₂ lam R : ℝ} (hγ : 0 < A.γ) (hh : h < g.N) {Y : s.Om → (↥J → Bool) → Yy (side M h)} {S : (↥J → Bool) → Lb (side M h) → ℝ} {ω₀ : s.Om} {hr' : 0 ≤ A.γ / 80} (D : OffD P A K h K₁ J w s Y S ω₀ hr' cH CH ν₀ ε₂ lam) (hε : 0 ≤ ε₂) (hε₀ : 3 * ε₂ ≤ ε₀)
    {x₁ : Si (side M (h + 1))} {Mo : s.Om → Matrix (Lb (side M h)) (Lb (side M h)) ℝ} {Ro : Si (side M (h + 1)) → (Lb (side M h) → ℝ) → s.Om → ℝ} (G : Agr P A h K₁ J w s Y S ω₀ hr' Mo Ro x₁ R cH CH ν₀ ε₂ lam)
    (hφ1 : ∀ x : Si (side M g.N), 1 ≤ phf g.N A.γ R x₁ x) (u u' : Lb (side M h)) (x : Si (side M g.N)) (hx : prj g.N (h + 1) x = cbL u) :
    (s.prod (bw (regW (h + 1) J (A.γ / 80) hr') (phf g.N A.γ R x₁) hφ1).swi).NB x (fun ω => if bit ω = true then ((Mo (fstO ω) u u' - Mo ω₀ u u' : ℝ) : ℂ) else
      ((P.fmK h (stK K₁ J fun c => sndO ω (Sum.inl c)) (Y (fstO ω) fun c => sndO ω (Sum.inl c)) w (S fun c => sndO ω (Sum.inl c)) u u' - P.fmK h (stK K₁ J fun c => sndO ω (Sum.inl c)) (Y ω₀ fun c => sndO ω (Sum.inl c)) w (S fun c => sndO ω (Sum.inl c)) u u' : ℝ) : ℂ))
      (ε₀ * Real.exp (-(6 * sigS A.γ) * (dT (cbL u) (cbL u') : ℝ))) := by
  set E : ℝ := ε₂ * Real.exp (-(6 / 5 * A.γ) * (dT (cbL u) (cbL u') : ℝ)) with hE
  have hE0 : 0 ≤ E := by rw [hE]; positivity
  have hfin : 3 * E ≤ ε₀ * Real.exp (-(6 * sigS A.γ) * (dT (cbL u) (cbL u') : ℝ)) := by
    rw [hE, ← mul_assoc]
    refine mul_le_mul hε₀ (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))) (Real.exp_pos _).le (by linarith)
    unfold sigS; linarith
  have b1 := (D.f2 u u' x hx).2
  have b2 := NeP.fst_NB (s' := (regW (h + 1) J (A.γ / 80) hr').swi) (G.c3 u u' x hx)
  have hφx : phf g.N A.γ R x₁ x = phi A.γ R x₁ (cbL u) := by unfold phf; rw [hx]
  have key : ∀ B', (sysJ (h + 1) s J (A.γ / 80) hr').NB x (fun ω => ((Mo (ordO ω) u u' - Mo ω₀ u u' : ℝ) : ℂ) - ((P.fmK h (stK K₁ J (kapO ω)) (Y (ordO ω) (kapO ω)) w (S (kapO ω)) u u' - P.fmK h (stK K₁ J (kapO ω)) (Y ω₀ (kapO ω)) w (S (kapO ω)) u u' : ℝ) : ℂ)) B' → _ := fun B' hB' => nb_if (hφ := hφ1) b1 hB'
  by_cases hq : (dT (cbL u : Si (side M (h + 1))) x₁ : ℝ) < R
  · refine ((key _ ((G.a3 u u' hq x hx).congr fun ω => by push_cast; ring)).congr fun ω => ?_).mono (le_trans ?_ hfin)
    · by_cases hb : bit ω = true
      · exact (ite_eq_left hb).trans (ite_eq_left hb).symm
      · exact (ite_eq_right hb).trans (ite_eq_right hb).symm
    · have hp : 0 < phi A.γ R x₁ (cbL u) := zero_lt_one.trans_le (phi_ge hγ.le _ _)
      rw [hφx, mul_div_cancel₀ _ hp.ne']; linarith
  · refine ((key _ (Sys.NB.sub b2 b1)).congr fun ω => ?_).mono (le_trans ?_ hfin)
    · by_cases hb : bit ω = true
      · exact (ite_eq_left hb).trans (ite_eq_left hb).symm
      · exact (ite_eq_right hb).trans (ite_eq_right hb).symm
    · rw [hφx, phi_far (not_lt.1 hq)]; linarith


/-- the parameters that a window reads. -/
def Tq (M : ℕ) [NeZero M] {κ : ℕ} {g : Geom M κ} (h : ℕ) (J : Fam g) (s : Sys (Si (side M g.N))) (R : ℝ) (x₁ q : Si (side M (h + 1))) : Finset (s.I ⊕ (↥J ⊕ Unit)) :=
  (univ.filter fun c : ↥J => q ∈ ovW (h + 1) c.1).map (⟨fun c => Sum.inr (Sum.inl c), fun c c' e => Sum.inl_injective (Sum.inr_injective e)⟩ : ↥J ↪ s.I ⊕ (↥J ⊕ Unit)) ∪ if R ≤ (dT q x₁ : ℝ) then {Sum.inr (Sum.inr ())} else ∅

theorem ne1 {I Jt : Type} (c : Jt) : (Sum.inr (Sum.inl c) : I ⊕ (Jt ⊕ Unit)) ≠ Sum.inr (Sum.inr ()) := by simp

theorem wt_Tq (hγ : 0 < A.γ) (hh : h < g.N) (hFJ : IsFam g J) {hr' : 0 ≤ A.γ / 80} {R : ℝ} {x₁ : Si (side M (h + 1))} (hφ1 : ∀ x : Si (side M g.N), 1 ≤ phf g.N A.γ R x₁ x) (q : Si (side M (h + 1))) :
    ((s.comap (uq g.N h)).prod (bw (w80 A.γ h J hr') (fun q => phf g.N A.γ R x₁ (uq g.N h q)) fun q => hφ1 _).swi).wt q (Tq M h J s R x₁ q) = 1 := by
  show s.wt (uq g.N h q) (lft (Tq M h J s R x₁ q)) * ((w80 A.γ h J hr').wt q (lft (rgt (Tq M h J s R x₁ q))) * _) = 1
  have e1 : lft (Tq M h J s R x₁ q) = ∅ := by
    ext i; rw [NeP.mem_lft]
    refine ⟨fun hi => ?_, fun hi => absurd hi (Finset.notMem_empty _)⟩
    unfold Tq at hi
    rcases Finset.mem_union.1 hi with hi | hi
    · obtain ⟨c, _, e⟩ := Finset.mem_map.1 hi; exact absurd e (by simp)
    · split_ifs at hi <;> simp at hi
  have e2 : lft (rgt (Tq M h J s R x₁ q)) = univ.filter fun c : ↥J => q ∈ ovW (h + 1) c.1 := by
    ext i; rw [NeP.mem_lft, NeP.mem_rgt]
    unfold Tq
    constructor
    · intro hi
      rcases Finset.mem_union.1 hi with hi | hi
      · obtain ⟨c, hc, e⟩ := Finset.mem_map.1 hi
        have : c = i := Sum.inl_injective (Sum.inr_injective e)
        rwa [← this]
      · split_ifs at hi <;> simp at hi
    · intro hi; exact Finset.mem_union_left _ (Finset.mem_map.2 ⟨i, hi, rfl⟩)
  rw [e1, e2, s.wt_empty, wt_over hFJ hh hr' q, one_mul, one_mul]
  split_ifs with h1
  · replace h1 := NeP.mem_rgt.1 h1
    unfold Tq at h1
    rcases Finset.mem_union.1 h1 with h1 | h1
    · obtain ⟨c, _, e⟩ := Finset.mem_map.1 h1; exact absurd e (ne1 c)
    · split_ifs at h1 with h2
      · show phf g.N A.γ R x₁ (uq g.N h q) = 1
        unfold phf; rw [prj_uq hh]; exact phi_far h2
      · exact absurd h1 (Finset.notMem_empty _)
  · rfl

set_option maxHeartbeats 1600000 in
/-- **two integrands that agree near `x₁` have nearly the same density at `x₁`.** -/
theorem part_two {cH CH ν₀ κ₁ ε₀ Pm C₀ C' ε₂ lam lam₀ R : ℝ} {n : ℕ} (hcH : cH ≤ 1) (hCH : 1 ≤ CH) (hγ : 0 < A.γ) (HS : StpC cH (5 * CH) ν₀ (sigS A.γ) κ₁ ε₀ Pm C₀ 5 n) (HV : VmC κ₁ ε₀ (sigS A.γ) (69 / 100 * A.γ) lam₀)
    (hK : 1 ≤ K) (hP : P.Good A K cR 1) (hh : h < g.N) (hF : IsFam g (K₁ ∪ J)) {r : ℝ} {hr : 0 ≤ r} (hs : AdmSys A.γ h s J r hr) {Y : s.Om → (↥J → Bool) → Yy (side M h)} {S : (↥J → Bool) → Lb (side M h) → ℝ}
    (hreg : VeP.RegP P) {ω₀ : s.Om} {hr' : 0 ≤ A.γ / 80} (D : OffD P A K h K₁ J w s Y S ω₀ hr' cH CH ν₀ ε₂ lam) (hε : 0 ≤ ε₂) (hε₀ : 3 * ε₂ ≤ ε₀) (hε0 : 0 < ε₀)
    (hl0 : 0 ≤ lam) (hl1 : 30 * lam ≤ lam₀) (hr'' : 0 ≤ A.γ / 20) (hC' : 1 ≤ C') (hsum : ∀ x : Si (side M g.N), ∑ S : Finset ↥J, (2 * (n : ℝ)) ^ S.card * (regW h J (A.γ / 20) hr'').wt x S / (regW (h + 1) J (A.γ / 80) hr').wt x S ≤ C')
    (hP1 : 2 * Pm ≤ P.P1 h) (hP2 : 2 ≤ P.P1 h) {x₁ : Si (side M (h + 1))} {Mo : s.Om → Matrix (Lb (side M h)) (Lb (side M h)) ℝ} {Ro : Si (side M (h + 1)) → (Lb (side M h) → ℝ) → s.Om → ℝ}
    (G : Agr P A h K₁ J w s Y S ω₀ hr' Mo Ro x₁ R cH CH ν₀ ε₂ lam) (Io : (Lb (side M h) → ℝ) → s.Om → ℝ)
    (io : ∀ η ω, (∀ u, |η u| ≤ P.PP h) → Io η ω = (∏ q, P.wn h q η) * Real.exp (-(1 / 2 * (η ⬝ᵥ (Mo ω *ᵥ η)) + ∑ q, (Ro q η ω - Ro q 0 ω)))) (io' : ∀ η ω, (∏ q, P.wn h q η) = 0 → Io η ω = 0) :
    (sysJ h s J (A.γ / 20) hr'').NB (uq g.N h x₁) (fun ω => ((P.dnS h (P.Fh (h + 1)) (stK K₁ J (kapO ω)) (Y (ordO ω) (kapO ω)) w x₁ - (densF (VeP.cbh M h) (fun η => ((Io η (ordO ω) : ℝ) : ℂ)) x₁).re : ℝ) : ℂ)) (2 * (C₀ * (C' * (1 + 2 * n))) / phi A.γ R x₁ x₁) := by
  have hFJ : IsFam g J := VeP.fam_sub hF Finset.subset_union_right
  have h1e : P.P1 h = K ^ 2 * P.pk (h + 1) := hP.P1_eq h
  have hSl : ∀ k u, |S k u| ≤ P.P1 h / 8 := fun k u => by rw [h1e]; exact D.hS.le k u
  have hP10 : 0 ≤ P.P1 h := by linarith
  have hPP : P.PP h = 9 / 8 * P.P1 h := rfl
  have hφ1 : ∀ x : Si (side M g.N), 1 ≤ phf g.N A.γ R x₁ x := fun x => phi_ge hγ.le _ _
  have hφq : ∀ q : Si (side M (h + 1)), phf g.N A.γ R x₁ (uq g.N h q) = phi A.γ R x₁ q := fun q => by unfold phf; rw [prj_uq hh]
  have hφ2 : ∀ q : Si (side M (h + 1)), 1 ≤ 2 * phf g.N A.γ R x₁ (uq g.N h q) := fun q => by linarith [hφ1 (uq g.N h q)]
  obtain ⟨V, vb, len, v1, v2, v3, v4, v5, v6⟩ := vert_two hγ HV hh hs hreg D hl0 hl1 hP2 G hφ1
  let sJ : Sys (Si (side M (h + 1))) := (s.comap (uq g.N h)).prod (bw (w80 A.γ h J hr') (fun q => phf g.N A.γ R x₁ (uq g.N h q)) fun q => hφ1 _).swi
  let ko : sJ.Om → ↥J → Bool := fun ω c => ω (Sum.inr (Sum.inl c))
  let oo : sJ.Om → s.Om := fun ω i => ω (Sum.inl i)
  let bi : sJ.Om → Bool := fun ω => ω (Sum.inr (Sum.inr ()))
  have wn0 : ∀ k : ↥J → Bool, ∀ q η, P.wn h q η = wv P h K₁ J (fun _ _ => 0) q k η := fun k q η => by
    unfold wv; split_ifs
    · rfl
    · exact LaP.wn_rd P q fun u _ => (zero_add _).symm
  have hS0 : ∀ (k : ↥J → Bool) (u : Lb (side M h)), |(fun (_ : ↥J → Bool) (_ : Lb (side M h)) => (0 : ℝ)) k u| ≤ P.P1 h / 8 := fun k u => by simp; linarith
  have hnear : ∀ q : Si (side M (h + 1)), (dT q x₁ : ℝ) < R → ∀ k η, wv P h K₁ J S q k η = P.wn h q η := fun q hq k η => by
    obtain ⟨a2, a3⟩ := G.a1 q hq
    unfold wv; rw [ite_eq_right (a2 k)]
    exact LaP.wn_rd P q fun u hu => by rw [a3 k u hu, zero_add]
  let Xx : Si (side M (h + 1)) → (Lb (side M h) → ℝ) → sJ.Om → ℝ := fun q y ω => if bi ω = true then P.wn h q y else wv P h K₁ J S q (ko ω) y
  have hXc : ∀ q (y : Lb (side M h) → ℝ) ω, ∃ S' : (↥J → Bool) → Lb (side M h) → ℝ, (∀ k u, |S' k u| ≤ P.P1 h / 8) ∧ ∀ y, Xx q y ω = wv P h K₁ J S' q (ko ω) y := fun q y ω => by
    by_cases hb : bi ω = true
    · exact ⟨_, hS0, fun y => (ite_eq_left hb).trans (wn0 (ko ω) q y)⟩
    · exact ⟨S, hSl, fun y => ite_eq_right hb⟩
  let I : (Lb (side M h) → ℝ) → sJ.Om → ℂ := fun η ω => if bi ω = true then ((Io η (oo ω) : ℝ) : ℂ) else ((P.wgS h (P.Fh (h + 1)) (stK K₁ J (ko ω)) (Y (oo ω) (ko ω)) w η : ℝ) : ℂ)
  have hlip : sJ.Lip dT 1 (sigS A.γ) := by
    have h1 := lip_bw (s := s.comap (uq g.N h)) (w := w80 A.γ h J hr') (φ := fun q => phf g.N A.γ R x₁ (uq g.N h q)) (hφ := fun q => hφ1 _) (lip_uq hh (γ := 77 / 400 * A.γ) (by positivity) (sysH2 hγ.le hh hs hr')) (δ := A.γ / 200) (fun q q' => by simp only [hφq]; exact phi_lip hγ.le x₁ q q') (by positivity)
    have e : 77 / 400 * A.γ + A.γ / 200 = sigS A.γ := by unfold sigS; ring
    rw [e] at h1; exact h1
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hread : ∀ q (y : Lb (side M h) → ℝ) (ω ω' : sJ.Om), (∀ i ∈ Tq M h J s R x₁ q, ω i = ω' i) → Xx q y ω = Xx q y ω' := fun q y ω ω' e => by
    have e1 : wv P h K₁ J S q (ko ω) y = wv P h K₁ J S q (ko ω') y := wv_dep hK hP hh hF D.hS q y _ _ fun c hc => e (Sum.inr (Sum.inl c)) (Finset.mem_union_left _ (Finset.mem_map.2 ⟨c, hc, rfl⟩))
    show (if bi ω = true then _ else _) = if bi ω' = true then _ else _
    by_cases hq : (dT q x₁ : ℝ) < R
    · rw [hnear q hq, hnear q hq]; split_ifs <;> rfl
    · have e2 : bi ω = bi ω' := e (Sum.inr (Sum.inr ())) (Finset.mem_union_right _ (by rw [ite_eq_left (not_lt.1 hq)]; exact Finset.mem_singleton_self _))
      rw [e1, e2]
  obtain ⟨-, -, r3⟩ := step_fun (Q := Si (side M (h + 1))) (L := Lb (side M h)) (Jt := ↥J ⊕ Unit) hcH (by linarith) HS (d := dT) (cb := VeP.cbh M h) MiP.cubesT (fun q => ⟨(le_of_eq (by congr!)).trans (hcb5 q).1, (hcb5 q).2⟩) (s := s.comap (uq g.N h))
    (w := bw (w80 A.γ h J hr') (fun q => phf g.N A.γ R x₁ (uq g.N h q)) fun q => hφ1 _) (w' := bw (w20 A.γ h J hr'') (fun q => phf g.N A.γ R x₁ (uq g.N h q)) fun q => hφ1 _) (w₂ := bw (w2 A.γ h J hr') (fun q => 2 * phf g.N A.γ R x₁ (uq g.N h q)) hφ2)
    hlip (C' := C' * (1 + 2 * n)) (by nlinarith) (fun q => sum_bw (by positivity) (hsum (uq g.N h q))) (P₀ := P.P1 h / 2) (P := P.PP h) (by linarith) (by rw [hPP]; linarith) (ε := ε₀) hε0.le le_rfl
    (fun κ => if κ (Sum.inr ()) = true then Mo ω₀ else P.fmK h (stK K₁ J fun c => κ (Sum.inl c)) (Y ω₀ fun c => κ (Sum.inl c)) w (S fun c => κ (Sum.inl c)))
    (fun κ => by split_ifs; exacts [G.c1.1, (D.f1 _).1]) (fun κ => by split_ifs; exacts [G.c1.2.1, (D.f1 _).2.1])
    (fun κ => by
      have h5 : ∀ (H : Matrix (Lb (side M h)) (Lb (side M h)) ℝ), (∀ y : Lb (side M h) → ℝ, y ⬝ᵥ (H *ᵥ y) ≤ CH * (y ⬝ᵥ y)) → ∀ y : Lb (side M h) → ℝ, y ⬝ᵥ (H *ᵥ y) ≤ 5 * CH * (y ⬝ᵥ y) := fun H hH y => by
        have h6 : 0 ≤ y ⬝ᵥ y := Finset.sum_nonneg fun i _ => mul_self_nonneg _
        have h7 := mul_nonneg (show 0 ≤ CH by linarith) h6
        linarith [hH y]
      split_ifs; exacts [h5 _ G.c1.2.2, h5 _ (D.f1 _).2.2])
    (fun q T => bw_le (fun q T => w2_le hr' q T) hφ2 q T) (fun u u' => (hk_two hCH hγ hh D G hφ2 u u').congr fun κ => by
      by_cases hb : κ (Sum.inr ()) = true
      · exact congrArg (fun H : Matrix (Lb (side M h)) (Lb (side M h)) ℝ => ((H u u' : ℝ) : ℂ)) ((ite_eq_left hb).trans (ite_eq_left hb).symm)
      · exact congrArg (fun H : Matrix (Lb (side M h)) (Lb (side M h)) ℝ => ((H u u' : ℝ) : ℂ)) ((ite_eq_right hb).trans (ite_eq_right hb).symm))
    (fun u u' ω => if bi ω = true then ((Mo (oo ω) u u' - Mo ω₀ u u' : ℝ) : ℂ) else ((P.fmK h (stK K₁ J (ko ω)) (Y (oo ω) (ko ω)) w (S (ko ω)) u u' - P.fmK h (stK K₁ J (ko ω)) (Y ω₀ (ko ω)) w (S (ko ω)) u u' : ℝ) : ℂ))
    (fun u u' => m1_two hγ hh D hε hε₀ G hφ1 u u' (uq g.N h (cbL u)) (prj_uq hh _))
    V vb len v1 v2 v3 v4 (fun B hB => by
      obtain ⟨q, hq, h2⟩ := v5 B hB
      exact ⟨q, hq, fun y hy => h2 (uq g.N h q) (prj_uq hh q) y⟩)
    Xx (Tq M h J s R x₁) (pairO ω₀ fun _ => false) hread (fun q ω => by
      obtain ⟨S', _, h2⟩ := hXc q 0 ω; simp only [h2]; exact wv_loc S' q (ko ω)) (fun q ω => by
      obtain ⟨S', _, h2⟩ := hXc q 0 ω; simp only [h2]; exact wv_meas S' q (ko ω)) (fun q y ω hy => by
      obtain ⟨S', h1, h2⟩ := hXc q 0 ω; rw [h2]; exact wv_one hP10 h1 q (ko ω) y hy) (fun q y ω hy => by
      obtain ⟨S', h1, h2⟩ := hXc q 0 ω; rw [h2]; exact wv_zero hP10 h1 q (ko ω) y hy) (fun q y ω => by
      obtain ⟨S', _, h2⟩ := hXc q 0 ω; rw [h2]; exact wv_01 S' q (ko ω) y) (fun q => by
      rw [wt_Tq hγ hh hFJ hφ1 q]
      have := Real.add_one_le_exp (P.P1 h / 2)
      linarith) I (fun y ω => by
      have hz : (∏ q, Xx q y ω) = 0 ∨ ∀ u, |y u| ≤ P.PP h := by
        by_contra hc
        obtain ⟨h1, h2⟩ := not_or.1 hc
        refine h2 fun u => ?_
        by_contra h3
        obtain ⟨S', h4, h5⟩ := hXc (cbL u) y ω
        exact h1 (Finset.prod_eq_zero (Finset.mem_univ (cbL u : Si (side M (h + 1)))) ((h5 y).trans (wv_zero hP10 h4 _ (ko ω) y ⟨u, mem_labs.2 rfl, not_le.1 h3⟩)))
      by_cases hb : bi ω = true
      · have e1 : ∀ q y, Xx q y ω = P.wn h q y := fun q y => ite_eq_left hb
        have e2 : I y ω = ((Io y (oo ω) : ℝ) : ℂ) := ite_eq_left hb
        rw [e2]
        simp only [e1] at hz ⊢
        rcases hz with hz | hy
        · rw [io' y (oo ω) hz, hz]; simp
        · rw [io y (oo ω) hy, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg, v6 y hy ω]
          congr 1
          refine congrArg (fun z => Complex.exp (-z)) ?_
          rw [Complex.ofReal_add]
          congr 1
          · exact (qf_sum _ _ (Mo (oo ω)) (fun u u' => by
              have e3 : swiV (bw (w80 A.γ h J hr') (fun q => phf g.N A.γ R x₁ (uq g.N h q)) fun q => hφ1 _) ω (Sum.inr ()) = true := hb
              rw [ite_eq_left e3, ite_eq_left hb, ← Complex.ofReal_add, add_sub_cancel]) y).symm
          · rw [Complex.ofReal_sum]
            refine Finset.sum_congr rfl fun q _ => ?_
            rw [Complex.ofReal_sub]
            exact (congrArg₂ _ (ite_eq_left hb) (ite_eq_left hb)).symm
      · have e1 : ∀ q y, Xx q y ω = wv P h K₁ J S q (ko ω) y := fun q y => ite_eq_right hb
        have e2 : I y ω = ((P.wgS h (P.Fh (h + 1)) (stK K₁ J (ko ω)) (Y (oo ω) (ko ω)) w y : ℝ) : ℂ) := ite_eq_right hb
        rw [e2, wgS_wv hh S (oo ω) (ko ω) (D.hSe _ _) (D.hR _ _) y, VeP.Rq_sum (fun q hq => D.hC2 q (oo ω) (ko ω) hq) y, D.hSe]
        simp only [e1] at hz ⊢
        rcases hz with hz | hy
        · rw [hz]; simp
        · rw [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg, v6 y hy ω]
          congr 1
          refine congrArg (fun z => Complex.exp (-z)) ?_
          rw [Complex.ofReal_add]
          congr 1
          · exact (qf_sum _ _ (P.fmK h (stK K₁ J (ko ω)) (Y (oo ω) (ko ω)) w (S (ko ω))) (fun u u' => by
              have e3 : ¬ swiV (bw (w80 A.γ h J hr') (fun q => phf g.N A.γ R x₁ (uq g.N h q)) fun q => hφ1 _) ω (Sum.inr ()) = true := hb
              rw [ite_eq_right e3, ite_eq_right hb]
              show ((P.fmK h (stK K₁ J (ko ω)) (Y ω₀ (ko ω)) w (S (ko ω)) u u' : ℝ) : ℂ) + ((_ - _ : ℝ) : ℂ) = _
              rw [← Complex.ofReal_add, add_sub_cancel]) y).symm
          · rw [Complex.ofReal_sum]
            refine Finset.sum_congr rfl fun q _ => ?_
            rw [Complex.ofReal_sub]
            exact (congrArg₂ _ (ite_eq_right hb) (ite_eq_right hb)).symm)
  have r4 := nb_diff (r3 x₁)
  have r5 := (TyR.NB_re r4).mono (show _ ≤ 2 * (C₀ * (C' * (1 + 2 * n))) / phi A.γ R x₁ x₁ from le_of_eq (by rw [hφq]))
  refine Sys.NB.congr (s := (s.comap (uq g.N h)).prod (w20 A.γ h J hr'').swi) (q := x₁) r5 fun ω => ?_
  rw [Complex.sub_re]
  rfl

end

end DeP

end

end PaperLean


set_option autoImplicit false
set_option linter.all false

open Finset MeasureTheory Matrix
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

variable {M κ : ℕ} [NeZero M] {g : Geom M κ}

/-- **a hole-free reference around the coarse site `q₀`** for the state without the regions of `J`. -/
structure RPar.RefH [LamR] (P : RPar g) (K cR : ℝ) (h : ℕ) (J : Fam g) (s : Sys (Si (side M g.N))) (Y : s.Om → (↥J → Bool) → Yy (side M h)) (lam : Si (side M h) → ℝ) (F : s.Om → FF M g.N) (q₀ : Si (side M h)) : Prop where
  bd : FBd g.N h s F cR
  cu : ∀ ω (p : Pl (side M g.N)), NewLeanP5.dT (prj g.N h p.1) q₀ ≤ P.rh h / 2 → ‖cur (F ω).α p‖ ≤ P.Omg K h * (1 / 25 : ℝ) ^ (g.N - h)
  rf : ∀ ω, P.IsRef h (F ω) (Y ω fun _ => false) lam q₀ (P.rh h)

/-- the phases by which the labels of the step differ from the labels of the reference. -/
def RPar.phR (P : RPar g) (h : ℕ) (lam : Si (side M h) → ℝ) (F : FF M g.N) (x : Si (side M (h + 1))) : Circle := Circle.exp (-(lam (bl (n := side M h) x) + (phs g.N h F.α x).re))

/-- the radius of the comparison. -/
def RPar.Rb [LamR] (P : RPar g) (A : RBase) (K : ℝ) (h : ℕ) : ℝ := K * P.LL (h + 1) + 100 / A.γ * P.LL (h + 1)

/-- **OPEN 1.** The hole-free integrand around the reference, in the labels of the step, has data of the class, and near `x₁` they agree with the data of the step with regions. (`κ₁` is the small number `lam` of the vertices, `ε` the size of the perturbation of the form.) -/
def NearHol [LamR] : Prop := RPre fun cH CH ν₀ lm ε₂ _ A K cR => fun {M _} _ {g} P => ∀ h, h < g.N → P.RegInd A K cR (h + 1) → ∀ (K₁ J : Fam g) (w : Wd M) (s : Sys (Si (side M g.N))) (r : ℝ) (hr : 0 ≤ r) (Y : s.Om → (↥J → Bool) → Yy (side M h)),
  IsFam g (K₁ ∪ J) → Disjoint K₁ J → AdmSys A.γ h s J r hr → P.Adm K cR 1 h s K₁ J w Y → ∀ (x₁ : Si (side M (h + 1))), (∀ c ∈ J, x₁ ∉ ovW (h + 1) c) → (∀ z ∈ RR K₁ h, P.rh h ≤ NewLeanP5.dT (bl (n := side M h) x₁) z) →
    ∀ (lam : Si (side M h) → ℝ) (F : s.Om → FF M g.N), P.RefH K cR h J s Y lam F (bl (n := side M h) x₁) → ∀ (ω₀ : s.Om) (hr' : 0 ≤ A.γ / 80),
      ∃ (Mo : s.Om → Matrix (Lb (side M h)) (Lb (side M h)) ℝ) (Ro : Si (side M (h + 1)) → (Lb (side M h) → ℝ) → s.Om → ℝ) (Io : (Lb (side M h) → ℝ) → s.Om → ℝ),
        DeP.Agr P A h K₁ J w s Y (fun k => P.shf h (stK K₁ J k) (Y ω₀ k) w) ω₀ hr' Mo Ro x₁ (P.Rb A K h) cH CH ν₀ ε₂ lm ∧
        (∀ η ω, (∀ u, |η u| ≤ P.PP h) → Io η ω = (∏ q, P.wn h q η) * Real.exp (-(1 / 2 * (η ⬝ᵥ (Mo ω *ᵥ η)) + ∑ q, (Ro q η ω - Ro q 0 ω)))) ∧ (∀ η ω, (∏ q, P.wn h q η) = 0 → Io η ω = 0) ∧
        ∀ η ω, ((Io η ω : ℝ) : ℂ) = P.p.wgF h (P.p.WW P.μ₀ (h + 1)) (F ω) (LaP.Ro (n := side M h) (P.phR h lam (F ω)) η)

/-- **OPEN 2.** The hole-free densities at the reference and at the critical configuration of the folded data. -/
def DensFold [LamR] : Prop := RPre fun _ _ _ _ _ Cd A K cR => fun {M _} _ {g} P => ∀ h, h < g.N → ∀ (K₁ J : Fam g) (w : Wd M) (s : Sys (Si (side M g.N))) (r : ℝ) (hr : 0 ≤ r) (Y : s.Om → (↥J → Bool) → Yy (side M h)),
  IsFam g (K₁ ∪ J) → Disjoint K₁ J → AdmSys A.γ h s J r hr → P.Adm K cR 1 h s K₁ J w Y → ∀ (x₁ : Si (side M (h + 1))), (∀ c ∈ J, x₁ ∉ ovW (h + 1) c) → (∀ z ∈ RR K₁ h, P.rh h ≤ NewLeanP5.dT (bl (n := side M h) x₁) z) →
    ∀ (lam : Si (side M h) → ℝ) (F : s.Om → FF M g.N), P.RefH K cR h J s Y lam F (bl (n := side M h) x₁) → ∀ x, prj g.N (h + 1) x = x₁ →
      s.NB x (fun ω => densF (cbL (n := side M h)) (P.p.wgF h (P.p.WW P.μ₀ (h + 1)) (F ω)) x₁ - densF (cbL (n := side M h)) (P.p.wgF h (P.p.WW P.μ₀ (h + 1)) (P.cLh h (Y ω fun _ => false) (bl (n := side M h) x₁))) x₁)
        (Cd * (Real.exp (-(A.γ / 200) * (K * P.LL (h + 1))) * Real.sqrt (P.p.ek h)))

namespace DeP

open NewLeanP5 (cd dT)

section
variable [LamR]
variable {P : RPar g} {A : RBase} {K cR Cc : ℝ} {h : ℕ} {K₁ J : Fam g} {w : Wd M} {s : Sys (Si (side M g.N))}

/-- the reference exists. -/
theorem refH_ex (hK : 1 ≤ K) (hP : P.Good A K cR 1) (hh : h < g.N) (hF : IsFam g (K₁ ∪ J)) {Y : s.Om → (↥J → Bool) → Yy (side M h)} (hY : P.Adm K cR 1 h s K₁ J w Y) {x₁ : Si (side M (h + 1))}
    (hx : ∀ z ∈ RR K₁ h, P.rh h ≤ dT (bl (n := side M h) x₁) z) : ∃ (lam : Si (side M h) → ℝ) (F : s.Om → FF M g.N), P.RefH K cR h J s Y lam F (bl (n := side M h) x₁) := by
  have hrh1 : ∀ i, 25 ≤ P.rh i := fun i => by
    have h1 : 25 ≤ P.rh 1 := GeP.rh_ge hK hP le_rfl (by omega)
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · rw [hP.rh_zero.1]; exact h1
    · exact h1.trans (monotone_nat_of_le_succ hP.rh_mono hi)
  have hG := (geoDist M κ g P.rh hP.pav hP.rh_mono hrh1 K₁ (VeP.fam_sub hF Finset.subset_union_left) h hh).2.2.2.2.1
  have hq : bl (n := side M h) x₁ ∉ RR K₁ h := fun h1 => by
    have h2 := hx _ h1
    rw [MiP.dT_self] at h2
    have := hrh1 h; omega
  have hd : dpS K₁ h = deepS K₁ h := by
    cases h with
    | zero => exact if_pos hh
    | succ h => exact if_pos hh
  obtain ⟨lam, F, b1, b2, b3⟩ := hY.A3 (fun _ => false) (bl (n := side M h) x₁) fun x hx1 => by
    rw [TyR.stK_off, hd]
    intro h1
    have h2 := hG _ hq x h1
    rw [MiP.dT_comm] at h2; omega
  exact ⟨lam, F, by simpa using b1, fun ω p hp => by simpa using b2 ω p hp, b3⟩

/-- near the site nothing depends on the states of the regions in `J`. -/
theorem state_ball (hK : 1 ≤ K) (hP : P.Good A K cR 1) (hh : h < g.N) {Y : s.Om → (↥J → Bool) → Yy (side M h)} (hY : P.Adm K cR 1 h s K₁ J w Y) {x₁ : Si (side M (h + 1))} (hx : ∀ c ∈ J, x₁ ∉ ovW (h + 1) c)
    (ω : s.Om) (k k' : ↥J → Bool) {y : Si (side M h)} (hy : dT y (bl (n := side M h) x₁) ≤ P.rh h) : agr (Y ω k) (Y ω k') y := by
  have h1 := TyR.sw_const (fun k => ((Y ω k).1 y, fun μ => (Y ω k).2 (y, μ))) (fun k k' c hc => by
    obtain ⟨e1, e2⟩ := hY.A1 ω k k' c hc y fun z hz => TyR.geo1d hK hP hh.le (q := bl (n := side M h) x₁) (fun h2 => hx c.1 c.2 (VeP.mem_ovW.2 (show up M (h + 1) x₁ ∈ _ from (VeP.mem_ovW (h := h) (x := bl (n := side M h) x₁)).1 h2))) hy hz
    exact Prod.ext e1 (funext e2)) k k'
  exact ⟨congrArg Prod.fst h1, fun μ => congrFun (congrArg Prod.snd h1) μ⟩

theorem cLh_state (hK : 1 ≤ K) (hP : P.Good A K cR 1) (hh : h < g.N) {Y : s.Om → (↥J → Bool) → Yy (side M h)} (hY : P.Adm K cR 1 h s K₁ J w Y) {x₁ : Si (side M (h + 1))} (hx : ∀ c ∈ J, x₁ ∉ ovW (h + 1) c)
    (ω : s.Om) (k k' : ↥J → Bool) : P.cLh h (Y ω k) (bl (n := side M h) x₁) = P.cLh h (Y ω k') (bl (n := side M h) x₁) := by
  have h1 : 25 ≤ P.rh h := by
    have h1 : 25 ≤ P.rh 1 := GeP.rh_ge hK hP le_rfl (by omega)
    rcases Nat.eq_zero_or_pos h with rfl | hi
    · rw [hP.rh_zero.1]; exact h1
    · exact h1.trans (monotone_nat_of_le_succ hP.rh_mono hi)
  have h2 := (hP.side_le h hh.le).2
  have h3 := fun y (hy : dT y (bl (n := side M h) x₁) ≤ P.rh h / 4) => state_ball hK hP hh hY hx ω k k' (hy.trans (Nat.div_le_self _ _))
  obtain ⟨e1, e2⟩ := CeP.D_loc P.p (s := P.rh h / 4) (by omega) (by omega) (y := Y ω k) (y' := Y ω k') (y₀ := bl (n := side M h) x₁) (fun x hx => (h3 x hx).1) fun b hb _ => (h3 b.1 hb).2 b.2
  show solv _ _ _ _ _ _ _ = solv _ _ _ _ _ _ _
  rw [e1, e2]

/-- the density of the hole-free integrand does not depend on the rotation of the labels. -/
theorem dens_rot (Θ : Si (side M (h + 1)) → Circle) (f f' : (Lb (side M h) → ℝ) → ℂ) (e : ∀ η, f η = f' (LaP.Ro (n := side M h) Θ η)) (q : Si (side M (h + 1))) : densF (VeP.cbh M h) f q = densF (cbL (n := side M h)) f' q := by
  have h1 := OnS.densF_iso (cb := cbL (n := side M h)) (cb' := cbL (n := side M h)) (q := q) (q' := q) (LaP.Ro (n := side M h) Θ) (fun y => LaP.ro_sq Θ y) (fun y => LaP.ro_filt Θ (fun x => x = q) y) rfl (w := f) (w' := f') fun y => (e y).symm
  exact h1.symm

/-- the classes may be enlarged. -/
theorem OffD.mono {cH CH ν₀ cH' CH' ν₀' ε₂ lam : ℝ} {Y : s.Om → (↥J → Bool) → Yy (side M h)} {S : (↥J → Bool) → Lb (side M h) → ℝ} {ω₀ : s.Om} {hr' : 0 ≤ A.γ / 80} (D : OffD P A K h K₁ J w s Y S ω₀ hr' cH CH ν₀ ε₂ lam) (h1 : cH' ≤ cH) (h2 : CH ≤ CH') (h3 : ν₀' ≤ ν₀)
    (hCH : 0 ≤ CH) : OffD P A K h K₁ J w s Y S ω₀ hr' cH' CH' ν₀' ε₂ lam := by
  have hyy : ∀ y : Lb (side M h) → ℝ, 0 ≤ y ⬝ᵥ y := fun y => Finset.sum_nonneg fun i _ => mul_self_nonneg _
  refine { D with f1 := fun k => ⟨(D.f1 k).1, fun y => (mul_le_mul_of_nonneg_right h1 (hyy y)).trans ((D.f1 k).2.1 y), fun y => ((D.f1 k).2.2 y).trans (mul_le_mul_of_nonneg_right h2 (hyy y))⟩, f2 := fun u u' x hx => ⟨(D.f2 u u' x hx).1.mono ?_, (D.f2 u u' x hx).2⟩ }
  exact mul_le_mul h2 (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))) (Real.exp_pos _).le (hCH.trans h2)

theorem Agr.mono {cH CH ν₀ cH' CH' ν₀' ε₂ lam R : ℝ} {Y : s.Om → (↥J → Bool) → Yy (side M h)} {S : (↥J → Bool) → Lb (side M h) → ℝ} {ω₀ : s.Om} {hr' : 0 ≤ A.γ / 80} {Mo : s.Om → Matrix (Lb (side M h)) (Lb (side M h)) ℝ} {Ro : Si (side M (h + 1)) → (Lb (side M h) → ℝ) → s.Om → ℝ} {x₁ : Si (side M (h + 1))}
    (G : Agr P A h K₁ J w s Y S ω₀ hr' Mo Ro x₁ R cH CH ν₀ ε₂ lam) (h1 : cH' ≤ cH) (h2 : CH ≤ CH') (h3 : ν₀' ≤ ν₀) (hCH : 0 ≤ CH) (hγ : 0 ≤ A.γ) : Agr P A h K₁ J w s Y S ω₀ hr' Mo Ro x₁ R cH' CH' ν₀' ε₂ lam := by
  have hyy : ∀ y : Lb (side M h) → ℝ, 0 ≤ y ⬝ᵥ y := fun y => Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hE : ∀ u u' : Lb (side M h), CH * Real.exp (-ν₀ * (dT (cbL u) (cbL u') : ℝ)) ≤ CH' * Real.exp (-ν₀' * (dT (cbL u) (cbL u') : ℝ)) := fun u u' =>
    mul_le_mul h2 (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))) (Real.exp_pos _).le (hCH.trans h2)
  exact { G with
    c1 := ⟨G.c1.1, fun y => (mul_le_mul_of_nonneg_right h1 (hyy y)).trans (G.c1.2.1 y), fun y => (G.c1.2.2 y).trans (mul_le_mul_of_nonneg_right h2 (hyy y))⟩
    c2 := fun u u' => (G.c2 u u').trans (hE u u')
    a2 := fun u u' hu x hx => (G.a2 u u' hu x hx).mono (div_le_div_of_nonneg_right (hE u u') (zero_le_one.trans (phi_ge hγ _ _))) }
end

end DeP

namespace DeP

open NewLeanP5 (cd dT)

variable [LamR]
variable {P : RPar g} {A : RBase} {K cR : ℝ} {h : ℕ} {K₁ J : Fam g} {w : Wd M} {s : Sys (Si (side M g.N))}

theorem phi_self (hγ : 0 < A.γ) (hK : 1 ≤ K) (hP : P.Good A K cR 1) (hh : h < g.N) (x₁ : Si (side M (h + 1))) (C : ℝ) :
    C / phi A.γ (P.Rb A K h) x₁ x₁ = C * (Real.exp (-(A.γ / 200) * (K * P.LL (h + 1))) * Real.sqrt (P.p.ek h)) := by
  have hLL : 1 ≤ P.LL (h + 1) := GeP.LL_ge hP hh
  have hexp : P.p.ek h = Real.exp (-P.LL (h + 1)) := TyR.eh_exp hP (h + 1)
  have hsq : Real.sqrt (P.p.ek h) = Real.exp (-(P.LL (h + 1) / 2)) := by
    rw [hexp, show -P.LL (h + 1) = -(P.LL (h + 1) / 2) + -(P.LL (h + 1) / 2) by ring, Real.exp_add, Real.sqrt_mul_self (Real.exp_pos _).le]
  have hR0 : 0 ≤ P.Rb A K h := by unfold RPar.Rb; positivity
  unfold phi
  rw [MiP.dT_self, Nat.cast_zero, sub_zero, max_eq_right hR0, hsq, ← Real.exp_add, div_eq_mul_inv, ← Real.exp_neg]
  congr 2
  unfold RPar.Rb
  field_simp
  ring

/-- **the second claim at one step**, from the hole-free side. -/
theorem second {cH CH ν₀ κ₁ ε₀ Pm C₀ C' ε₂ lam lam₀ Cd₂ : ℝ} {n : ℕ} (hcH : cH ≤ 1) (hCH : 1 ≤ CH) (hγ : 0 < A.γ) (hγ1 : A.γ ≤ 1) (HS : StpC cH (5 * CH) ν₀ (sigS A.γ) κ₁ ε₀ Pm C₀ 5 n) (HV : VmC κ₁ ε₀ (sigS A.γ) (69 / 100 * A.γ) lam₀)
    (hK : 1 ≤ K) (hP : P.Good A K cR 1) (hh : h < g.N) (hF : IsFam g (K₁ ∪ J)) {r : ℝ} {hr : 0 ≤ r} (hs : AdmSys A.γ h s J r hr) {Y : s.Om → (↥J → Bool) → Yy (side M h)} (hY : P.Adm K cR 1 h s K₁ J w Y) {S : (↥J → Bool) → Lb (side M h) → ℝ}
    (hreg : VeP.RegP P) {ω₀ : s.Om} {hr' : 0 ≤ A.γ / 80} (D : OffD P A K h K₁ J w s Y S ω₀ hr' cH CH ν₀ ε₂ lam) (hε : 0 ≤ ε₂) (hε₀ : 3 * ε₂ ≤ ε₀) (hε0 : 0 < ε₀)
    (hl0 : 0 ≤ lam) (hl1 : 30 * lam ≤ lam₀) (hr'' : 0 ≤ A.γ / 20) (hC₀ : 0 < C₀) (hC' : 1 ≤ C') (hsum : ∀ x : Si (side M g.N), ∑ S : Finset ↥J, (2 * (n : ℝ)) ^ S.card * (regW h J (A.γ / 20) hr'').wt x S / (regW (h + 1) J (A.γ / 80) hr').wt x S ≤ C')
    (hP1 : 2 * Pm ≤ P.P1 h) (hP2 : 2 ≤ P.P1 h) {x₁ : Si (side M (h + 1))} (hx₁ : ∀ c ∈ J, x₁ ∉ ovW (h + 1) c) {Mo : s.Om → Matrix (Lb (side M h)) (Lb (side M h)) ℝ} {Ro : Si (side M (h + 1)) → (Lb (side M h) → ℝ) → s.Om → ℝ}
    (G : Agr P A h K₁ J w s Y S ω₀ hr' Mo Ro x₁ (P.Rb A K h) cH CH ν₀ ε₂ lam) (Io : (Lb (side M h) → ℝ) → s.Om → ℝ)
    (io : ∀ η ω, (∀ u, |η u| ≤ P.PP h) → Io η ω = (∏ q, P.wn h q η) * Real.exp (-(1 / 2 * (η ⬝ᵥ (Mo ω *ᵥ η)) + ∑ q, (Ro q η ω - Ro q 0 ω)))) (io' : ∀ η ω, (∏ q, P.wn h q η) = 0 → Io η ω = 0)
    {lm : Si (side M h) → ℝ} {F : s.Om → FF M g.N} (io2 : ∀ η ω, ((Io η ω : ℝ) : ℂ) = P.p.wgF h (P.p.WW P.μ₀ (h + 1)) (F ω) (LaP.Ro (n := side M h) (P.phR h lm (F ω)) η)) (x : Si (side M g.N)) (hx : prj g.N (h + 1) x = x₁)
    (hdf : s.NB x (fun ω => densF (cbL (n := side M h)) (P.p.wgF h (P.p.WW P.μ₀ (h + 1)) (F ω)) x₁ - densF (cbL (n := side M h)) (P.p.wgF h (P.p.WW P.μ₀ (h + 1)) (P.cLh h (Y ω fun _ => false) (bl (n := side M h) x₁))) x₁)
        (Cd₂ * (Real.exp (-(A.γ / 200) * (K * P.LL (h + 1))) * Real.sqrt (P.p.ek h)))) :
    (sysJ h s J (A.γ / 20) hr'').NB x (fun ω => ((P.dnS h (P.Fh (h + 1)) (stK K₁ J (kapO ω)) (Y (ordO ω) (kapO ω)) w x₁ -
      (densF (cbL (n := side M h)) (P.p.wgF h (P.p.WW P.μ₀ (h + 1)) (P.cLh h (Y (ordO ω) (kapO ω)) (bl (n := side M h) x₁))) x₁).re : ℝ) : ℂ))
      ((3 * (2 * (C₀ * (C' * (1 + 2 * n)))) + Cd₂) * Real.exp (-(A.γ / 200) * (K * P.LL (h + 1))) * Real.sqrt (P.p.ek h)) := by
  have h1 := part_two hcH hCH hγ HS HV hK hP hh hF hs hreg D hε hε₀ hε0 hl0 hl1 hr'' hC' hsum hP1 hP2 G Io io io'
  rw [phi_self hγ hK hP hh] at h1
  have h2 := MiP.mvb (sys20 hγ.le hh (TyR.sys_fst hs.2) hr'') hγ.le hγ1 hh.le (x := x) (x' := uq g.N h x₁) (by rw [EnG.prj_step hh, EnG.prj_step hh, prj_uq hh, hx]) h1
  have h3 := NeP.fst_NB (s' := (regW h J (A.γ / 20) hr'').swi) (TyR.NB_re hdf)
  refine ((Sys.NB.add h2 h3).congr fun ω => ?_).mono (le_of_eq (by ring))
  have e1 : densF (VeP.cbh M h) (fun η => ((Io η (ordO ω) : ℝ) : ℂ)) x₁ = densF (cbL (n := side M h)) (P.p.wgF h (P.p.WW P.μ₀ (h + 1)) (F (ordO ω))) x₁ := dens_rot (P.phR h lm (F (ordO ω))) _ _ (fun η => io2 η (ordO ω)) x₁
  have e2 := cLh_state hK hP hh hY hx₁ (ordO ω) (kapO ω) fun _ => false
  rw [e1, e2, Complex.sub_re]
  have e3 : ∀ a b c : ℝ, ((a - c : ℝ) : ℂ) = ((a - b : ℝ) : ℂ) + ((b - c : ℝ) : ℂ) := fun a b c => by push_cast; ring
  exact e3 _ _ _

end DeP

set_option maxHeartbeats 1600000 in
open DeP in
/-- **L8 from the two statements on the hole-free side.** -/
theorem densReg_of [LamR] (hFo : FormFl) (hSh : ShiftBd) (hGr : GradBd) (hNH : NearHol) (hDF : DensFold) : DensReg := by
  have hD1 := densReg1 hFo hSh hGr
  have hHy := VeP.rlem_and (VeP.hyps regLaw hSh hGr) fx
  intro δ Mc gM k h1 h2 h3 h4 h5 h6 h7
  obtain ⟨cH₁, CH₁, ν₁, a1, a2, a3, a4, γ₀, a5, hFo⟩ := hFo δ Mc gM k h1 h2 h3 h4 h5 h6 h7
  obtain ⟨cH₂, CH₂, ν₂, b1, b2, b3, b4, γ₁, b5, hNH⟩ := hNH δ Mc gM k h1 h2 h3 h4 h5 h6 h7
  obtain ⟨_, _, _, _, _, _, _, γ₂, b6, hDF⟩ := hDF δ Mc gM k h1 h2 h3 h4 h5 h6 h7
  obtain ⟨_, _, _, _, _, _, _, γ₃, b7, hD1⟩ := hD1 δ Mc gM k h1 h2 h3 h4 h5 h6 h7
  obtain ⟨_, _, _, _, _, _, _, γ₄, b8, hHy⟩ := hHy δ Mc gM k h1 h2 h3 h4 h5 h6 h7
  set cH := min cH₁ cH₂ with hcH
  set CH := max CH₁ CH₂ with hCH
  set ν₀ := min ν₁ ν₂ with hν₀
  have c1 : 0 < cH := lt_min a1 b1
  have c2 : cH ≤ 1 := (min_le_left _ _).trans a2
  have c3 : 1 ≤ CH := a3.trans (le_max_left _ _)
  have c4 : 0 < ν₀ := lt_min a4 b4
  obtain ⟨νs, d1, hSt⟩ := stepSwitchV cH (5 * CH) ν₀ 5 c1 c2 (by linarith) c4
  refine ⟨cH, CH, ν₀, c1, c2, c3, c4, min (min γ₀ γ₁) (min (min γ₂ γ₃) (min γ₄ (min 1 (νs / 2)))), lt_min (lt_min a5 b5) (lt_min (lt_min b6 b7) (lt_min b8 (lt_min one_pos (by positivity)))), fun A e1 e2 e3 e4 e5 e6 _ _ _ _ => ?_⟩
  have e7 := e6.trans (min_le_right _ _)
  have g1 : A.γ ≤ γ₀ := e6.trans ((min_le_left _ _).trans (min_le_left _ _))
  have g2 : A.γ ≤ γ₁ := e6.trans ((min_le_left _ _).trans (min_le_right _ _))
  have g3 : A.γ ≤ γ₂ := e7.trans ((min_le_left _ _).trans (min_le_left _ _))
  have g4 : A.γ ≤ γ₃ := e7.trans ((min_le_left _ _).trans (min_le_right _ _))
  have g5 : A.γ ≤ γ₄ := e7.trans ((min_le_right _ _).trans (min_le_left _ _))
  have g6 : A.γ ≤ 1 := e7.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have g7 : A.γ ≤ νs / 2 := e7.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hγ := e1.γ_pos
  obtain ⟨κ₁, ε₀, Pm, C₀, n, s1, s2, s3, s4, s5, hSt⟩ := hSt (sigS A.γ) (by unfold sigS; positivity) (by unfold sigS; linarith)
  obtain ⟨lam₀, hlam₀, hVm⟩ := vmC (κ₁ := κ₁) (ε := ε₀) (σ := sigS A.γ) (β := 69 / 100 * A.γ) s1 s2 (by unfold sigS; positivity) (by unfold sigS; linarith)
  obtain ⟨C', r₀, r1, hrat⟩ := ratio_ex hγ g6 (2 * (n : ℝ)) (by have : (1 : ℝ) ≤ n := by exact_mod_cast s5
                                                                linarith)
  set lam : ℝ := min 1 (lam₀ / 30) with hlam
  have hl0 : 0 < lam := lt_min one_pos (by positivity)
  have hl1 : lam ≤ 1 := min_le_left _ _
  have hl2 : 30 * lam ≤ lam₀ := by have : lam ≤ lam₀ / 30 := min_le_right _ _
                                   linarith
  have hε2 : 0 < ε₀ / 3 := by positivity
  obtain ⟨_, K₀, _, k2, hFo⟩ := hFo A e1 e2 e3 e4 e5 g1 κ₁ ε₀ s1 s2
  obtain ⟨_, K₁', _, l2, hNH⟩ := hNH A e1 e2 e3 e4 e5 g2 lam (ε₀ / 3) hl0 hε2
  obtain ⟨Cd₂, K₂, hCd₂, m2, hDF⟩ := hDF A e1 e2 e3 e4 e5 g3 κ₁ ε₀ s1 s2
  obtain ⟨Cd₁, K₃, hCd₁, n2, hD1⟩ := hD1 A e1 e2 e3 e4 e5 g4 κ₁ ε₀ s1 s2
  obtain ⟨_, K₄, _, o2, hHy⟩ := hHy A e1 e2 e3 e4 e5 g5 κ₁ ε₀ s1 s2
  set Cb : ℝ := 3 * (2 * (C₀ * (C' * (1 + 2 * n)))) + Cd₂ with hCb
  refine ⟨max Cd₁ Cb, max (max K₀ K₁') (max (max K₂ K₃) (max K₄ (max (max 100 (300 / A.γ)) (r₀ + 2 * Pm + 2)))), hCd₁.trans (le_max_left _ _), k2.trans ((le_max_left _ _).trans (le_max_left _ _)), fun K hK => ?_⟩
  have hK' := (le_max_right _ _).trans hK
  have hK'' := (le_max_right _ _).trans hK'
  have hK3 := (le_max_right _ _).trans hK''
  have hKs : max 100 (300 / A.γ) ≤ K := (le_max_left _ _).trans hK3
  have hKr : (r₀ : ℝ) + 2 * Pm + 2 ≤ K := (le_max_right _ _).trans hK3
  have hK100 : 100 ≤ K := (le_max_left _ _).trans hKs
  have hK0 : 0 < K := by linarith
  have hK1 : 1 ≤ K := by linarith
  obtain ⟨cR₀, k3, hFo⟩ := hFo K (((le_max_left _ _).trans (le_max_left _ _)).trans hK)
  obtain ⟨cR₁, l3, hNH⟩ := hNH K (((le_max_right _ _).trans (le_max_left _ _)).trans hK)
  obtain ⟨cR₂, m3, hDF⟩ := hDF K (((le_max_left _ _).trans (le_max_left _ _)).trans hK')
  obtain ⟨cR₃, n3, hD1⟩ := hD1 K (((le_max_right _ _).trans (le_max_left _ _)).trans hK')
  obtain ⟨cR₄, o3, hHy⟩ := hHy K ((le_max_left _ _).trans hK'')
  have hc2 := A.k.c₂_pos
  refine ⟨min (min cR₀ cR₁) (min (min cR₂ cR₃) (min cR₄ (min (ε₀ / 3 / K) (A.k.c₂ / K)))), lt_min (lt_min k3 l3) (lt_min (lt_min m3 n3) (lt_min o3 (lt_min (by positivity) (by positivity)))), fun cR hcR hcR' => ?_⟩
  have q1 := hcR'.trans (min_le_right _ _)
  have q2 := q1.trans (min_le_right _ _)
  have q3 := q2.trans (min_le_right _ _)
  obtain ⟨η₀, k4, hFo⟩ := hFo cR hcR (hcR'.trans ((min_le_left _ _).trans (min_le_left _ _)))
  obtain ⟨η₁, l4, hNH⟩ := hNH cR hcR (hcR'.trans ((min_le_left _ _).trans (min_le_right _ _)))
  obtain ⟨η₂, m4, hDF⟩ := hDF cR hcR (q1.trans ((min_le_left _ _).trans (min_le_left _ _)))
  obtain ⟨η₃, n4, hD1⟩ := hD1 cR hcR (q1.trans ((min_le_left _ _).trans (min_le_right _ _)))
  obtain ⟨η₄, o4, hHy⟩ := hHy cR hcR (q2.trans (min_le_left _ _))
  have hKc : K * cR ≤ ε₀ / 3 := by
    have := q3.trans (min_le_left _ _)
    rw [le_div_iff₀ hK0] at this; linarith
  have hKc2 : K * cR ≤ A.k.c₂ := by
    have := q3.trans (min_le_right _ _)
    rw [le_div_iff₀ hK0] at this; linarith
  have hC2 := VeP.C2k_pos A
  obtain ⟨η₅, hη0, hη1, hc⟩ := VeP.small_ex (VeP.conds A K cR lam) (by
    simp only [VeP.conds, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨⟨by positivity, hcR⟩, ⟨by positivity, hl0⟩, ⟨by positivity, hl0⟩, ⟨by positivity, by positivity⟩, ⟨by positivity, hl0⟩, ⟨by positivity, one_pos⟩, ⟨by positivity, one_pos⟩, ⟨one_pos, hc2⟩⟩)
  have hηa : 0 < min (min η₀ η₁) (min (min η₂ η₃) (min η₄ η₅)) := lt_min (lt_min k4 l4) (lt_min (lt_min m4 n4) (lt_min o4 hη0))
  refine ⟨min (min η₀ η₁) (min (min η₂ η₃) (min η₄ η₅)), hηa, fun M κ _ g P hP => ?_⟩
  replace hFo := hFo M κ g P (TyR.Good_mono hηa ((min_le_left _ _).trans (min_le_left _ _)) hP)
  replace hNH := hNH M κ g P (TyR.Good_mono hηa ((min_le_left _ _).trans (min_le_right _ _)) hP)
  replace hDF := hDF M κ g P (TyR.Good_mono hηa ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))) hP)
  replace hD1 := hD1 M κ g P (TyR.Good_mono hηa ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))) hP)
  obtain ⟨⟨hAd, hR, hT, hSh', hGr'⟩, Cd, Cc, c₁, cs, m, η, t1, t2, t3⟩ := hHy M κ g P (TyR.Good_mono hηa ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) hP)
  have hP5 := TyR.Good_mono hηa ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))) hP
  have hP1 := TyR.Good_mono hη0 hη1 hP5
  intro h hh hI K₁ J w s r hr Y hF hdis hs hY
  have hfirst := hD1 h hh hI K₁ J w s r hr Y hF hdis hs hY
  refine ⟨hfirst.1, fun hr' x₁ hx₁ x hx => ⟨(hfirst.2 hr' x₁ x hx).mono (le_max_left _ _), fun hfar => ?_⟩⟩
  by_cases hne : Nonempty s.Om
  swap
  · have hB : 0 ≤ max Cd₁ Cb * Real.exp (-(A.γ / 200) * (K * P.LL (h + 1))) * Real.sqrt (P.p.ek h) := by
      have := zero_le_one.trans (hCd₁.trans (le_max_left Cd₁ Cb)); positivity
    exact (VeP.nbz x hB).congr fun ω => absurd ⟨ordO ω⟩ hne
  obtain ⟨ω₀⟩ := hne
  obtain ⟨hNum, hSml⟩ := VeP.sml_of e1 hKs hcR hKc2 hl0 hl1 hη0 hη1 hc hP5 hh
  have D : VeP.Dat P A K cR 0 h K₁ J w s r hr Y := ⟨hNum, hcR, hγ, e1.γ_le.trans e1.gM_le, hAd, hR, hF, hdis, hs, hY⟩
  have hr80 : 0 ≤ A.γ / 80 := by positivity
  have hC := VeP.core_all e1 D hSml hI hT hSh' hGr' ω₀ hr80
  have hS3 := hSh' h hh K₁ J w s r hr Y hF hdis hs hY ω₀
  have hf := hFo h hh K₁ J w s r hr Y hF hdis hs hY (fun k => P.shf h (stK K₁ J k) (Y ω₀ k) w) hS3.2.1 ω₀ hr80
  have hsh : SysH g.N h (9 / 10 * A.γ) s := TyR.sys_fst hs.2
  have DO : OffD P A K h K₁ J w s Y (fun k => P.shf h (stK K₁ J k) (Y ω₀ k) w) ω₀ hr80 cH₁ CH₁ ν₁ (ε₀ / 3) lam :=
    ⟨hS3.2.1, fun ω k => funext fun u => hS3.1 ω k u, fun ω k x hx => rgl_live t1 t2 t3 hh hsh hY ω k hx, hf.1, fun u u' x hx => ⟨(hf.2 u u' x hx).1, (hf.2 u u' x hx).2.mono (mul_le_mul_of_nonneg_right hKc (Real.exp_pos _).le)⟩, fun q ω k hq => (hC q).2 ω k hq, fun q U hU η hη x hx => (hC q).1 U hU η hη x hx⟩
  obtain ⟨lm, F, hRf⟩ := refH_ex hK1 hP1 hh hF hY hfar
  obtain ⟨Mo, Ro, Io, u1, u2, u3, u4⟩ := hNH h hh hI K₁ J w s r hr Y hF hdis hs hY x₁ hx₁ hfar lm F hRf ω₀ hr80
  obtain ⟨hPK, hrK⟩ := num_one hK1 hP1 hh
  have hr0 : (0 : ℝ) ≤ r₀ := Nat.cast_nonneg _
  have hrg : r₀ ≤ g.r := by
    have h10 : (r₀ : ℝ) ≤ g.r := by linarith
    exact_mod_cast h10
  have key := second (hr' := hr80) c2 c3 hγ g6 hSt hVm hK1 hP1 hh hF hs hY hR (DO.mono (min_le_left _ _) (le_max_left _ _) (min_le_left _ _) (by linarith)) hε2.le (by linarith) s2 hl0.le hl2 hr' s4 r1
    (fun x => hrat M κ g J h hh (VeP.fam_sub hF Finset.subset_union_right) hrg hr' hr80 x) (by linarith) (by linarith [s3]) hx₁ (u1.mono (min_le_right _ _) (le_max_right _ _) (min_le_right _ _) (by linarith) hγ.le) Io u2 u3 u4 x hx (hDF h hh K₁ J w s r hr Y hF hdis hs hY x₁ hx₁ hfar lm F hRf x hx)
  exact key.mono (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le) (Real.sqrt_nonneg _))

end

end PaperLean


set_option autoImplicit false
set_option linter.all false

open Finset MeasureTheory Matrix
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

namespace DeP

open NewLeanP5 (cd dT)

section
variable [LamR]
variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {h : ℕ} {s : Sys (Si (side M g.N))} {k : MinC} {gM : ℝ}

/-- **the folded critical configuration**: a family of the folded system, with the data of the reference on the ball; the critical configuration of the folded data of `y` is a gauge transform of it. -/
theorem fold_fam (hgM : 0 < gM) (hgM1 : gM ≤ 1) (f1 : MinF1 P.p.δ P.p.Mc gM k) (hc₀ : P.p.c₀ = k.c₀) (hd : 2 * k.M₁ ∣ M) (hh : h ≤ g.N) (hx0 : 0 ≤ P.p.x₀) (hx : P.p.x₀ * 5 ^ (g.N - h) ≤ k.c₂) (hs : SysH g.N h gM s)
    {Cd c Ω : ℝ} (hCd : 1 ≤ Cd) (hdp : AdS.DatP P.p.δ P.p.Mc gM k Cd) (hc : 0 ≤ c) (hc1 : 9 * (Cd * c) ≤ k.c₂) {t : ℕ} (ht : 1 ≤ t) (hn : 4 * t + 4 ≤ side M h) {F : s.Om → FF M g.N} (hF : AdS.Rf P.p h s F c)
    {y : s.Om → Yy (side M h)} {lam : Si (side M h) → ℝ} {q : Si (side M h)} {R : ℕ} (htR : t ≤ R) (hR : ∀ ω, P.IsRef h (F ω) (y ω) lam q R) (hΩ : 0 ≤ Ω) (hΩ1 : 2 * (t : ℝ) * Ω ≤ 9 * (Cd * c)) (hΩ2 : 2 * (t : ℝ) * Ω ≤ 1)
    (hcu : ∀ ω (p : Pl (side M g.N)), dT (prj g.N h p.1) q ≤ t + 3 → ‖cur (F ω).α p‖ ≤ Ω * (1 / 25 : ℝ) ^ (g.N - h)) {fl : Si (side M g.N) → Si (side M g.N)} (hfl1 : ∀ x x', dT (fl x) (fl x') ≤ dT x x') (hfl2 : ∀ x, prj g.N h (fl x) = fold t q (prj g.N h x)) :
    ∃ G : s.Om → FF M g.N, (∀ ω, P.p.CritF h (G ω)) ∧ FBd g.N h (s.comap fl) G (k.Cm * (9 * (Cd * c))) ∧ (∀ ω, (G ω).dat h P.p.x₀ = TyR.foSL t q ((F ω).dat h P.p.x₀) ∧ (G ω).dat' h P.p.x₀ = TyR.foSL t q ((F ω).dat' h P.p.x₀) ∧ Qb g.N h (G ω).α = TyR.foBL t q (Qb g.N h (F ω).α)) ∧
      DBd g.N h (s.comap fl) (fun ω => (G ω).dat h P.p.x₀) (fun ω => (G ω).dat' h P.p.x₀) (fun ω => Qb g.N h (G ω).α) (9 * (Cd * c)) ∧
      ∀ ω, ∃ mu : Si (side M h) → ℝ, P.p.CritF h (P.p.cF h t (y ω) q) ∧ FBd g.N h (SysPt _) (fun _ => P.p.cF h t (y ω) q) (k.Cm * (9 * (Cd * c))) ∧
        (∀ x, (P.p.cF h t (y ω) q).dat h P.p.x₀ x = Complex.exp (-Complex.I * mu x) * (G ω).dat h P.p.x₀ x ∧ (P.p.cF h t (y ω) q).dat' h P.p.x₀ x = Complex.exp (Complex.I * mu x) * (G ω).dat' h P.p.x₀ x) ∧
        ∀ b, Qb g.N h (P.p.cF h t (y ω) q).α b = Qb g.N h (G ω).α b + ((1 / 5 : ℝ) ^ (g.N - h) * (mu (b.1 + ev _ b.2) - mu b.1) : ℝ) := by
  have h5 : (0 : ℝ) < (1 / 5 : ℝ) ^ (g.N - h) := by positivity
  have hcc0 : c ≤ k.c₀ := by have := k.c₂_le; nlinarith
  have hτ0 : 0 ≤ Cd * c := by positivity
  have hd0 := fun x μ => hdp M g.N h hh P.p.K P.p.x₀ hx0 hx s hs F c hc hcc0 hF.cr hF.bd h le_rfl hh x μ
  have hDF : DBd g.N h s (fun ω => (F ω).dat h P.p.x₀) (fun ω => (F ω).dat' h P.p.x₀) (fun ω => Qb g.N h (F ω).α) (Cd * c) := ⟨fun x => (hd0 x 0).1, fun x => (hd0 x 0).2.1, fun x μ => (hd0 x μ).2.2⟩
  have hDF2 := TyR.dbd_fold hs hgM.le hgM1 hh hn q hfl2 hτ0 hDF
  obtain ⟨G, g1, g2, g3⟩ := CoP.ex_fam f1 hd hh P.p.K hx0 hx (CoP.sys_comap hs hgM.le hfl1) (by positivity) hc1 hDF2
  refine ⟨G, g1, g2, g3, ⟨fun x => (hDF2.ζ_le x).congr fun ω => by rw [(g3 ω).1], fun x => (hDF2.ζ'_le x).congr fun ω => by rw [(g3 ω).2.1], fun x μ => (hDF2.a_le x μ).congr fun ω => by rw [(g3 ω).2.2]⟩, fun ω => ?_⟩
  have hreal := hF.re ω
  have hN : TyR.Near (L := PEmpty) P.p t q (F ω) 0 0 Ω (fun _ => 0) (y ω) (fun x => Circle.exp (-lam x)) (AdS.ang h (F ω)) := by
    refine ⟨fun x hx' => ?_, fun b hb hb' => ⟨?_, ?_⟩, fun r hr => ?_⟩
    · rw [(hR ω).z x (hx'.trans htR), Circle.coe_exp]
      show _ = _ + 0
      rw [show ((-lam x : ℝ) : ℂ) * Complex.I = -Complex.I * lam x by push_cast; ring]; ring
    · have h1 := AdS.ref_u hh (hR ω) (hb.trans htR) (hb'.trans htR)
      show Circle.exp (-lam b.1) * (y ω).2 b * (Circle.exp (-lam (b.1 + ev _ b.2)))⁻¹ = _
      have h2 : AdS.cx (AdS.ang h (F ω)) b = Circle.exp (AdS.ang h (F ω) b) := rfl
      rw [h1, h2, Circle.exp_neg (lam b.1), Circle.exp_neg (lam (b.1 + ev _ b.2))]
      group
    · show _ = _ + (0 : ℂ)
      rw [add_zero, Complex.ofReal_mul, AdS.ang_eq hh hreal]
      have h3 : (((1 / 5 : ℝ) ^ (g.N - h) : ℝ) : ℂ) * 5 ^ (g.N - h) = 1 := by
        have := AdS.p5 (g.N - h)
        exact_mod_cast congrArg (fun r : ℝ => (r : ℂ)) this
      rw [← mul_assoc, h3, one_mul]
    · refine AdS.cu_avg hh r fun p' hp' => hcu ω p' ?_
      have a1 := hr 0 0
      simp only [Fin.val_zero, zero_smul, add_zero] at a1
      have a2 := MiP.dT_tri (prj g.N h p'.1) r.1 q
      omega
  obtain ⟨mu, l1, l2, l3⟩ := TyR.near_fold ht hn hΩ hΩ2 hN
  have l1' : ∀ x, P.p.fz h t (y ω) q x = Complex.exp (-Complex.I * mu x) * (G ω).dat h P.p.x₀ x := fun x => by
    rw [l1 x, (g3 ω).1]
    refine congrArg _ (congrFun (congrArg _ ?_) x)
    funext z; show _ + (0 : ℂ) = _; rw [add_zero]
  have l2' : ∀ b, P.p.fa h t (y ω) q b = Qb g.N h (G ω).α b + ((1 / 5 : ℝ) ^ (g.N - h) * (mu (b.1 + ev _ b.2) - mu b.1) : ℝ) := fun b => by
    rw [l2 b, (g3 ω).2.2]
    refine congrArg (· + _) (congrFun (congrArg _ ?_) b)
    funext z; show _ + (0 : ℂ) = _; rw [add_zero]
  have hz1 : ∀ x, ‖P.p.fz h t (y ω) q x‖ ≤ 9 * (Cd * c) * (1 / 5 : ℝ) ^ (g.N - h) := fun x => by
    obtain ⟨x', rfl⟩ := MiP.fib_ne (M := M) hh x
    rw [l1', norm_mul, CoP.nexp, one_mul, (g3 ω).1]
    exact (hDF2.ζ_le x').norm_le ω
  obtain ⟨t1, t2, -⟩ := CeP.solv_small hgM f1 hd hh P.p.K hx0 hx (by positivity) hc1 (P.p.fz h t (y ω) q, P.p.fa h t (y ω) q) ⟨hz1, fun b => (l3 b).trans (mul_le_mul_of_nonneg_right hΩ1 h5.le)⟩
  have hcF : P.p.cF h t (y ω) q = solv P.p.K h P.p.x₀ k.c₀ (P.p.fz h t (y ω) q) (CeP.cj (P.p.fz h t (y ω) q)) (P.p.fa h t (y ω) q) := by rw [← hc₀]; rfl
  rw [hcF]
  obtain ⟨v1, v2, v3⟩ := datEq _ _ M g.N h hh P.p.K P.p.x₀ _ _ _ _ t1
  refine ⟨mu, v3 h le_rfl hh, t2, fun x => ?_, fun b => ?_⟩
  · rw [v1, v2]
    refine ⟨l1' x, ?_⟩
    show (starRingEnd ℂ) (P.p.fz h t (y ω) q x) = _
    rw [l1' x, map_mul, ← Complex.exp_conj, (g3 ω).1, (g3 ω).2.1]
    congr 2
    · rw [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg]
    · exact (OnS.dat_real hreal _ _).symm
  · rw [t1.avg]; exact l2' b


/-- the data of the folded configuration are those of the reference in the ball. -/
theorem fold_ball_eq {n : ℕ} [NeZero n] {t : ℕ} (hn : 4 * t + 4 ≤ n) (ht : 1 ≤ t) (q : Si n) (z : Si n → ℂ) (a : Bo n → ℂ) :
    (∀ x, dT x q ≤ t → TyR.foSL t q z x = z x) ∧ ∀ b : Bo n, dT b.1 q ≤ t → dT (b.1 + ev n b.2) q ≤ t → TyR.foBL t q a b = a b := by
  have hF := foldLaw n t hn ht q
  constructor
  · intro x hx
    show z (fold t q x) = z x
    rw [hF.2.1 x hx]
  · intro b hb hb'
    have h1 : fold t q b.1 = b.1 := hF.2.1 _ hb
    have h2 : fold t q (b.1 + ev n b.2) = b.1 + ev n b.2 := hF.2.1 _ hb'
    have e1 := congrFun h1 b.2
    have e2 := congrFun h2 b.2
    rw [CeP.ev_at] at e2
    have e1' : ((foldZ n t (b.1 b.2 - q b.2) : ℤ) : ZMod n) = b.1 b.2 - q b.2 := by
      have : q b.2 + ((foldZ n t (b.1 b.2 - q b.2) : ℤ) : ZMod n) = b.1 b.2 := e1
      linear_combination this
    have e2' : ((foldZ n t (b.1 b.2 + 1 - q b.2) : ℤ) : ZMod n) = b.1 b.2 + 1 - q b.2 := by
      have : q b.2 + ((foldZ n t ((b.1 + ev n b.2) b.2 - q b.2) : ℤ) : ZMod n) = b.1 b.2 + 1 := e2
      rw [CeP.ev_at] at this
      linear_combination this
    have hk : ∀ m : ℕ, 0 < m → m < n → ((m : ℕ) : ZMod n) ≠ 0 := fun m h0 h1 h2 => by
      have := Nat.le_of_dvd h0 ((ZMod.natCast_eq_zero_iff m n).1 h2); omega
    show TyR.foB t q a b = a b
    unfold TyR.foB
    split_ifs with c1 c2
    · rw [h1]
    · exfalso
      rw [c2] at e1'
      push_cast at e1'
      rw [e2'] at e1'
      refine hk 2 (by norm_num) (by omega) ?_
      push_cast
      linear_combination e1'
    · exfalso
      rcases CeP.foldZ_succ hn (b.1 b.2 - q b.2) with h3 | h3 | h3
      · rw [show b.1 b.2 - q b.2 + 1 = b.1 b.2 + 1 - q b.2 by ring] at h3
        rw [h3, e1'] at e2'
        refine hk 1 (by norm_num) (by omega) ?_
        push_cast
        linear_combination -e2'
      · exact c1 (by rw [← h3]; congr 1; ring)
      · exact c2 (by rw [h3]; congr 2; ring)

/-- the densities at one cube are local functions. -/
theorem dens_loc {p : Par M g.N} {cD P₀ γ C₁ B C₀ : ℝ} {W : Si (side M (h + 1)) → FF M g.N → ℂ} (H : OnS.Stp p k gM h cD P₀) (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (hC : OnS.CorP p h γ cD C₁ B C₀) (hT : OnS.TayP p h γ cD C₁ B W) (y₀ : Si (side M g.N))
    (s' : Sys (Si (side M g.N))) (hs' : SysH g.N h γ s') (G : s'.Om → FF M g.N) (hG : ∀ ω, p.CritF h (G ω)) (hGb : FBd g.N h s' G cD) : s'.NB y₀ (fun ω => densF (cbL (n := side M h)) (p.wgF h W (G ω)) (prj g.N (h + 1) y₀)) (3 * C₀) := by
  obtain ⟨cW, h1, h2⟩ := hT s' hs' G hG hGb
  have h3 : s'.NB (upv g.N (h + 1) (prj g.N (h + 1) y₀)) (fun ω => densF (cbL (n := side M h)) (p.wgF h W (G ω)) (prj g.N (h + 1) y₀)) C₀ := (hC s' hs' G hG hGb (fun _ => W) cW h1 h2).1 (prj g.N (h + 1) y₀)
  exact MiP.mvb hs' hγ hγ1 H.hh.le (by rw [MiP.prj_lt H.hh, OnS.prj_upv H.hh, MiP.prj_lt H.hh]) h3

/-- the density of a hole-free integrand is invariant under gauge functions. -/
theorem dens_gi {p : Par M g.N} {cD P₀ cg : ℝ} {W : Si (side M (h + 1)) → FF M g.N → ℂ} (H : OnS.Stp p k gM h cD P₀) (hGS : AdS.GSol p.K k h cg) (hcg : cD ≤ cg) (hE : OnS.GInv p cD (h + 1) (fun q G => mE (h + 1) p.x₀ G q)) (hW : OnS.GInv p cD (h + 1) W)
    {G F' : FF M g.N} (hG : p.CritF h G) (hF' : p.CritF h F') (hGc : FBd g.N h (SysPt _) (fun _ => G) cD) (hFc : FBd g.N h (SysPt _) (fun _ => F') cD) {mu : Si (side M h) → ℝ}
    (m3 : ∀ x, F'.dat h p.x₀ x = Complex.exp (-Complex.I * mu x) * G.dat h p.x₀ x ∧ F'.dat' h p.x₀ x = Complex.exp (Complex.I * mu x) * G.dat' h p.x₀ x)
    (m4 : ∀ b, Qb g.N h F'.α b = Qb g.N h G.α b + ((1 / 5 : ℝ) ^ (g.N - h) * (mu (b.1 + ev _ b.2) - mu b.1) : ℝ)) (q : Si (side M (h + 1))) :
    densF (cbL (n := side M h)) (p.wgF h W F') q = densF (cbL (n := side M h)) (p.wgF h W G) q := by
  obtain ⟨Lam, -, -, h3⟩ := hGS
  obtain ⟨n1, n2, n3⟩ := h3 H.hd p.x₀ cD H.hx0 H.hcD0.le hcg H.hx mu G F' hG hF' hGc hFc m3 m4
  have hFl : F' = ElP.gtr G (fun x => (Lam mu x : ℂ)) := by
    refine FF.ext (funext fun x => n1 x) (funext fun x => ?_) (funext fun b => ?_)
    · rw [n2]; exact (ElP.gsc_neg (fun x => (Lam mu x : ℂ)) G.ψ' x).symm
    · rw [n3]; show _ = G.α b + (((Lam mu (b.1 + ev _ b.2) : ℝ) : ℂ) - ((Lam mu b.1 : ℝ) : ℂ)); push_cast; rfl
  have h5' : ∀ x, AlP.Mn g.N (h + 1) (fun x => (Lam mu x : ℂ)) x = (((1 / 125 : ℝ) ^ (g.N - (h + 1)) * ∑ x' ∈ univ.filter (fun x' : Si (side M g.N) => prj g.N (h + 1) x' = x), Lam mu x' : ℝ) : ℂ) := fun x => by
    rw [AlP.Mn_eq _ _ H.hh]; push_cast; rfl
  exact OnS.dens_gauge H hG hF' hGc hFc hFl _ h5' hE hW q

/-- two families whose data agree in a ball have nearly the same density at its centre. -/
theorem dens_two {A : RBase} (hγ0 : 0 < A.γ) (hγ1 : A.γ ≤ 1) (hγM : A.γ ≤ gM) {cD P₀ C₁ B C₀ : ℝ} {W : Si (side M (h + 1)) → FF M g.N → ℂ} (H : OnS.Stp P.p k gM h cD P₀) (hgM1 : gM ≤ 1) (hC : OnS.CorP P.p h A.γ cD C₁ B C₀) (hT : OnS.TayP P.p h A.γ cD C₁ B W)
    (hs : SysH g.N h (9 / 10 * A.γ) s) {τ : ℝ} (hτ : 0 < τ) (hτ2 : 7 * τ ≤ k.c₂) (hτ3 : k.Cm * (7 * τ) ≤ cD) {t : ℕ} {F G : s.Om → FF M g.N} {x : Si (side M g.N)} {fl : Si (side M g.N) → Si (side M g.N)} (hfl1 : ∀ x x', dT (fl x) (fl x') ≤ dT x x')
    (hfl3 : ∀ z, dT (prj g.N h z) (prj g.N h x) ≤ t → fl z = z) (c1 : ∀ ω, P.p.CritF h (F ω)) (c2 : ∀ ω, P.p.CritF h (G ω)) (b1 : FBd g.N h s F k.c₀) (b2 : FBd g.N h (s.comap fl) G k.c₀)
    (d1 : DBd g.N h s (fun ω => (F ω).dat h P.p.x₀) (fun ω => (F ω).dat' h P.p.x₀) (fun ω => Qb g.N h (F ω).α) τ) (d2 : DBd g.N h (s.comap fl) (fun ω => (G ω).dat h P.p.x₀) (fun ω => (G ω).dat' h P.p.x₀) (fun ω => Qb g.N h (G ω).α) τ)
    (he : ∀ ω, (∀ z, dT z (prj g.N h x) ≤ t → (F ω).dat h P.p.x₀ z = (G ω).dat h P.p.x₀ z ∧ (F ω).dat' h P.p.x₀ z = (G ω).dat' h P.p.x₀ z) ∧ ∀ b : Bo (side M h), dT b.1 (prj g.N h x) ≤ t → dT (b.1 + ev _ b.2) (prj g.N h x) ≤ t → Qb g.N h (F ω).α b = Qb g.N h (G ω).α b) :
    s.NB x (fun ω => densF (cbL (n := side M h)) (P.p.wgF h W (F ω)) (prj g.N (h + 1) x) - densF (cbL (n := side M h)) (P.p.wgF h W (G ω)) (prj g.N (h + 1) x)) (4 * (3 * C₀) * Real.exp (-(A.γ / 10) * t)) := by
  have hx' : P.p.x₀ * 5 ^ (g.N - h) ≤ k.c₂ := H.hx.trans H.hcD2
  have hz : ∀ (x : Si (side M g.N)) (a b : s.Om → ℂ), (∀ ω, a ω = b ω) → s.NB x (fun ω => a ω - b ω) (0 * (1 / 5 : ℝ) ^ (g.N - h)) := fun x a b hab => by
    have : (fun ω => a ω - b ω) = fun _ => 0 := funext fun ω => by rw [hab ω, sub_self]
    rw [this, zero_mul]; exact CoP.nb0 x le_rfl
  have hs' : SysH g.N h (A.γ - A.γ / 10) s := by rw [show A.γ - A.γ / 10 = 9 / 10 * A.γ by ring]; exact hs
  have key := CoP.two H.f1 H.hd H.hh.le P.p.K H.hx0 hx' (gf := A.γ) (g₂ := A.γ / 10) (by positivity) (by linarith) hγM hgM1 hs' (τ := τ) (κ' := 0) hτ hτ2 le_rfl hτ.le (R := t) x (fld := fl) hfl1
    hfl3 (F₁ := F) (F₂ := G) c1 c2 b1 b2 d1 d2 (fun z hz' => by
      refine ⟨hz z _ _ fun ω => ((he ω).1 _ hz'.le).1, hz z _ _ fun ω => ((he ω).1 _ hz'.le).2, fun μ => hz z _ _ fun ω => (he ω).2 (prj g.N h z, μ) hz'.le ?_⟩
      have h1 := MiP.dT_tri (prj g.N h z + ev _ μ) (prj g.N h z) (prj g.N h x)
      have h2 : dT (prj g.N h z + ev _ μ) (prj g.N h z) ≤ 1 := by rw [MiP.dT_comm]; exact MiP.dT_ev1 _ _
      show dT (prj g.N h z + ev _ μ) (prj g.N h x) ≤ t
      omega) (Φ := fun K => densF (cbL (n := side M h)) (P.p.wgF h W K) (prj g.N (h + 1) x)) (B' := 3 * C₀) (fun s' hs' K hK hKb => dens_loc H hγ0.le hγ1 hC hT x s' hs' K hK (MiP.FBd.mono' hKb hτ3))
  exact key.mono (le_of_eq (by rw [zero_div, zero_add]))

/-- **the hole-free densities at the reference and at the folded configuration.** -/
theorem dens_fold {A : RBase} (hγ0 : 0 < A.γ) (hγ1 : A.γ ≤ 1) (hγM : A.γ ≤ gM) {cD P₀ C₁ B C₀ cg : ℝ} {W : Si (side M (h + 1)) → FF M g.N → ℂ} (H : OnS.Stp P.p k gM h cD P₀) (hgM : 0 < gM) (hgM1 : gM ≤ 1) (hC : OnS.CorP P.p h A.γ cD C₁ B C₀) (hT : OnS.TayP P.p h A.γ cD C₁ B W)
    (hGS : AdS.GSol P.p.K k h cg) (hcg : cD ≤ cg) (hE : OnS.GInv P.p cD (h + 1) (fun q G => mE (h + 1) P.p.x₀ G q)) (hW : OnS.GInv P.p cD (h + 1) W) (hs : SysH g.N h (9 / 10 * A.γ) s)
    {Cd c Ω : ℝ} (hCd : 1 ≤ Cd) (hdp : AdS.DatP P.p.δ P.p.Mc gM k Cd) (hc : 0 < c) (hc1 : 63 * (Cd * c) ≤ k.c₂) (hc2 : k.Cm * (63 * (Cd * c)) ≤ cD) {t : ℕ} (ht : 1 ≤ t) (hn : 4 * t + 4 ≤ side M h) {F : s.Om → FF M g.N} (hF : AdS.Rf P.p h s F c)
    {y : s.Om → Yy (side M h)} {lam : Si (side M h) → ℝ} {R : ℕ} (htR : t ≤ R) {x : Si (side M g.N)} (hR : ∀ ω, P.IsRef h (F ω) (y ω) lam (prj g.N h x) R) (hΩ : 0 ≤ Ω) (hΩ1 : 2 * (t : ℝ) * Ω ≤ 9 * (Cd * c)) (hΩ2 : 2 * (t : ℝ) * Ω ≤ 1)
    (hcu : ∀ ω (p : Pl (side M g.N)), dT (prj g.N h p.1) (prj g.N h x) ≤ t + 3 → ‖cur (F ω).α p‖ ≤ Ω * (1 / 25 : ℝ) ^ (g.N - h)) :
    s.NB x (fun ω => densF (cbL (n := side M h)) (P.p.wgF h W (F ω)) (prj g.N (h + 1) x) - densF (cbL (n := side M h)) (P.p.wgF h W (P.p.cF h t (y ω) (prj g.N h x))) (prj g.N (h + 1) x)) (4 * (3 * C₀) * Real.exp (-(A.γ / 10) * t)) := by
  have hh := H.hh
  have hCm := k.Cm_le
  have hx' : P.p.x₀ * 5 ^ (g.N - h) ≤ k.c₂ := H.hx.trans H.hcD2
  have hCc : 0 < Cd * c := by positivity
  have hcc : c ≤ Cd * c := le_mul_of_one_le_left hc.le hCd
  have hsM : SysH g.N h gM s := CoP.sys_mono hs (by linarith)
  obtain ⟨fl, hfl1, hfl2, hfl3⟩ := fineFold M g.N h t hh.le hn ht (prj g.N h x)
  obtain ⟨G, g1, g2, g3, g4, g5⟩ := fold_fam hgM hgM1 H.f1 H.hc₀ H.hd hh.le H.hx0 hx' hsM hCd hdp hc.le (by linarith) ht hn hF htR hR hΩ hΩ1 hΩ2 hcu hfl1 hfl2
  have hcc0 : c ≤ k.c₀ := by have := k.c₂_le; linarith
  have hd0 := fun x μ => hdp M g.N h hh.le P.p.K P.p.x₀ H.hx0 hx' s hsM F c hc.le hcc0 hF.cr hF.bd h le_rfl hh.le x μ
  have h5 : (0 : ℝ) < (1 / 5 : ℝ) ^ (g.N - h) := by positivity
  have hle : Cd * c * (1 / 5 : ℝ) ^ (g.N - h) ≤ 9 * (Cd * c) * (1 / 5 : ℝ) ^ (g.N - h) := mul_le_mul_of_nonneg_right (by linarith) h5.le
  have hτ9 : k.Cm * (9 * (Cd * c)) ≤ k.Cm * (63 * (Cd * c)) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hcD2 := H.hcD2
  have h20 := k.c₂_le
  have key := dens_two (F := F) (G := G) (x := x) (t := t) hγ0 hγ1 hγM H hgM1 hC hT hs (τ := 9 * (Cd * c)) (by positivity) (by linarith) (by rw [show 7 * (9 * (Cd * c)) = 63 * (Cd * c) by ring]; exact hc2) hfl1 hfl3 hF.cr g1 (MiP.FBd.mono' hF.bd hcc0) (MiP.FBd.mono' g2 (by linarith))
    ⟨fun x => (hd0 x 0).1.mono hle, fun x => (hd0 x 0).2.1.mono hle, fun x μ => (hd0 x μ).2.2.mono hle⟩ g4 (fun ω => by
      obtain ⟨e1, e2, e3⟩ := g3 ω
      refine ⟨fun z hz => ⟨?_, ?_⟩, fun b hb hb' => ?_⟩
      · rw [e1]; exact ((fold_ball_eq hn ht (prj g.N h x) _ (fun _ => 0)).1 z hz).symm
      · rw [e2]; exact ((fold_ball_eq hn ht (prj g.N h x) _ (fun _ => 0)).1 z hz).symm
      · rw [e3]; exact ((fold_ball_eq hn ht (prj g.N h x) (fun _ => 0) _).2 b hb hb').symm)
  refine key.congr fun ω => ?_
  obtain ⟨mu, m1, m2, m3, m4⟩ := g5 ω
  rw [dens_gi H hGS hcg hE hW (g1 ω) m1 (MiP.FBd.mono' (TaP.fbd_pt g2 ω) (by linarith)) (MiP.FBd.mono' m2 (by linarith)) m3 m4]

end

end DeP

end

end PaperLean

set_option autoImplicit false
set_option linter.all false

open Finset MeasureTheory Matrix
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

namespace DeP

open NewLeanP5 (cd dT)

variable [LamR]
variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {A : RBase} {K cR : ℝ} {h : ℕ}

/-- the radius of the ball against the radius of the comparison. -/
theorem rad_num (hγ : 0 < A.γ) (hγ1 : A.γ ≤ 1) (hK : 1000 ≤ K) (hKγ : 100 ≤ A.γ * K) (hP : P.Good A K cR 1) (hh : h < g.N) (hL : 1000 ≤ P.LL (h + 1)) : 99 / 100 * (K * P.LL (h + 1)) ≤ P.rh h ∧
    Real.exp (-(A.γ / 10) * ((P.rh h / 4 : ℕ) : ℝ)) ≤ Real.exp (-(A.γ / 200) * (K * P.LL (h + 1))) * Real.sqrt (P.p.ek h) := by
  have hK0 : 0 < K := by linarith
  have hrlo := hP.rh_low (h + 1) (by omega) hh
  have h1 : 99 / 100 * (K * P.LL (h + 1)) ≤ P.rh h := by
    rcases Nat.eq_zero_or_pos h with rfl | h0
    · rw [hP.rh_zero.1]
      have : 0 ≤ K * P.LL (0 + 1) := by positivity
      exact le_trans (by linarith) hrlo
    · have h2 := hP.rh_low h h0 hh.le
      have h3 : P.LL (h + 1) - 1 ≤ P.LL h := by
        rw [GeP.LL_eq hP, GeP.LL_eq hP h]
        have h4 : ((g.N - h : ℕ) : ℝ) = ((g.N - (h + 1) : ℕ) : ℝ) + 1 := by
          have : g.N - h = g.N - (h + 1) + 1 := by omega
          rw [this]; push_cast; ring
        rw [h4]; linarith [GeP.log_sqrt5]
      have h5 : 99 / 100 * P.LL (h + 1) ≤ P.LL h := by linarith
      calc _ = K * (99 / 100 * P.LL (h + 1)) := by ring
        _ ≤ K * P.LL h := mul_le_mul_of_nonneg_left h5 hK0.le
        _ ≤ _ := h2
  refine ⟨h1, ?_⟩
  have hexp : P.p.ek h = Real.exp (-P.LL (h + 1)) := TyR.eh_exp hP (h + 1)
  have hsq : Real.sqrt (P.p.ek h) = Real.exp (-(P.LL (h + 1) / 2)) := by
    rw [hexp, show -P.LL (h + 1) = -(P.LL (h + 1) / 2) + -(P.LL (h + 1) / 2) by ring, Real.exp_add, Real.sqrt_mul_self (Real.exp_pos _).le]
  rw [hsq, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h2 : (P.rh h : ℝ) / 4 - 1 ≤ ((P.rh h / 4 : ℕ) : ℝ) := by
    have h3 : P.rh h ≤ 4 * (P.rh h / 4) + 3 := by omega
    have h4 : (P.rh h : ℝ) ≤ 4 * ((P.rh h / 4 : ℕ) : ℝ) + 3 := by exact_mod_cast h3
    linarith
  have h3 : A.γ / 10 * (99 / 400 * (K * P.LL (h + 1)) - 1) ≤ A.γ / 10 * ((P.rh h / 4 : ℕ) : ℝ) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h4 : 100 * P.LL (h + 1) ≤ A.γ * K * P.LL (h + 1) := mul_le_mul_of_nonneg_right hKγ (by linarith)
  nlinarith

end DeP

set_option maxHeartbeats 3200000 in
open DeP in
/-- **the hole-free densities at the reference and at the critical configuration of the folded data** (OPEN 2 is proved). -/
theorem densFold [LamR] : DensFold := by
  intro δ Mc gM k hδ hMc hgM hgM1 f1 f3 ho
  obtain ⟨C₁, hC₁, hT⟩ := stepTay δ Mc gM k hδ hMc hgM hgM1 f1 f3 ho
  obtain ⟨g₁, hg₁, hg₁64, hcore⟩ := OnS.core hδ hMc hgM hgM1 f1 f3 ho hC₁
  obtain ⟨cg, hcg, hcg2, hGS⟩ := gaugeSol δ Mc gM k hδ hMc hgM hgM1 f1
  obtain ⟨CE, cE, hCE, hcE, hcE2, hEL⟩ := engLoc δ Mc gM k hδ hMc hgM hgM1 f1
  obtain ⟨Cd, hCd, hdp⟩ := CoP.dat_bd hδ hMc hgM hgM1 k
  refine ⟨1, 1, 1, one_pos, le_rfl, le_rfl, one_pos, min g₁ 1, lt_min hg₁ one_pos, fun A hA e1 e2 e3 e4 e5 _ _ _ _ => ?_⟩
  subst e1 e2 e3 e4
  have hγ := hA.γ_pos
  have hγ1 : A.γ ≤ 1 := e5.trans (min_le_right _ _)
  have hγg : A.γ ≤ g₁ := e5.trans (min_le_left _ _)
  have hγM : A.γ ≤ A.gM := by linarith
  have hC10 : 0 < C₁ := by linarith
  have hCm := A.k.Cm_le
  obtain ⟨cs, hcs, hcs2, -, hcD⟩ := hcore A.γ hγ hγg
  obtain ⟨cD, hcDd⟩ : ∃ cD : ℝ, cD = min cs (min cg (min cE A.cD)) := ⟨_, rfl⟩
  have hcD0 : 0 < cD := by rw [hcDd]; exact lt_min hcs (lt_min hcg (lt_min hcE hA.cD_pos))
  have u1 : cD ≤ cs := hcDd.le.trans (min_le_left _ _)
  have u1' := hcDd.le.trans (min_le_right _ _)
  have u2 : cD ≤ cg := u1'.trans (min_le_left _ _)
  have u2' := u1'.trans (min_le_right _ _)
  have u3 : cD ≤ cE := u2'.trans (min_le_left _ _)
  have u5 : cD ≤ A.cD := u2'.trans (min_le_right _ _)
  have u4 : cD ≤ A.k.c₂ := u1.trans hcs2
  obtain ⟨ε₁, Pm, C₀, hε₁, hPm, hC₀, hmain⟩ := hcD cD hcD0 u1
  refine ⟨max 1 (12 * C₀), 1000 + 100 / A.γ + Pm, le_max_left _ _, by have : 0 < 100 / A.γ := by positivity
                                                                      linarith, fun K hK => ?_⟩
  have hgi : 0 < 100 / A.γ := by positivity
  have hK1000 : 1000 ≤ K := by linarith
  have hKγ : 100 ≤ A.γ * K := by
    have h1 : 100 / A.γ ≤ K := by linarith
    rw [div_le_iff₀ hγ] at h1; linarith
  have hKP : Pm ≤ K := by linarith
  have hK0 : 0 < K := by linarith
  have hc2 := A.k.c₂_pos
  refine ⟨min (A.k.c₂ / (63 * Cd)) (cD / (A.k.Cm * (63 * Cd))), lt_min (by positivity) (by positivity), fun cR hcR hcR' => ?_⟩
  have r1 : 63 * (Cd * cR) ≤ A.k.c₂ := by
    have h1 := hcR'.trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at h1; linarith
  have r2 : A.k.Cm * (63 * (Cd * cR)) ≤ cD := by
    have h1 := hcR'.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1; linarith
  have hCW := hA.CW_le
  obtain ⟨η₀, hη0, hη1, hc⟩ := VeP.small_ex [(1, cD), (K ^ 6 + A.CW * K ^ 2, ε₁), (5 * K ^ 8, cR), (5 * K ^ 8, 1), (1000, 1)] (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨⟨one_pos, hcD0⟩, ⟨by positivity, hε₁⟩, ⟨by positivity, hcR⟩, ⟨by positivity, one_pos⟩, ⟨by norm_num, one_pos⟩⟩)
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hc
  obtain ⟨n1, n2, n3, n4, n5⟩ := hc
  refine ⟨η₀, hη0, fun M κ _ g P hP => ?_⟩
  intro h hh K₁ J w s r hr Y hF hdis hs hY x₁ hx₁ hfar lam F hRf x hx
  have hP1 := TyR.Good_mono hη0 hη1 hP
  have hK1 : 1 ≤ K := by linarith
  obtain ⟨hPK, -⟩ := num_one hK1 hP1 hh
  have B := AdS.bn hK1 hη0 n5 hP hh
  have hP1e : P.P1 h = K ^ 2 * P.pk (h + 1) := hP.P1_eq h
  have hLe := fun m hm => TyR.L_small hη1 hη0 hP (i := h + 1) hh (m := m) hm
  have heh : P.p.eh (h + 1) = P.p.ek h := rfl
  rw [heh] at hLe
  have hek : 0 < P.p.ek h := B.E0
  have hepk3 : P.pk (h + 1) ^ 3 * P.p.ek h ≤ η₀ := by
    have := hLe 24 (by norm_num)
    unfold RPar.pk; rw [← pow_mul]; exact this
  have hepk1 : P.pk (h + 1) * P.p.ek h ≤ η₀ := hLe 8 (by norm_num)
  have hsm : (P.P1 h ^ 3 + A.CW * P.P1 h) * P.p.ek h ≤ ε₁ := by
    refine le_trans ?_ n2
    rw [hP1e]
    calc _ = K ^ 6 * (P.pk (h + 1) ^ 3 * P.p.ek h) + A.CW * K ^ 2 * (P.pk (h + 1) * P.p.ek h) := by ring
      _ ≤ K ^ 6 * η₀ + A.CW * K ^ 2 * η₀ := add_le_add (mul_le_mul_of_nonneg_left hepk3 (by positivity)) (mul_le_mul_of_nonneg_left hepk1 (by positivity))
      _ = _ := by ring
  have hxh : P.p.x₀ * 5 ^ (g.N - h) ≤ cD := by
    have h1 : P.p.x₀ * 5 ^ (g.N - h) ≤ P.p.xh 0 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 5) (by omega)) hP.x_pos.le
    exact h1.trans (hP.x_le.trans (by linarith))
  have hSO : P.p.StepOK A.δ A.Mc A.k cD h (P.P1 h) := ⟨hP.hδ, hP.hMc, hP.hc₀, hP.e_pos, hP.x_pos.le, hxh, hP.div, TyR.sharp_win hP1 h (by linarith)⟩
  obtain ⟨⟨w1, w2, w3⟩, hC⟩ := hmain M g.N h hh P.p (P.P1 h) hSO (hKP.trans hPK) A.CW (by linarith) hsm
  have f1' : MinF1 P.p.δ P.p.Mc A.gM A.k := by rw [hP.hδ, hP.hMc]; exact f1
  have f3' : MinF3 P.p.δ P.p.Mc A.gM A.k := by rw [hP.hδ, hP.hMc]; exact f3
  have ho' : MinHol P.p.δ P.p.Mc A.k := by rw [hP.hδ, hP.hMc]; exact ho
  have hSt : OnS.Stp P.p A.k A.gM h cD (P.P1 h) := ⟨hh, hgM.le, hP.hc₀, f1', f3', ho', hP.div, hP.e_pos, hP.x_pos.le, hcD0, u4, hxh, w1, hSO.win, w2, w3⟩
  have hWL : Loc P.p A.γ cD (h + 1) (P.p.WW P.μ₀ (h + 1)) A.CW := TyR.Loc_mono (hP.flow (h + 1) hh).1 u5
  have hTW : OnS.TayP P.p h A.γ cD C₁ A.CW (P.p.WW P.μ₀ (h + 1)) := fun s hs F hF hFb => by
    obtain ⟨c, -, c2, c3⟩ := hT M g.N h hh P.p (P.P1 h) (OnS.stepOK_mono hSO u4) A.γ cD A.CW (cD / C₁) A.γ (4 * (A.γ / 5)) _ hγ hγM hcD0 u4 hγ.le (by positivity) (by linarith) (by positivity) (le_of_eq (by field_simp)) hWL s hs F hF hFb
    exact ⟨c, c2, c3⟩
  have hxx : P.p.x₀ * 5 ^ (g.N - (h + 1)) ≤ cD := (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 5) (by omega)) hP.x_pos.le).trans hxh
  have hL := hEL cD hcD0 u3 M g.N (h + 1) hP.div hh P.p hP.hδ hP.hMc hP.hc₀ hP.x_pos.le hxx
  have hGK : AdS.GSol P.p.K A.k h cg := by
    have h1 := hGS M g.N h hh.le
    rw [← hP.hδ, ← hP.hMc] at h1
    exact h1 P.p.K
  have hdp' : AdS.DatP P.p.δ P.p.Mc A.gM A.k Cd := by rw [hP.hδ, hP.hMc]; exact hdp
  -- the numbers of the ball
  have hrh : 1000 ≤ P.rh h := by
    have h1 : (3000 : ℝ) ≤ P.rh (h + 1) := le_trans (by nlinarith [B.L1]) B.rlo
    have h2 : 3000 ≤ P.rh (h + 1) := by exact_mod_cast h1
    have := B.rr; omega
  have hside := (hP.side_le h hh.le).2
  have hq : prj g.N h x = bl (n := side M h) x₁ := by rw [EnG.prj_step hh, hx]
  have ht4 : ((P.rh h / 4 : ℕ) : ℝ) ≤ P.rh h / 4 := Nat.cast_div_le
  have hOm : 2 * ((P.rh h / 4 : ℕ) : ℝ) * P.Omg K h ≤ 5 * K ^ 8 * η₀ := by
    have h1 : (P.rh h : ℝ) ≤ P.rh (h + 1) := by exact_mod_cast hP.rh_mono h
    have h2 : (P.rh h : ℝ) * ((P.rh h : ℝ) * P.p.eh h * P.pk h) ≤ 9 * K ^ 2 * η₀ := by
      calc _ ≤ (P.rh (h + 1) : ℝ) * (9 / 4 * ((P.rh (h + 1) : ℝ) * P.p.eh (h + 1) * P.pk (h + 1))) := mul_le_mul h1 B.om B.om0 (Nat.cast_nonneg _)
        _ = 9 / 4 * ((P.rh (h + 1) : ℝ) * ((P.rh (h + 1) : ℝ) * P.p.eh (h + 1) * P.pk (h + 1))) := by ring
        _ ≤ 9 / 4 * (4 * K ^ 2 * η₀) := mul_le_mul_of_nonneg_left B.rom (by norm_num)
        _ = _ := by ring
    unfold RPar.Omg
    calc _ = 2 * ((P.rh h / 4 : ℕ) : ℝ) * (K ^ 6 * ((P.rh h : ℝ) * P.p.eh h * P.pk h)) := by ring
      _ ≤ 2 * (P.rh h / 4 : ℝ) * (K ^ 6 * ((P.rh h : ℝ) * P.p.eh h * P.pk h)) := mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (by positivity) B.om0)
      _ = K ^ 6 / 2 * ((P.rh h : ℝ) * ((P.rh h : ℝ) * P.p.eh h * P.pk h)) := by ring
      _ ≤ K ^ 6 / 2 * (9 * K ^ 2 * η₀) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 9 / 2 * K ^ 8 * η₀ := by ring
      _ ≤ _ := by have : 0 ≤ K ^ 8 * η₀ := by positivity
                  linarith
  have hOm0 : 0 ≤ P.Omg K h := by
    have := B.om0
    unfold RPar.Omg
    calc 0 ≤ K ^ 6 * ((P.rh h : ℝ) * P.p.eh h * P.pk h) := mul_nonneg (by positivity) B.om0
      _ = _ := by ring
  have key := dens_fold (P := P) (h := h) (s := s) (A := A) (k := A.k) (gM := A.gM) hγ hγ1 hγM hSt hgM hgM1 hC hTW hGK u2 hL.gauge hWL.gauge (TyR.sys_fst hs.2) (Cd := Cd) (c := cR) (Ω := P.Omg K h) hCd hdp' hcR r1 r2 (t := P.rh h / 4) (by omega) (by omega)
    (F := F) ⟨fun ω => (hRf.rf ω).crit, fun ω => (hRf.rf ω).real, hRf.bd⟩ (y := fun ω => Y ω fun _ => false) (lam := lam) (R := P.rh h) (Nat.div_le_self _ _) (x := x) (fun ω => by rw [hq]; exact hRf.rf ω) hOm0 (by nlinarith) (hOm.trans n4)
    (fun ω p hp => hRf.cu ω p (by rw [hq] at hp; omega))
  rw [hq, hx] at key
  refine key.mono ?_
  have hf := (rad_num hγ hγ1 hK1000 hKγ hP1 hh B.L1).2
  calc 4 * (3 * C₀) * Real.exp (-(A.γ / 10) * ((P.rh h / 4 : ℕ) : ℝ)) = 12 * C₀ * Real.exp (-(A.γ / 10) * ((P.rh h / 4 : ℕ) : ℝ)) := by ring
    _ ≤ _ := mul_le_mul (le_max_right _ _) hf (Real.exp_pos _).le (zero_le_one.trans (le_max_left _ _))

end

end PaperLean


set_option autoImplicit false
set_option linter.all false

open Finset MeasureTheory Matrix
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

variable {M κ : ℕ} [NeZero M] {g : Geom M κ}

/-- the hole-free energy (with the kernel) and interaction at the cube `q`, at the reference `F` displaced by the labels `η` of the step; the form; the rest at a cube (interactions, energies without the orders up to 2). -/
def RPar.eH [LamR] (P : RPar g) (h : ℕ) (lam : Si (side M h) → ℝ) (F : FF M g.N) (q : Si (side M (h + 1))) (η : Lb (side M h) → ℝ) : ℝ := (OnS.ff P.p h F 1 (fun u => ((LaP.Ro (n := side M h) (P.phR h lam F) η u : ℝ) : ℂ)) q).re
def RPar.wH [LamR] (P : RPar g) (h : ℕ) (lam : Si (side M h) → ℝ) (F : FF M g.N) (q : Si (side M (h + 1))) (η : Lb (side M h) → ℝ) : ℝ := (P.p.WW P.μ₀ (h + 1) q (P.p.dsp h F fun u => ((LaP.Ro (n := side M h) (P.phR h lam F) η u : ℝ) : ℂ))).re
def RPar.MH [LamR] (P : RPar g) (h : ℕ) (lam : Si (side M h) → ℝ) (F : FF M g.N) : Matrix (Lb (side M h)) (Lb (side M h)) ℝ := Matrix.of fun u u' => ∑ q, dv2 (P.eH h lam F q) u u'
def RPar.RH [LamR] (P : RPar g) (h : ℕ) (lam : Si (side M h) → ℝ) (F : FF M g.N) (q : Si (side M (h + 1))) (η : Lb (side M h) → ℝ) : ℝ := P.wH h lam F q η + (P.eH h lam F q η - VeP.T2 (P.eH h lam F q) η)

/-- **OPEN 1a.** The hole-free integrand around a family of references, in rotated labels, has data of the class. (No regions.) -/
def HolSide [LamR] : Prop := RPre fun cH CH ν₀ lm ε₂ _ A K cR => fun {M _} _ {g} P => ∀ h, h < g.N → ∀ (s : Sys (Si (side M g.N))), SysH g.N h (9 / 10 * A.γ) s → ∀ (lam : Si (side M h) → ℝ) (F : s.Om → FF M g.N), AdS.Rf P.p h s F cR → ∀ ω₀ : s.Om,
  ((P.MH h lam (F ω₀)).IsSymm ∧ (∀ y : Lb (side M h) → ℝ, cH * (y ⬝ᵥ y) ≤ y ⬝ᵥ (P.MH h lam (F ω₀) *ᵥ y)) ∧ ∀ y : Lb (side M h) → ℝ, y ⬝ᵥ (P.MH h lam (F ω₀) *ᵥ y) ≤ CH * (y ⬝ᵥ y)) ∧
  (∀ u u', |P.MH h lam (F ω₀) u u'| ≤ CH * Real.exp (-ν₀ * (NewLeanP5.dT (cbL u) (cbL u') : ℝ))) ∧
  (∀ u u' x, prj g.N (h + 1) x = cbL u → s.NB x (fun ω => ((P.MH h lam (F ω) u u' - P.MH h lam (F ω₀) u u' : ℝ) : ℂ)) (ε₂ * Real.exp (-(6 / 5 * A.γ) * (NewLeanP5.dT (cbL u) (cbL u') : ℝ)))) ∧
  (∀ q (φ : (Lb (side M h) → ℝ) → (Lb (side M h) → ℝ)), Measurable φ → (∀ η u, |φ η u| ≤ P.PP h) → ∀ ω, Measurable fun η => P.RH h lam (F ω) q (φ η)) ∧
  (∀ q (U : Finset (Si (side M (h + 1)))), U.Nonempty → ∀ η : Lb (side M h) → ℝ, (∀ u, |η u| ≤ P.PP h) → ∀ x, prj g.N (h + 1) x = q →
    s.NB x (VeP.Mix (VeP.cbh M h) U (fun η ω => ((P.RH h lam (F ω) q η : ℝ) : ℂ)) η) (10 * lm ^ U.card * VeP.Eb P A h q U η)) ∧
  (∀ η ω, (∀ u, |η u| ≤ P.PP h) → (P.p.wgF h (P.p.WW P.μ₀ (h + 1)) (F ω) (LaP.Ro (n := side M h) (P.phR h lam (F ω)) η)).re =
    (∏ q, P.wn h q η) * Real.exp (-(1 / 2 * (η ⬝ᵥ (P.MH h lam (F ω) *ᵥ η)) + ∑ q, (P.RH h lam (F ω) q η - P.RH h lam (F ω) q 0)))) ∧
  (∀ η ω, (∏ q, P.wn h q η) = 0 → (P.p.wgF h (P.p.WW P.μ₀ (h + 1)) (F ω) (LaP.Ro (n := side M h) (P.phR h lam (F ω)) η)).re = 0) ∧
  ∀ η ω, (P.p.wgF h (P.p.WW P.μ₀ (h + 1)) (F ω) (LaP.Ro (n := side M h) (P.phR h lam (F ω)) η)).im = 0

/-- **OPEN 1b.** Near `x₁` the form and the rest of the step with regions agree with those of the hole-free side. -/
def NearCmp [LamR] : Prop := RPre fun _ CH ν₀ lm ε₂ _ A K cR => fun {M _} _ {g} P => ∀ h, h < g.N → P.RegInd A K cR (h + 1) → ∀ (K₁ J : Fam g) (w : Wd M) (s : Sys (Si (side M g.N))) (r : ℝ) (hr : 0 ≤ r) (Y : s.Om → (↥J → Bool) → Yy (side M h)),
  IsFam g (K₁ ∪ J) → Disjoint K₁ J → AdmSys A.γ h s J r hr → P.Adm K cR 1 h s K₁ J w Y → ∀ (x₁ : Si (side M (h + 1))), (∀ c ∈ J, x₁ ∉ ovW (h + 1) c) → (∀ z ∈ RR K₁ h, P.rh h ≤ NewLeanP5.dT (bl (n := side M h) x₁) z) →
    ∀ (lam : Si (side M h) → ℝ) (F : s.Om → FF M g.N), P.RefH K cR h J s Y lam F (bl (n := side M h) x₁) → ∀ (ω₀ : s.Om) (hr' : 0 ≤ A.γ / 80), let S := fun k => P.shf h (stK K₁ J k) (Y ω₀ k) w
      (∀ u u' : Lb (side M h), (NewLeanP5.dT (cbL u) x₁ : ℝ) < P.Rb A K h → ∀ x, prj g.N (h + 1) x = cbL u →
        (regW2 (h + 1) J (A.γ / 80) hr').swi.NB x (fun k => ((P.MH h lam (F ω₀) u u' - P.fmK h (stK K₁ J fun c => k c) (Y ω₀ fun c => k c) w (S fun c => k c) u u' : ℝ) : ℂ))
          (CH * Real.exp (-ν₀ * (NewLeanP5.dT (cbL u) (cbL u') : ℝ)) / DeP.phi A.γ (P.Rb A K h) x₁ (cbL u)) ∧
        (sysJ (h + 1) s J (A.γ / 80) hr').NB x (fun ω => (((P.MH h lam (F (ordO ω)) u u' - P.MH h lam (F ω₀) u u') -
            (P.fmK h (stK K₁ J (kapO ω)) (Y (ordO ω) (kapO ω)) w (S (kapO ω)) u u' - P.fmK h (stK K₁ J (kapO ω)) (Y ω₀ (kapO ω)) w (S (kapO ω)) u u') : ℝ) : ℂ))
          (ε₂ * Real.exp (-(6 / 5 * A.γ) * (NewLeanP5.dT (cbL u) (cbL u') : ℝ)) / DeP.phi A.γ (P.Rb A K h) x₁ (cbL u))) ∧
      ∀ q : Si (side M (h + 1)), (NewLeanP5.dT q x₁ : ℝ) < P.Rb A K h → ∀ U : Finset (Si (side M (h + 1))), U.Nonempty → ∀ η : Lb (side M h) → ℝ, (∀ u, |η u| ≤ P.PP h) → ∀ x, prj g.N (h + 1) x = q →
        (sysJ (h + 1) s J (A.γ / 80) hr').NB x (VeP.Mix (VeP.cbh M h) U (fun η ω => ((P.RH h lam (F (ordO ω)) q η - VeP.Rq P h (stK K₁ J (kapO ω)) (Y (ordO ω) (kapO ω)) w q η : ℝ) : ℂ)) η) (lm ^ U.card * VeP.Eb P A h q U η / DeP.phi A.γ (P.Rb A K h) x₁ q)

namespace DeP

open NewLeanP5 (cd dT)

section
variable [LamR]
variable {P : RPar g} {A : RBase} {K cR : ℝ} {h : ℕ} {K₁ J : Fam g} {w : Wd M} {s : Sys (Si (side M g.N))}

/-- all sites near `x₁` are live, for every state. -/
theorem live_ball (hK : 1 ≤ K) (hP : P.Good A K cR 1) (hh : h < g.N) (hF : IsFam g (K₁ ∪ J)) {x₁ : Si (side M (h + 1))} (hx : ∀ c ∈ J, x₁ ∉ ovW (h + 1) c) (hfar : ∀ z ∈ RR K₁ h, P.rh h ≤ dT (bl (n := side M h) x₁) z) (hrh : 25 ≤ P.rh h)
    {q : Si (side M (h + 1))} (hq : dT q x₁ ≤ 4 * P.rh h) (k : ↥J → Bool) : q ∉ HO (stK K₁ J k) h := by
  intro h1
  have h2 : 5 * dT (bl (n := side M h) q) (bl (n := side M h) x₁) ≤ dT q x₁ + 4 := GeP.dT_down (n := side M h) q x₁
  have h3 : dT (bl (n := side M h) q) (bl (n := side M h) x₁) ≤ P.rh h := by omega
  rw [GeP.HO_union (VeP.fam_sub hF (VeP.stK_sub K₁ J k)) hh, Finset.mem_biUnion] at h1
  obtain ⟨c, hc, hqc⟩ := h1
  rcases VeP.mem_stK.1 hc with h4 | ⟨h4, -⟩
  · have h5 : q ∈ HO K₁ h := VeP.HO_mono (VeP.fam_sub hF Finset.subset_union_left) (Finset.singleton_subset_iff.2 h4) hh hqc
    have h6 := hfar _ ((UnR.mem_HO_iff K₁ hh q).1 h5)
    rw [MiP.dT_comm] at h6
    omega
  · have h5 : q ∈ ovR (h + 1) c := TyR.ho_ovR c hh hqc
    have h6 : bl (n := side M h) q ∈ ovR h c := Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 h5).2⟩
    have h7 := TyR.geo1d hK hP hh.le (q := bl (n := side M h) x₁) (fun h8 => hx c h4 (VeP.mem_ovW.2 (show up M (h + 1) x₁ ∈ _ from (VeP.mem_ovW (h := h) (x := bl (n := side M h) x₁)).1 h8))) h3 h6
    rw [MiP.dT_self] at h7
    omega

/-- the shift vanishes near `x₁`. -/
theorem shift_ball (hK : 1 ≤ K) (hP : P.Good A K cR 1) (hh : h < g.N) (hF : IsFam g (K₁ ∪ J)) {x₁ : Si (side M (h + 1))} (hx : ∀ c ∈ J, x₁ ∉ ovW (h + 1) c) (hfar : ∀ z ∈ RR K₁ h, P.rh h ≤ dT (bl (n := side M h) x₁) z) (hrh : 25 ≤ P.rh h)
    {u : Lb (side M h)} (hu : dT (cbL u) x₁ + P.rh (h + 1) / 3 ≤ 4 * P.rh h) (k : ↥J → Bool) (y : Yy (side M h)) : P.shf h (stK K₁ J k) y w u = 0 := by
  refine Finset.sum_eq_zero fun c hc => ?_
  unfold RPar.sh1
  split_ifs with h1 h2
  · exfalso
    obtain ⟨z, hz, hd⟩ := h2
    have h3 : dT z x₁ ≤ dT (cbL u) z + dT (cbL u) x₁ := (MiP.dT_tri z (cbL u) x₁).trans (le_of_eq (congrArg (· + _) (MiP.dT_comm z (cbL u))))
    have hu' : dT (cbL u) x₁ + P.rh (h + 1) / 3 ≤ 4 * P.rh h := hu
    have hd' : dT (cbL u) z ≤ P.rh (h + 1) / 3 := hd
    have h4 : dT z x₁ ≤ 4 * P.rh h := h3.trans (by linarith)
    exact live_ball hK hP hh hF hx hfar hrh (q := z) h4 k (VeP.HO_mono (VeP.fam_sub hF (VeP.stK_sub K₁ J k)) (Finset.singleton_subset_iff.2 hc) hh hz)
  · rfl
  · rfl

theorem Rb_num (hγ : 0 < A.γ) (hγ1 : A.γ ≤ 1) (hK : 1000 ≤ K) (hKγ : 1000 ≤ A.γ * K) (hP : P.Good A K cR 1) (hh : h < g.N) (hL : 1000 ≤ P.LL (h + 1)) : P.Rb A K h ≤ 6 / 5 * P.rh h := by
  have h1 := (rad_num hγ hγ1 hK (by linarith) hP hh hL).1
  have h2 : 100 / A.γ ≤ K / 10 := by rw [div_le_div_iff₀ hγ (by norm_num)]; linarith
  have h3 : 100 / A.γ * P.LL (h + 1) ≤ K / 10 * P.LL (h + 1) := mul_le_mul_of_nonneg_right h2 (by linarith)
  unfold RPar.Rb
  linarith
end

end DeP

open DeP in
/-- **the hole-free side and the agreement near `x₁`, from the two statements.** -/
theorem nearHol_of [LamR] (H1 : HolSide) (H2 : NearCmp) : NearHol := by
  intro δ Mc gM k h1 h2 h3 h4 h5 h6 h7
  obtain ⟨cH₁, CH₁, ν₁, a1, a2, a3, a4, γ₀, a5, H1⟩ := H1 δ Mc gM k h1 h2 h3 h4 h5 h6 h7
  obtain ⟨cH₂, CH₂, ν₂, b1, b2, b3, b4, γ₁, b5, H2⟩ := H2 δ Mc gM k h1 h2 h3 h4 h5 h6 h7
  refine ⟨cH₁, max CH₁ CH₂, min ν₁ ν₂, a1, a2, a3.trans (le_max_left _ _), lt_min a4 b4, min (min γ₀ γ₁) 1, lt_min (lt_min a5 b5) one_pos, fun A e1 e2 e3 e4 e5 e6 lm ε₂ e7 e8 => ?_⟩
  have g1 : A.γ ≤ γ₀ := e6.trans ((min_le_left _ _).trans (min_le_left _ _))
  have g2 : A.γ ≤ γ₁ := e6.trans ((min_le_left _ _).trans (min_le_right _ _))
  have g3 : A.γ ≤ 1 := e6.trans (min_le_right _ _)
  have hγ := e1.γ_pos
  obtain ⟨Cd, K₀, k1, k2, H1⟩ := H1 A e1 e2 e3 e4 e5 g1 lm ε₂ e7 e8
  obtain ⟨_, K₁', _, l2, H2⟩ := H2 A e1 e2 e3 e4 e5 g2 lm ε₂ e7 e8
  have hgi : 0 < 1000 / A.γ := by positivity
  refine ⟨Cd, max (max K₀ K₁') (1000 + 1000 / A.γ), k1, k2.trans ((le_max_left _ _).trans (le_max_left _ _)), fun K hK => ?_⟩
  have hK2 := (le_max_right _ _).trans hK
  have hK1000 : 1000 ≤ K := by linarith
  have hKγ : 1000 ≤ A.γ * K := by
    have h1 : 1000 / A.γ ≤ K := by linarith
    rw [div_le_iff₀ hγ] at h1; linarith
  have hK1 : 1 ≤ K := by linarith
  obtain ⟨cR₀, k3, H1⟩ := H1 K (((le_max_left _ _).trans (le_max_left _ _)).trans hK)
  obtain ⟨cR₁, l3, H2⟩ := H2 K (((le_max_right _ _).trans (le_max_left _ _)).trans hK)
  refine ⟨min cR₀ cR₁, lt_min k3 l3, fun cR hcR hcR' => ?_⟩
  obtain ⟨η₀, k4, H1⟩ := H1 cR hcR (hcR'.trans (min_le_left _ _))
  obtain ⟨η₁, l4, H2⟩ := H2 cR hcR (hcR'.trans (min_le_right _ _))
  have hη : 0 < min (min η₀ η₁) (1 / 1000) := lt_min (lt_min k4 l4) (by norm_num)
  refine ⟨min (min η₀ η₁) (1 / 1000), hη, fun M κ _ g P hP => ?_⟩
  replace H1 := H1 M κ g P (TyR.Good_mono hη ((min_le_left _ _).trans (min_le_left _ _)) hP)
  replace H2 := H2 M κ g P (TyR.Good_mono hη ((min_le_left _ _).trans (min_le_right _ _)) hP)
  have hη3 : min (min η₀ η₁) (1 / 1000 : ℝ) ≤ 1 / 1000 := min_le_right _ _
  have hP1 : P.Good A K cR 1 := TyR.Good_mono hη (hη3.trans (by norm_num)) hP
  intro h hh hI K₁ J w s r hr Y hF hdis hs hY x₁ hx₁ hfar lam F hRf ω₀ hr'
  have B := AdS.bn hK1 hη (by linarith) hP hh
  have hL := B.L1
  have hrr := B.rr
  have hrh : 25 ≤ P.rh h := by
    have h1 : (3000 : ℝ) ≤ P.rh (h + 1) := le_trans (by nlinarith) B.rlo
    have h2 : 3000 ≤ P.rh (h + 1) := by exact_mod_cast h1
    omega
  have hRb := Rb_num hγ g3 hK1000 hKγ hP1 hh hL
  obtain ⟨c1, c2, c3, r1, r2, i1, i2, i3⟩ := H1 h hh s (TyR.sys_fst hs.2) lam F ⟨fun ω => (hRf.rf ω).crit, fun ω => (hRf.rf ω).real, hRf.bd⟩ ω₀
  obtain ⟨n1, n2⟩ := H2 h hh hI K₁ J w s r hr Y hF hdis hs hY x₁ hx₁ hfar lam F hRf ω₀ hr'
  have hyy : ∀ y : Lb (side M h) → ℝ, 0 ≤ y ⬝ᵥ y := fun y => Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hE : ∀ (C ν d : ℝ), 0 ≤ d → 0 ≤ C → C ≤ max CH₁ CH₂ → min ν₁ ν₂ ≤ ν → C * Real.exp (-ν * d) ≤ max CH₁ CH₂ * Real.exp (-(min ν₁ ν₂) * d) := fun C ν d hd hC h1 h2 =>
    mul_le_mul h1 (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith) hd)) (Real.exp_pos _).le (hC.trans h1)
  have hnear : ∀ q : Si (side M (h + 1)), (NewLeanP5.dT q x₁ : ℝ) < P.Rb A K h → 5 * NewLeanP5.dT q x₁ ≤ 6 * P.rh h := fun q hq => by
    have h1 : (5 : ℝ) * NewLeanP5.dT q x₁ ≤ 6 * P.rh h := by linarith
    exact_mod_cast h1
  refine ⟨fun ω => P.MH h lam (F ω), fun q η ω => P.RH h lam (F ω) q η, fun η ω => (P.p.wgF h (P.p.WW P.μ₀ (h + 1)) (F ω) (LaP.Ro (n := side M h) (P.phR h lam (F ω)) η)).re, ⟨?_, ?_, c3, r1, r2, ?_, ?_, ?_, n2⟩, i1, i2, fun η ω => ?_⟩
  · exact ⟨c1.1, c1.2.1, fun y => (c1.2.2 y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hyy y))⟩
  · exact fun u u' => (c2 u u').trans (hE _ _ _ (Nat.cast_nonneg _) (by linarith) (le_max_left _ _) (min_le_left _ _))
  · intro q hq
    have h1 := hnear q hq
    have hsum : ∀ (u : Lb (side M h)) (q : Si (side M (h + 1))), cbL u = q → 5 * NewLeanP5.dT q x₁ ≤ 6 * P.rh h → NewLeanP5.dT (cbL u : Si (side M (h + 1))) x₁ + P.rh (h + 1) / 3 ≤ 4 * P.rh h := fun u q hu h1 => by
      have h2 : NewLeanP5.dT q x₁ + P.rh (h + 1) / 3 ≤ 4 * P.rh h := by omega
      subst hu; exact h2
    exact ⟨live_ball hK1 hP1 hh hF hx₁ hfar hrh (show NewLeanP5.dT q x₁ ≤ 4 * P.rh h by omega), fun k u hu => shift_ball hK1 hP1 hh hF hx₁ hfar hrh (hsum u q hu h1) k _⟩
  · intro u u' hu x hx
    refine (n1 u u' hu x hx).1.mono (div_le_div_of_nonneg_right (hE _ _ _ (Nat.cast_nonneg _) (by linarith) (le_max_right _ _) (min_le_right _ _)) (zero_le_one.trans (phi_ge hγ.le _ _)))
  · exact fun u u' hu x hx => (n1 u u' hu x hx).2
  · exact Complex.ext (by simp) (by rw [Complex.ofReal_im]; exact (i3 η ω).symm)

end

end PaperLean


namespace PaperLean

/-- **L8 from the two statements on the hole-free side.** -/
theorem densReg_two [LamR] (hFo : FormFl) (hSh : ShiftBd) (hGr : GradBd) (hHo : HolSide) (hNe : NearCmp) : DensReg := densReg_of hFo hSh hGr (nearHol_of hHo hNe) densFold

end PaperLean

#print axioms PaperLean.densReg1
#print axioms PaperLean.densFold
#print axioms PaperLean.densReg_two
