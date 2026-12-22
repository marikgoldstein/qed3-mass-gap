import PaperIndG
import PaperTayRProof
import PaperStepVProof
import PaperAdmProof

/-!
# L7: the vertices of one step near removed regions

Proof of `VertBd` of `PaperIndF`: `vertBd (hReg : RegLaw) (hSh : ShiftBd) (hGr : GradBd) : VertBd`. (`AdmStepN` and `TayReg` are proved in the library; `HoleInv` and `FormFl` are not needed: the energy `eL` is invariant under gauge functions for all configurations, see `eL_gY`, and the form enters only as the matrix of second derivatives.)

1. `vert_mk` : vertices from one function `R q` of the labels for every cube `q`: the mixed differences `Mix` of `R q` over sets of cubes, sorted by the vertices of a short network. Labels outside the window are put to 0 (`clip`), so the bound holds for all labels.
2. `C2`, `T2`, `ser_C2` : first and second derivatives at 0 of a power series; `sq_aff` : of a square of an affine function (the kernels).
3. `Rq = RW + RM + RG + RT` : interactions, energies minus the Taylor polynomial of order 2 of `eL`, the first order at the shift, the terms taken out before; `Rq_sum` : the exponent is the form plus the sum of `Rq` (exact identity).
4. `mix0`, `labS_bd`, `step_adm`, `sw_bd` : mixed differences from one switch for every cube (`AdmStepN` and the induction statement at the height `h+1`).
5. `eL_gY`, `st_HO'`, `held_const` : gauge invariance of `eL`; what does not depend on the states of the regions; the finest level near the violated elements.
6. `t3_bd` : the orders at least 3 of `eL`.
7. `partW`, `partM`, `partG`, `partT` : the bounds of the four parts at a cube that is not over the regions of `J`; `core_all` : at every cube (a region over the cube is fixed, on or off).
8. `sml_of` : the numbers; `vertBd`.
-/

set_option autoImplicit false

open Finset MeasureTheory Matrix
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

namespace VeP

/-! ## vertices from one function for every cube -/

section
variable {Q' Q L : Type} [Fintype Q] [Fintype L]

/-- the labels over the cubes of `U`, the others put to `0`. -/
def cut (cb : L → Q) (U : Finset Q) (η : L → ℝ) : L → ℝ := fun u => if cb u ∈ U then η u else 0

/-- the mixed difference over the cubes of `U`. -/
def Mix (cb : L → Q) (U : Finset Q) {Ω : Type} (f : (L → ℝ) → Ω → ℂ) (η : L → ℝ) (ω : Ω) : ℂ := ∑ U' ∈ U.powerset, (-1 : ℂ) ^ (U.card - U'.card) * f (cut cb U' η) ω

/-- labels outside the window are put to `0`. -/
def clip (P : ℝ) (η : L → ℝ) : L → ℝ := fun u => if |η u| ≤ P then η u else 0

/-- the network from `q` to the cubes of `U`. -/
abbrev nq (d : Q → Q → ℕ) (q : Q) (U : Finset Q) : ℕ := netp d (fun z : Q => ({z} : Finset Q)) q U

theorem cut_le {cb : L → Q} {P : ℝ} (hP : 0 ≤ P) (U : Finset Q) {η : L → ℝ} (h : ∀ u, |η u| ≤ P) (u : L) : |cut cb U η u| ≤ P := by
  unfold cut; split_ifs
  · exact h u
  · rw [abs_zero]; exact hP

theorem cut_univ (cb : L → Q) (η : L → ℝ) : cut cb univ η = η := by funext u; simp [cut]
theorem cut_empty (cb : L → Q) (η : L → ℝ) : cut cb ∅ η = 0 := by funext u; simp [cut]

theorem clip_le {P : ℝ} (hP : 0 ≤ P) (η : L → ℝ) (u : L) : |clip P η u| ≤ P := by
  unfold clip; split_ifs with h
  · exact h
  · rw [abs_zero]; exact hP

theorem clip_abs (P : ℝ) (η : L → ℝ) (u : L) : |clip P η u| ≤ |η u| := by
  unfold clip; split_ifs
  · exact le_rfl
  · rw [abs_zero]; exact abs_nonneg _

theorem clip_eq {P : ℝ} {η : L → ℝ} (h : ∀ u, |η u| ≤ P) : clip P η = η := funext fun u => ite_eq_left (h u)

theorem clip_meas (P : ℝ) : Measurable (clip (L := L) P) :=
  measurable_pi_iff.2 fun u => Measurable.ite (measurableSet_le (measurable_pi_apply u).abs measurable_const) (measurable_pi_apply u) measurable_const

theorem cut_meas (cb : L → Q) (U : Finset Q) : Measurable (cut cb U) :=
  measurable_pi_iff.2 fun u => by
    unfold cut
    by_cases h : cb u ∈ U
    · simp only [h, ite_true]; exact measurable_pi_apply u
    · simp only [h, ite_false]; exact measurable_const

theorem Mix_add {cb : L → Q} {U : Finset Q} {Ω : Type} (f f' : (L → ℝ) → Ω → ℂ) (η : L → ℝ) (ω : Ω) : Mix cb U (fun η ω => f η ω + f' η ω) η ω = Mix cb U f η ω + Mix cb U f' η ω := by
  simp only [Mix, mul_add, Finset.sum_add_distrib]

theorem Mix_const {cb : L → Q} {U : Finset Q} (hU : U.Nonempty) {Ω : Type} (f : Ω → ℂ) (η : L → ℝ) (ω : Ω) : Mix cb U (fun _ ω => f ω) η ω = 0 := by
  obtain ⟨z, hz⟩ := hU
  exact NeP.alt_zero U (fun _ => f ω) z hz fun _ _ _ => rfl

/-- a function that does not depend on the labels over one cube of `U`. -/
theorem Mix_zero {cb : L → Q} {U : Finset Q} {z : Q} (hz : z ∈ U) {Ω : Type} {f : (L → ℝ) → Ω → ℂ} {η : L → ℝ} {ω : Ω} (h : ∀ S ⊆ U, f (cut cb (insert z S) η) ω = f (cut cb S η) ω) : Mix cb U f η ω = 0 :=
  NeP.alt_zero U (fun S => f (cut cb S η) ω) z hz fun S hS _ => h S hS

theorem Mix_sum {cb : L → Q} {U : Finset Q} {Ω ι : Type} (J : Finset ι) (f : ι → (L → ℝ) → Ω → ℂ) (η : L → ℝ) (ω : Ω) : Mix cb U (fun η ω => ∑ i ∈ J, f i η ω) η ω = ∑ i ∈ J, Mix cb U (f i) η ω := by
  simp only [Mix, Finset.mul_sum]
  exact Finset.sum_comm

theorem Mix_congr {cb : L → Q} {U : Finset Q} {Ω : Type} {f f' : (L → ℝ) → Ω → ℂ} {η : L → ℝ} {ω : Ω} (h : ∀ S ⊆ U, f (cut cb S η) ω = f' (cut cb S η) ω) : Mix cb U f η ω = Mix cb U f' η ω :=
  Finset.sum_congr rfl fun S hS => by rw [h S (Finset.mem_powerset.1 hS)]

theorem sum_abs_nn (S : Finset L) (η : L → ℝ) : 0 ≤ ∑ u ∈ S, |η u| := Finset.sum_nonneg fun _ _ => abs_nonneg _

end

/-- **vertices from functions `R q`** whose mixed differences are small and decay in the network. -/
theorem vert_mk {κ₁ ε σ β : ℝ} (hκ : 0 < κ₁) (hε : 0 < ε) (hσ : 0 ≤ σ) (hβ : 3 * σ < β) : ∃ lam₀ : ℝ, 0 < lam₀ ∧ ∀ (Q' Q L : Type) [Fintype Q] [Fintype L] (d : Q → Q → ℕ) (cb : L → Q), Cubes Q d → ∀ (S : Sys Q') (pr : Q' → Q),
    (∀ q q' (F : S.Om → ℂ) (B : ℝ), (∀ x, pr x = q' → S.NB x F B) → ∀ x, pr x = q → S.NB x F (Real.exp (σ * (d q q' : ℝ)) * B)) → ∀ (P lam : ℝ), 0 < P → 0 ≤ lam → lam ≤ lam₀ →
      ∀ R : Q → (L → ℝ) → S.Om → ℂ, (∀ q (φ : (L → ℝ) → (L → ℝ)), Measurable φ → (∀ η u, |φ η u| ≤ P) → ∀ ω, Measurable fun η => R q (φ η) ω) →
        (∀ q (U : Finset Q), U.Nonempty → ∀ η : L → ℝ, (∀ u, |η u| ≤ P) → ∀ x, pr x = q → S.NB x (Mix cb U (R q) η) (lam ^ U.card * Real.exp (-β * (nq d q U : ℝ)) * (P⁻¹ * ∑ u ∈ labs cb U, |η u|))) →
          ∃ (V : Finset Q → (L → ℝ) → S.Om → ℂ) (vb : Finset Q → ℝ) (len : Finset Q → ℕ),
            GOK vb len d σ κ₁ P ε ∧ (∀ η ω, V ∅ η ω = 0) ∧ (∀ B ω, ReadsL (labs cb B) fun η => V B η ω) ∧ (∀ B ω, Measurable fun η => V B η ω) ∧
            (∀ B, B.Nonempty → ∃ q ∈ B, ∀ x, pr x = q → ∀ η : L → ℝ, S.NB x (V B η) (vb B * ∑ u ∈ labs cb B, |η u|)) ∧
            ∀ η : L → ℝ, (∀ u, |η u| ≤ P) → ∀ ω, ∑ B, V B η ω = ∑ q, (R q η ω - R q 0 ω) := by
  set τ : ℝ := (β - 3 * σ) / 2 with hτ
  have hτ0 : 0 < τ := by rw [hτ]; linarith
  obtain ⟨Kn, hKn, hNS⟩ := netSum τ hτ0
  set C : ℝ := Real.exp κ₁ * (2 * (Real.exp (2 * κ₁) * Kn)) * (ToP.Ssh τ + 1) with hC
  have hS0 := ToP.Ssh_nonneg τ
  have hC0 : 0 < C := by positivity
  refine ⟨min (1 / (2 * (Real.exp (2 * κ₁) * Kn))) (ε / C), lt_min (by positivity) (by positivity), fun Q' Q L _ _ d cb hQ S pr hmv P lam hP hl0 hl R hm hb => ?_⟩
  have hl1 : lam * Real.exp (2 * κ₁) * ((1 : ℕ) : ℝ) * Kn ≤ 1 / 2 := by
    have := hl.trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at this; push_cast; linarith
  have hl2 : lam * C ≤ ε := by
    have := hl.trans (min_le_right _ _)
    rwa [le_div_iff₀ hC0] at this
  obtain ⟨A, G, hA, hG⟩ := SeP.nets steinerRed (fun z : Q => z) hQ
  -- the sets of cubes with a given set of vertices
  let Fs : Finset Q → Q → Finset (Finset Q) := fun B q => univ.filter fun U => U.Nonempty ∧ A q U = B
  have hFs : ∀ B q U, U ∈ Fs B q ↔ U.Nonempty ∧ A q U = B := fun B q U => by simp [Fs]
  let sz : Q → Finset Q → ℝ := fun q U => lam ^ U.card * Real.exp (-β * (nq d q U : ℝ)) * P⁻¹
  have hsz : ∀ q U, 0 ≤ sz q U := fun q U => by positivity
  let vb : Finset Q → ℝ := fun B => ∑ q, ∑ U ∈ Fs B q, Real.exp (σ * (nq d q U : ℝ)) * sz q U
  have hvb : ∀ B, 0 ≤ vb B := fun B => Finset.sum_nonneg fun q _ => Finset.sum_nonneg fun U _ => mul_nonneg (Real.exp_pos _).le (hsz q U)
  have hsub : ∀ {B q U}, U ∈ Fs B q → labs cb U ⊆ labs cb B := fun {B q U} hU u hu => by
    obtain ⟨-, h⟩ := (hFs B q U).1 hU
    rw [SeP.mem_labs] at hu ⊢
    rw [← h]; exact (hA q U).2.1 _ hu
  refine ⟨fun B η ω => ∑ q, ∑ U ∈ Fs B q, Mix cb U (R q) (clip P η) ω, vb, fun B => ∑ e ∈ G B, d e.1 e.2, ⟨hvb, fun B hB => ⟨G B, (hG B hB).1, le_rfl, (hG B hB).2⟩, fun x => ?_⟩, fun η ω => ?_, fun B ω η η' h => ?_, fun B ω => ?_, fun B hB => ?_, fun η hη ω => ?_⟩
  · -- the sum of the sizes
    have h1 : ∀ B ∈ univ.filter (fun B : Finset Q => x ∈ B), P * vb B * Real.exp (κ₁ * (B.card : ℝ) + 2 * σ * ((∑ e ∈ G B, d e.1 e.2 : ℕ) : ℝ)) ≤
        ∑ q, ∑ U ∈ Fs B q, Real.exp κ₁ * Real.exp (-τ * (d x q : ℝ)) * ((lam * Real.exp (2 * κ₁)) ^ U.card * Real.exp (-τ * (nq d q U : ℝ))) := fun B hB => by
      have hxB := (Finset.mem_filter.1 hB).2
      show P * (∑ q, ∑ U ∈ Fs B q, Real.exp (σ * (nq d q U : ℝ)) * sz q U) * _ ≤ _
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_le_sum fun q _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_le_sum fun U hU => ?_
      obtain ⟨hU1, hU2⟩ := (hFs B q U).1 hU
      obtain ⟨a1, a2, a3, a4, a5⟩ := hA q U
      rw [hU2] at a3 a4 a5
      have hn0 : (0 : ℝ) ≤ (nq d q U : ℝ) := Nat.cast_nonneg _
      have b3 : (d x q : ℝ) ≤ nq d q U := by rw [hQ.symm]; exact_mod_cast a3 x hxB
      have b4 : (B.card : ℝ) ≤ 2 * U.card + 1 := by exact_mod_cast a4
      have b5 : ((∑ e ∈ G B, d e.1 e.2 : ℕ) : ℝ) ≤ nq d q U := by exact_mod_cast a5
      have e1 : (lam * Real.exp (2 * κ₁)) ^ U.card = lam ^ U.card * Real.exp (2 * κ₁ * U.card) := by
        rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
      rw [e1]
      have e2 : P * (Real.exp (σ * (nq d q U : ℝ)) * sz q U) = lam ^ U.card * (Real.exp (σ * (nq d q U : ℝ)) * Real.exp (-β * (nq d q U : ℝ))) := by
        show P * (_ * (lam ^ U.card * Real.exp (-β * (nq d q U : ℝ)) * P⁻¹)) = _
        field_simp
      rw [e2]
      have e3 : Real.exp (σ * (nq d q U : ℝ)) * Real.exp (-β * (nq d q U : ℝ)) * Real.exp (κ₁ * (B.card : ℝ) + 2 * σ * ((∑ e ∈ G B, d e.1 e.2 : ℕ) : ℝ)) ≤
          Real.exp κ₁ * Real.exp (-τ * (d x q : ℝ)) * (Real.exp (2 * κ₁ * U.card) * Real.exp (-τ * (nq d q U : ℝ))) := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have c1 := mul_le_mul_of_nonneg_left b4 hκ.le
        have c2 := mul_le_mul_of_nonneg_left b5 (show 0 ≤ 2 * σ by linarith)
        have c3 := mul_le_mul_of_nonneg_left b3 hτ0.le
        have c4 : β = 3 * σ + 2 * τ := by rw [hτ]; ring
        rw [c4]; nlinarith
      calc _ = lam ^ U.card * (Real.exp (σ * (nq d q U : ℝ)) * Real.exp (-β * (nq d q U : ℝ)) * Real.exp (κ₁ * (B.card : ℝ) + 2 * σ * ((∑ e ∈ G B, d e.1 e.2 : ℕ) : ℝ))) := by ring
        _ ≤ lam ^ U.card * _ := mul_le_mul_of_nonneg_left e3 (by positivity)
        _ = _ := by ring
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_comm]
    have h2 : ∀ q, ∑ B ∈ univ.filter (fun B : Finset Q => x ∈ B), ∑ U ∈ Fs B q, Real.exp κ₁ * Real.exp (-τ * (d x q : ℝ)) * ((lam * Real.exp (2 * κ₁)) ^ U.card * Real.exp (-τ * (nq d q U : ℝ))) ≤
        Real.exp κ₁ * Real.exp (-τ * (d x q : ℝ)) * (2 * (lam * Real.exp (2 * κ₁) * ((1 : ℕ) : ℝ) * Kn)) := fun q => by
      have h3 := (hNS d (fun z : Q => ({z} : Finset Q)) 1 0 (lam * Real.exp (2 * κ₁)) hQ (fun z => Finset.singleton_nonempty _) (fun z => by
        refine le_of_eq (Finset.card_eq_one.2 ⟨z, ?_⟩); ext w; simp [eq_comm]) (fun _ _ _ _ _ _ _ => Nat.zero_le _) (by positivity) (by simpa using hl1)).1 q
      have h4 : ∑ B ∈ univ.filter (fun B : Finset Q => x ∈ B), ∑ U ∈ Fs B q, (lam * Real.exp (2 * κ₁)) ^ U.card * Real.exp (-τ * (nq d q U : ℝ)) ≤
          ∑ U ∈ (univ : Finset (Finset Q)).filter (fun U => U.Nonempty), (lam * Real.exp (2 * κ₁)) ^ U.card * Real.exp (-τ * (nq d q U : ℝ)) := by
        refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun B _ _ => Finset.sum_nonneg fun U _ => by positivity).trans (le_of_eq ?_)
        have e : ∀ B, Fs B q = ((univ : Finset (Finset Q)).filter (fun U => U.Nonempty)).filter (fun U => A q U = B) := fun B => by
          rw [Finset.filter_filter]
        simp only [e]
        exact Finset.sum_fiberwise _ _ _
      simp only [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (h4.trans h3) (by positivity)
    refine (Finset.sum_le_sum fun q _ => h2 q).trans ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    have h5 := ToP.shell hQ hτ0 x
    calc _ ≤ Real.exp κ₁ * ToP.Ssh τ * (2 * (lam * Real.exp (2 * κ₁) * ((1 : ℕ) : ℝ) * Kn)) := by gcongr
      _ ≤ lam * C := by
        rw [hC]; push_cast
        have : 0 ≤ lam * (Real.exp κ₁ * (2 * (Real.exp (2 * κ₁) * Kn))) := by positivity
        nlinarith
      _ ≤ ε := hl2
  · refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun U hU => absurd ((hFs ∅ q U).1 hU).2 (Finset.ne_empty_of_mem (hA q U).1)
  · refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun U hU => Finset.sum_congr rfl fun U' hU' => ?_
    replace hU' := Finset.mem_powerset.1 hU'
    have : cut cb U' (clip P η) = cut cb U' (clip P η') := by
      funext u
      unfold cut clip
      split_ifs with h1 h2 h3 h3
      · exact h u (hsub hU (SeP.mem_labs.2 (hU' h1)))
      · rw [h u (hsub hU (SeP.mem_labs.2 (hU' h1)))] at h2; exact absurd h2 h3
      · rw [h u (hsub hU (SeP.mem_labs.2 (hU' h1)))] at h2; exact absurd h3 h2
      · rfl
      · rfl
    rw [this]
  · refine Finset.measurable_sum _ fun q _ => Finset.measurable_sum _ fun U _ => Finset.measurable_sum _ fun U' _ => Measurable.const_mul ?_ _
    exact hm q (fun η => cut cb U' (clip P η)) ((cut_meas cb U').comp (clip_meas P)) (fun η => cut_le hP.le U' (clip_le hP.le η)) ω
  · obtain ⟨q₀, hq₀⟩ := hB
    refine ⟨q₀, hq₀, fun x hx η => ?_⟩
    refine (Sys.NB.sum univ fun q _ => Sys.NB.sum (Fs B q) (B := fun U => Real.exp (σ * (nq d q U : ℝ)) * sz q U * ∑ u ∈ labs cb B, |η u|) fun U hU => ?_).mono (le_of_eq ?_)
    · obtain ⟨hU1, hU2⟩ := (hFs B q U).1 hU
      have h1 := hmv q₀ q _ _ (hb q U hU1 (clip P η) (clip_le hP.le η)) x hx
      refine h1.mono ?_
      have a3 : (d q₀ q : ℝ) ≤ nq d q U := by rw [hQ.symm]; exact_mod_cast (hA q U).2.2.1 q₀ (hU2 ▸ hq₀)
      have h2 : ∑ u ∈ labs cb U, |clip P η u| ≤ ∑ u ∈ labs cb B, |η u| :=
        (Finset.sum_le_sum fun u _ => clip_abs P η u).trans (Finset.sum_le_sum_of_subset_of_nonneg (hsub hU) fun _ _ _ => abs_nonneg _)
      have h3 := sum_abs_nn (labs cb U) (clip P η)
      calc _ = Real.exp (σ * (d q₀ q : ℝ)) * (sz q U * ∑ u ∈ labs cb U, |clip P η u|) := by simp only [sz]; ring
        _ ≤ Real.exp (σ * (nq d q U : ℝ)) * (sz q U * ∑ u ∈ labs cb B, |η u|) := mul_le_mul (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left a3 hσ)) (mul_le_mul_of_nonneg_left h2 (hsz q U)) (mul_nonneg (hsz q U) h3) (Real.exp_pos _).le
        _ = _ := by ring
    · simp only [← Finset.sum_mul]; rfl
  · dsimp only
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    have e : ∀ B, Fs B q = ((univ : Finset (Finset Q)).filter (fun U => U.Nonempty)).filter (fun U => A q U = B) := fun B => by
      rw [Finset.filter_filter]
    simp only [e]
    rw [Finset.sum_fiberwise, clip_eq hη]
    have h1 := NeP.moebius (univ : Finset Q) fun U' => R q (cut cb U' η) ω
    rw [Finset.powerset_univ] at h1
    have h2 : ∑ U ∈ (univ : Finset (Finset Q)), Mix cb U (R q) η ω = R q η ω := by
      have := h1; simp only [cut_univ] at this; exact this
    have h3 : (univ : Finset (Finset Q)).filter (fun U => U.Nonempty) = univ.erase ∅ := by
      ext U; simp [Finset.nonempty_iff_ne_empty]
    rw [h3, ← h2, ← Finset.add_sum_erase univ (fun U => Mix cb U (R q) η ω) (Finset.mem_univ ∅)]
    have h4 : Mix cb ∅ (R q) η ω = R q 0 ω := by simp [Mix, cut_empty]
    rw [h4]; ring

/-- a function of the parameters of one system as a function of the parameters of another one. -/
theorem nb_emb {Q : Type} {s s' : Sys Q} (e : s'.I ↪ s.I) (ρ : s.Om → s'.Om) (hρ : ∀ ω ω' : s.Om, ∀ i, ω (e i) = ω' (e i) → ρ ω i = ρ ω' i) {x : Q} (hw : ∀ T : Finset s'.I, s.wt x (T.map e) ≤ s'.wt x T)
    {F : s'.Om → ℂ} {B : ℝ} (h : s'.NB x F B) : s.NB x (fun ω => F (ρ ω)) B := by
  obtain ⟨f, b, h1, h2, h3, h4⟩ := h
  refine ((Sys.NB.sum (s := s) (q := x) univ (F := fun T ω => f T (ρ ω)) (B := fun T => s'.wt x T * b T) fun T _ => ?_).congr fun ω => h3 (ρ ω)).mono h4
  refine (Sys.NB.of_reads x (T.map e) (h1 T).1 (fun ω ω' hω => (h1 T).2 _ _ fun i hi => hρ _ _ _ (hω _ (Finset.mem_map_of_mem e hi))) fun ω => h2 T _).mono (mul_le_mul_of_nonneg_right (hw T) (h1 T).1)

end VeP

end

end PaperLean

namespace PaperLean

noncomputable section

namespace VeP

/-! ## first and second derivatives at 0 -/

section
variable {L : Type} [Fintype L]

/-- twice differentiable at `0`. -/
structure C2 (f : (L → ℝ) → ℝ) : Prop where
  ev : ∀ᶠ y in nhds 0, DifferentiableAt ℝ f y
  two : DifferentiableAt ℝ (fderiv ℝ f) 0

/-- the Taylor polynomial of order 2 without its constant term. -/
def T2 (f : (L → ℝ) → ℝ) (η : L → ℝ) : ℝ := ∑ u, dv1 f u * η u + 1 / 2 * ∑ u, ∑ u', dv2 f u u' * (η u * η u')

theorem C2.congr {f f' : (L → ℝ) → ℝ} (h : C2 f) (e : ∀ η, f' η = f η) : C2 f' := by
  have : f' = f := funext e
  rw [this]; exact h

theorem C2.add {f f' : (L → ℝ) → ℝ} (h : C2 f) (h' : C2 f') : C2 (fun η => f η + f' η) ∧ (∀ u, dv1 (fun η => f η + f' η) u = dv1 f u + dv1 f' u) ∧ ∀ u u', dv2 (fun η => f η + f' η) u u' = dv2 f u u' + dv2 f' u u' := by
  have h1 : ∀ᶠ y in nhds 0, fderiv ℝ (fun η => f η + f' η) y = fderiv ℝ f y + fderiv ℝ f' y := by
    filter_upwards [h.ev, h'.ev] with y a b
    exact fderiv_fun_add a b
  have h2 : HasFDerivAt (fderiv ℝ (fun η => f η + f' η)) (fderiv ℝ (fderiv ℝ f) 0 + fderiv ℝ (fderiv ℝ f') 0) 0 :=
    (h.two.hasFDerivAt.add h'.two.hasFDerivAt).congr_of_eventuallyEq h1
  refine ⟨⟨?_, h2.differentiableAt⟩, fun u => ?_, fun u u' => ?_⟩
  · filter_upwards [h.ev, h'.ev] with y a b
    exact a.fun_add b
  · unfold dv1; rw [h1.self_of_nhds]; rfl
  · unfold dv2; rw [h2.fderiv]; rfl

theorem C2.const (c : ℝ) : C2 (fun _ : L → ℝ => c) ∧ (∀ u, dv1 (fun _ : L → ℝ => c) u = 0) ∧ ∀ u u', dv2 (fun _ : L → ℝ => c) u u' = 0 := by
  have h1 : fderiv ℝ (fun _ : L → ℝ => c) = fun _ => 0 := by funext y; exact fderiv_const_apply c
  refine ⟨⟨Filter.Eventually.of_forall fun y => differentiableAt_const _, by rw [h1]; exact differentiableAt_const _⟩, fun u => ?_, fun u u' => ?_⟩
  · unfold dv1; rw [h1]; rfl
  · unfold dv2; rw [h1, fderiv_const_apply]; rfl

theorem C2.sum {ι : Type} (J : Finset ι) {f : ι → (L → ℝ) → ℝ} (h : ∀ i ∈ J, C2 (f i)) : C2 (fun η => ∑ i ∈ J, f i η) ∧ (∀ u, dv1 (fun η => ∑ i ∈ J, f i η) u = ∑ i ∈ J, dv1 (f i) u) ∧ ∀ u u', dv2 (fun η => ∑ i ∈ J, f i η) u u' = ∑ i ∈ J, dv2 (f i) u u' := by
  induction J using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact C2.const 0
  | @insert i J hi ih =>
    obtain ⟨a1, a2, a3⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    obtain ⟨b1, b2, b3⟩ := (h i (Finset.mem_insert_self i J)).add a1
    simp only [Finset.sum_insert hi]
    exact ⟨b1, fun u => by rw [b2, a2], fun u u' => by rw [b3, a3]⟩

theorem T2_add {f f' : (L → ℝ) → ℝ} (h : C2 f) (h' : C2 f') (η : L → ℝ) : T2 (fun η => f η + f' η) η = T2 f η + T2 f' η := by
  obtain ⟨-, a2, a3⟩ := h.add h'
  simp only [T2, a2, a3, add_mul, Finset.sum_add_distrib, mul_add]; ring

theorem T2_sum {ι : Type} (J : Finset ι) {f : ι → (L → ℝ) → ℝ} (h : ∀ i ∈ J, C2 (f i)) (η : L → ℝ) : T2 (fun η => ∑ i ∈ J, f i η) η = ∑ i ∈ J, T2 (f i) η := by
  obtain ⟨-, a2, a3⟩ := C2.sum J h
  simp only [T2, a2, a3, Finset.sum_mul, Finset.mul_sum, Finset.sum_add_distrib]
  congr 1
  · exact Finset.sum_comm
  · calc _ = ∑ u, ∑ i ∈ J, ∑ u', 1 / 2 * (dv2 (f i) u u' * (η u * η u')) := Finset.sum_congr rfl fun u _ => Finset.sum_comm
      _ = _ := Finset.sum_comm

/-- a function that does not depend on one label. -/
theorem C2.indep {f : (L → ℝ) → ℝ} (h : C2 f) (u : L) (hf : ∀ η (t : ℝ), f (η + t • Pi.single u (1 : ℝ)) = f η) : dv1 f u = 0 ∧ ∀ u', dv2 f u u' = 0 ∧ dv2 f u' u = 0 := by
  have h1 : ∀ y, DifferentiableAt ℝ f y → fderiv ℝ f y (Pi.single u 1) = 0 := fun y hy => by
    have h2 : HasDerivAt (fun t : ℝ => f (y + t • Pi.single u (1 : ℝ))) (fderiv ℝ f y (Pi.single u 1)) 0 := by
      have h3 : HasDerivAt (fun t : ℝ => y + t • Pi.single u (1 : ℝ)) (Pi.single u (1 : ℝ)) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single u (1 : ℝ))).const_add y
      have h4 : HasFDerivAt f (fderiv ℝ f y) (y + (0 : ℝ) • Pi.single u (1 : ℝ)) := by simpa using hy.hasFDerivAt
      exact h4.comp_hasDerivAt 0 h3
    simp only [hf] at h2
    exact h2.unique (hasDerivAt_const _ _)
  refine ⟨h1 0 h.ev.self_of_nhds, fun u' => ⟨?_, ?_⟩⟩
  · have h2 : HasDerivAt (fun t : ℝ => fderiv ℝ f (0 + t • Pi.single u (1 : ℝ))) (fderiv ℝ (fderiv ℝ f) 0 (Pi.single u 1)) 0 := by
      have h3 : HasDerivAt (fun t : ℝ => (0 : L → ℝ) + t • Pi.single u (1 : ℝ)) (Pi.single u (1 : ℝ)) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single u (1 : ℝ))).const_add (0 : L → ℝ)
      have h4 : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) 0) ((0 : L → ℝ) + (0 : ℝ) • Pi.single u (1 : ℝ)) := by simpa using h.two.hasFDerivAt
      exact h4.comp_hasDerivAt 0 h3
    have h5 : ∀ t : ℝ, fderiv ℝ f (0 + t • Pi.single u (1 : ℝ)) = fderiv ℝ f 0 := fun t => by
      rw [← fderiv_comp_add_right]
      congr 1
      funext η; exact hf η t
    simp only [h5] at h2
    unfold dv2
    rw [h2.unique (hasDerivAt_const _ _)]; rfl
  · let ap : ((L → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (Pi.single u 1 : L → ℝ)
    have h2 : HasFDerivAt (fun y => fderiv ℝ f y (Pi.single u 1)) (ap.comp (fderiv ℝ (fderiv ℝ f) 0)) 0 :=
      (ap.hasFDerivAt (x := fderiv ℝ f 0)).comp (0 : L → ℝ) h.two.hasFDerivAt
    have h3 : HasFDerivAt (fun y => fderiv ℝ f y (Pi.single u 1)) (0 : (L → ℝ) →L[ℝ] ℝ) 0 :=
      (hasFDerivAt_const (0 : ℝ) (0 : L → ℝ)).congr_of_eventuallyEq (h.ev.mono fun y hy => h1 y hy)
    have h4 := congrArg (fun l : (L → ℝ) →L[ℝ] ℝ => l (Pi.single u' 1)) (h2.unique h3)
    exact h4

/-- the square of an affine function. -/
theorem sq_aff (c : ℝ) (l : (L → ℝ) →L[ℝ] ℝ) : C2 (fun η => (c + l η) ^ 2) ∧ ∀ η, T2 (fun η => (c + l η) ^ 2) η = (c + l η) ^ 2 - (c + l 0) ^ 2 := by
  have h1 : ∀ y, HasFDerivAt (fun η => (c + l η) ^ 2) ((2 * (c + l y)) • l) y := fun y => by
    have := (l.hasFDerivAt.const_add c (x := y)).pow 2
    refine this.congr_fderiv ?_
    ext v; simp; left; ring
  have h2 : fderiv ℝ (fun η => (c + l η) ^ 2) = fun y => (2 * (c + l y)) • l := funext fun y => (h1 y).fderiv
  have h3 : HasFDerivAt (fun y => (2 * (c + l y)) • l) (((2 : ℝ) • l).smulRight l) 0 := by
    exact ((l.hasFDerivAt.const_add c (x := (0 : L → ℝ))).const_mul 2).smul_const l
  have hl : ∀ η : L → ℝ, l η = ∑ u, l (Pi.single u 1) * η u := fun η => by
    conv_lhs => rw [show η = ∑ u, η u • Pi.single u (1 : ℝ) from (by funext v; simp [Finset.sum_apply, Pi.single_apply])]
    rw [map_sum]
    exact Finset.sum_congr rfl fun u _ => by rw [map_smul, smul_eq_mul, mul_comm]
  refine ⟨⟨Filter.Eventually.of_forall fun y => (h1 y).differentiableAt, by rw [h2]; exact h3.differentiableAt⟩, fun η => ?_⟩
  have e1 : ∀ u, dv1 (fun η => (c + l η) ^ 2) u = 2 * c * l (Pi.single u 1) := fun u => by
    unfold dv1; rw [h2]; simp
  have e2 : ∀ u u', dv2 (fun η => (c + l η) ^ 2) u u' = 2 * l (Pi.single u 1) * l (Pi.single u' 1) := fun u u' => by
    unfold dv2; rw [h2, h3.fderiv]; simp
  have e3 : ∑ u, ∑ u', 2 * l (Pi.single u 1) * l (Pi.single u' 1) * (η u * η u') = 2 * (l η * l η) := by
    rw [hl η, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun u' _ => by ring
  have e4 : ∑ u, 2 * c * l (Pi.single u 1) * η u = 2 * c * l η := by
    rw [hl η, Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ => by ring
  simp only [T2, e1, e2, e3, e4, map_zero]; ring

/-! ## power series -/

theorem geo_sum (D : ℝ) : Summable fun α : L → ℕ => D * (1 / 2 : ℝ) ^ SeP.dg α := by
  refine ((SeP.maj_sum D).add (hasSum_ite_eq (0 : L → ℕ) D).summable).congr fun α => ?_
  by_cases h : α = 0
  · subst h; simp [SeP.dg]
  · simp [h]

theorem mo_zero (β : L → ℕ) : SeP.mo (0 : L → ℝ) β = if β = 0 then 1 else 0 := by
  split_ifs with h
  · subst h; simp [SeP.mo]
  · obtain ⟨u, hu⟩ := Function.ne_iff.1 h
    exact Finset.prod_eq_zero (Finset.mem_univ u) (by simp only [Pi.zero_apply]; exact zero_pow hu)

/-- the derivative of a monomial. -/
def Dmo (ν : L → ℕ) (x : L → ℝ) : (L → ℝ) →L[ℝ] ℝ := ∑ u, ((ν u : ℝ) * SeP.mo x (ν - Pi.single u 1)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : L => ℝ) u

theorem mo_deriv (ν : L → ℕ) (x : L → ℝ) : HasFDerivAt (fun y : L → ℝ => SeP.mo y ν) (Dmo ν x) x := by
  have h1 : ∀ u ∈ (univ : Finset L), HasFDerivAt (fun y : L → ℝ => y u ^ ν u) (((ν u : ℝ) * x u ^ (ν u - 1)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : L => ℝ) u) x := fun u _ => by
    have := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : L => ℝ) u).hasFDerivAt (x := x) |>.pow (ν u)
    simpa [nsmul_eq_mul] using this
  refine (HasFDerivAt.finsetProd h1).congr_fderiv ?_
  unfold Dmo
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [smul_smul]
  congr 1
  set β : L → ℕ := ν - Pi.single u 1 with hβ
  unfold SeP.mo
  have e0 : ∏ v, x v ^ β v = (∏ v ∈ univ.erase u, x v ^ β v) * x u ^ β u := (Finset.prod_erase_mul univ _ (Finset.mem_univ u)).symm
  have e1 : ∏ v ∈ univ.erase u, x v ^ β v = ∏ v ∈ univ.erase u, x v ^ ν v := Finset.prod_congr rfl fun v hv => by
    rw [hβ]; simp [Finset.ne_of_mem_erase hv]
  have e2 : β u = ν u - 1 := by rw [hβ]; simp
  rw [e0, e1, e2]; ring

theorem Dmo_app (ν : L → ℕ) (x : L → ℝ) (u : L) : Dmo ν x (Pi.single u 1) = (ν u : ℝ) * SeP.mo x (ν - Pi.single u 1) := by
  unfold Dmo
  rw [ContinuousLinearMap.sum_apply, Finset.sum_eq_single u]
  · simp
  · intro v _ hv; simp [hv]
  · intro h; exact absurd (Finset.mem_univ u) h

theorem dg_sub {ν : L → ℕ} {u : L} (h : ν u ≠ 0) : SeP.dg (ν - Pi.single u 1) = SeP.dg ν - 1 := by
  obtain ⟨β, hβ⟩ := SeP.peel h
  rw [hβ, SeP.dg_add, SeP.dg_single, add_tsub_cancel_left]; omega

theorem Dmo_le {r : ℝ} (hr : 0 ≤ r) (ν : L → ℕ) {x : L → ℝ} (hx : ∀ u, |x u| ≤ r) : ‖Dmo ν x‖ ≤ SeP.dg ν * r ^ (SeP.dg ν - 1) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  unfold Dmo
  rw [ContinuousLinearMap.sum_apply]
  refine (norm_sum_le _ _).trans ?_
  have : ((SeP.dg ν : ℕ) : ℝ) * r ^ (SeP.dg ν - 1) * ‖v‖ = ∑ u, (ν u : ℝ) * r ^ (SeP.dg ν - 1) * ‖v‖ := by
    rw [← Finset.sum_mul, ← Finset.sum_mul]; push_cast; rfl
  rw [this]
  refine Finset.sum_le_sum fun u _ => ?_
  rw [ContinuousLinearMap.smul_apply, norm_smul, Real.norm_eq_abs, abs_mul, Nat.abs_cast]
  refine mul_le_mul ?_ (norm_le_pi_norm v u) (norm_nonneg _) (by positivity)
  by_cases h : ν u = 0
  · simp [h]
  · rw [← dg_sub h]
    exact mul_le_mul_of_nonneg_left (SeP.mo_le fun u _ => hx u) (Nat.cast_nonneg _)

theorem ser_deriv {ι : Type} (c : ι → ℝ) (ν : ι → L → ℕ) {r : ℝ} (hr : 0 < r) {m : ι → ℝ} (hm : Summable m) (h : ∀ i, |c i| * (SeP.dg (ν i) * r ^ (SeP.dg (ν i) - 1)) ≤ m i)
    (h0 : Summable fun i => c i * SeP.mo (0 : L → ℝ) (ν i)) {x : L → ℝ} (hx : x ∈ Metric.ball (0 : L → ℝ) r) :
    HasFDerivAt (fun y => ∑' i, c i * SeP.mo y (ν i)) (∑' i, c i • Dmo (ν i) x) x ∧ Summable fun i => c i • Dmo (ν i) x := by
  have hc : ∀ y ∈ Metric.ball (0 : L → ℝ) r, ∀ u, |y u| ≤ r := fun y hy u => by
    have h1 := norm_le_pi_norm y u
    rw [Metric.mem_ball, dist_zero_right] at hy
    exact h1.trans hy.le
  have hb : ∀ i, ∀ y ∈ Metric.ball (0 : L → ℝ) r, ‖c i • Dmo (ν i) y‖ ≤ m i := fun i y hy => by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (Dmo_le hr.le _ (hc y hy)) (abs_nonneg _)).trans (h i)
  refine ⟨hasFDerivAt_tsum_of_isPreconnected hm Metric.isOpen_ball (convex_ball _ _).isPreconnected (fun i y _ => (mo_deriv (ν i) y).const_mul (c i)) hb (Metric.mem_ball_self hr) h0 hx, ?_⟩
  exact Summable.of_norm_bounded hm fun i => hb i x hx

/-- **derivatives of a power series at 0**. -/
theorem ser_C2 {f : (L → ℝ) → ℝ} {A : (L → ℕ) → ℝ} {D θ r : ℝ} (hD : 0 ≤ D) (hθ : 0 ≤ θ) (hr : 0 < r) (hθr : 4 * (θ * r) ≤ 1 / 2) (hA : ∀ α, |A α| ≤ D * θ ^ SeP.dg α)
    (hf : ∀ η : L → ℝ, (∀ u, |η u| ≤ r) → HasSum (fun α => A α * SeP.mo η α) (f η)) :
    C2 f ∧ (∀ u, dv1 f u = A (ex1 u)) ∧ ∀ u u', dv2 f u u' = (if u = u' then 2 else 1) * A (ex2 u u') := by
  have hc : ∀ y ∈ Metric.ball (0 : L → ℝ) r, ∀ u, |y u| ≤ r := fun y hy u => by
    have h1 := norm_le_pi_norm y u
    rw [Metric.mem_ball, dist_zero_right] at hy
    exact h1.trans hy.le
  have hpow : ∀ n : ℕ, (n : ℝ) * (n : ℝ) * (θ * r) ^ n ≤ (1 / 2) ^ n := fun n => by
    have h1 : (n : ℝ) ≤ 2 ^ n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
    calc _ ≤ 2 ^ n * 2 ^ n * (θ * r) ^ n := by gcongr
      _ = (4 * (θ * r)) ^ n := by rw [← mul_pow, ← mul_pow]; norm_num
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hθr n
  have hpow1 : ∀ n : ℕ, (n : ℝ) * (θ * r) ^ n ≤ (1 / 2) ^ n := fun n => by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · refine le_trans ?_ (hpow n)
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have h2 : 0 ≤ (n : ℝ) * (θ * r) ^ n := by positivity
      nlinarith
  have hb1 : ∀ α : L → ℕ, |A α| * (SeP.dg α * r ^ (SeP.dg α - 1)) ≤ D / r * (1 / 2) ^ SeP.dg α := fun α => by
    rcases Nat.eq_zero_or_pos (SeP.dg α) with hn | hn
    · rw [hn]; simp; positivity
    · have e : r ^ (SeP.dg α - 1) = r ^ SeP.dg α / r := by rw [eq_div_iff hr.ne', ← pow_succ, Nat.sub_add_cancel hn]
      calc _ ≤ D * θ ^ SeP.dg α * (SeP.dg α * r ^ (SeP.dg α - 1)) := mul_le_mul_of_nonneg_right (hA α) (by positivity)
        _ = D / r * ((SeP.dg α : ℝ) * (θ * r) ^ SeP.dg α) := by rw [e, mul_pow]; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (hpow1 _) (by positivity)
  have hb2 : ∀ (u' : L) (α : L → ℕ), |A α * (α u' : ℝ)| * (SeP.dg (α - Pi.single u' 1) * r ^ (SeP.dg (α - Pi.single u' 1) - 1)) ≤ D / r ^ 2 * (1 / 2) ^ SeP.dg α := fun u' α => by
    by_cases h : α u' = 0
    · simp [h]; positivity
    · rw [dg_sub h]
      have hn : 1 ≤ SeP.dg α := SeP.dg_pos (fun h0 => h (by rw [h0]; rfl))
      rcases Nat.lt_or_ge (SeP.dg α) 2 with h2 | h2
      · have : SeP.dg α = 1 := by omega
        rw [this]; simp; positivity
      · have e : r ^ (SeP.dg α - 1 - 1) = r ^ SeP.dg α / r ^ 2 := by rw [eq_div_iff (by positivity), ← pow_add]; congr 1; omega
        have h3 : (α u' : ℝ) ≤ SeP.dg α := by exact_mod_cast Finset.single_le_sum (f := α) (fun _ _ => Nat.zero_le _) (Finset.mem_univ u')
        have h4 : ((SeP.dg α - 1 : ℕ) : ℝ) ≤ SeP.dg α := by exact_mod_cast Nat.sub_le _ _
        rw [abs_mul, Nat.abs_cast]
        calc _ ≤ D * θ ^ SeP.dg α * SeP.dg α * (SeP.dg α * r ^ (SeP.dg α - 1 - 1)) := by
              refine mul_le_mul (mul_le_mul (hA α) h3 (Nat.cast_nonneg _) (by positivity)) (mul_le_mul_of_nonneg_right h4 (by positivity)) (by positivity) (by positivity)
          _ = D / r ^ 2 * ((SeP.dg α : ℝ) * (SeP.dg α) * (θ * r) ^ SeP.dg α) := by rw [e, mul_pow]; field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left (hpow _) (by positivity)
  have h0ball := Metric.mem_ball_self (x := (0 : L → ℝ)) hr
  have hs0 : ∀ y ∈ Metric.ball (0 : L → ℝ) r, f y = ∑' α, A α * SeP.mo y α := fun y hy => (hf y (hc y hy)).tsum_eq.symm
  have hD1 : ∀ x ∈ Metric.ball (0 : L → ℝ) r, HasFDerivAt f (∑' α, A α • Dmo α x) x ∧ Summable fun α => A α • Dmo α x := fun x hx => by
    obtain ⟨h1, h2⟩ := ser_deriv A (fun α => α) hr (geo_sum (D / r)) hb1 (hf 0 (hc 0 h0ball)).summable hx
    refine ⟨h1.congr_of_eventuallyEq ?_, h2⟩
    filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy using hs0 y hy
  have hD2 : ∀ u', ∀ x ∈ Metric.ball (0 : L → ℝ) r, fderiv ℝ f x (Pi.single u' 1) = ∑' α, A α * (α u' : ℝ) * SeP.mo x (α - Pi.single u' 1) := fun u' x hx => by
    obtain ⟨h1, h2⟩ := hD1 x hx
    rw [h1.fderiv]
    have h3 := (ContinuousLinearMap.apply ℝ ℝ (Pi.single u' (1 : ℝ))).map_tsum h2
    refine Eq.trans h3 (tsum_congr fun α => ?_)
    show A α * Dmo α x (Pi.single u' 1) = _
    rw [Dmo_app]; ring
  have hs2 : ∀ u', Summable fun α : L → ℕ => A α * (α u' : ℝ) * SeP.mo (0 : L → ℝ) (α - Pi.single u' 1) := fun u' => by
    refine summable_of_ne_finset_zero (s := {ex1 u'}) fun α hα => ?_
    rw [mo_zero]
    split_ifs with h
    · by_cases h1 : α u' = 0
      · simp [h1]
      · obtain ⟨β, hβ⟩ := SeP.peel h1
        rw [hβ, add_tsub_cancel_left] at h
        exact absurd (by rw [hβ, h, add_zero]; exact Finset.mem_singleton_self _) hα
    · rw [mul_zero]
  have hD3 : ∀ u', HasFDerivAt (fun y => fderiv ℝ f y (Pi.single u' 1)) (∑' α, (A α * (α u' : ℝ)) • Dmo (α - Pi.single u' 1) 0) 0 ∧ Summable fun α : L → ℕ => (A α * (α u' : ℝ)) • Dmo (α - Pi.single u' 1) (0 : L → ℝ) := fun u' => by
    obtain ⟨h1, h2⟩ := ser_deriv (fun α : L → ℕ => A α * (α u' : ℝ)) (fun α => α - Pi.single u' 1) hr (geo_sum (D / r ^ 2)) (hb2 u') (hs2 u') h0ball
    refine ⟨h1.congr_of_eventuallyEq ?_, h2⟩
    filter_upwards [Metric.isOpen_ball.mem_nhds h0ball] with y hy using hD2 u' y hy
  have hfd : ∀ y, fderiv ℝ f y = ∑ u', (ContinuousLinearMap.toSpanSingleton ℝ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : L => ℝ) u')) (fderiv ℝ f y (Pi.single u' 1)) := fun y => by
    ext v
    simp only [ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    conv_lhs => rw [show v = ∑ u, v u • Pi.single u (1 : ℝ) from (by funext w; simp [Finset.sum_apply, Pi.single_apply])]
    rw [map_sum]
    exact Finset.sum_congr rfl fun u _ => by rw [map_smul, smul_eq_mul, mul_comm]
  have hD4 : HasFDerivAt (fderiv ℝ f) (∑ u', (ContinuousLinearMap.toSpanSingleton ℝ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : L => ℝ) u')).comp (∑' α, (A α * (α u' : ℝ)) • Dmo (α - Pi.single u' 1) 0)) 0 := by
    have h1 := HasFDerivAt.fun_sum (u := (univ : Finset L)) fun u' _ => (ContinuousLinearMap.toSpanSingleton ℝ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : L => ℝ) u')).hasFDerivAt.comp (0 : L → ℝ) (hD3 u').1
    exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => hfd y)
  refine ⟨⟨?_, hD4.differentiableAt⟩, fun u => ?_, fun u u' => ?_⟩
  · filter_upwards [Metric.isOpen_ball.mem_nhds h0ball] with y hy using (hD1 y hy).1.differentiableAt
  · unfold dv1
    rw [hD2 u 0 h0ball, tsum_eq_single (ex1 u)]
    · rw [ex1, tsub_self, mo_zero]; simp
    · intro α hα
      rw [mo_zero]
      split_ifs with h
      · by_cases h1 : α u = 0
        · simp [h1]
        · obtain ⟨β, hβ⟩ := SeP.peel h1
          rw [hβ, add_tsub_cancel_left] at h
          exact absurd (by rw [hβ, h, add_zero]; rfl) hα
      · rw [mul_zero]
  · unfold dv2
    rw [hD4.fderiv]
    have h1 : ∀ v, (∑' α, (A α * (α v : ℝ)) • Dmo (α - Pi.single v 1) (0 : L → ℝ)) (Pi.single u 1) = ∑' α : L → ℕ, A α * (α v : ℝ) * (((α - Pi.single v 1 : L → ℕ) u : ℕ) * SeP.mo (0 : L → ℝ) (α - Pi.single v 1 - Pi.single u 1)) := fun v => by
      have h3 := (ContinuousLinearMap.apply ℝ ℝ (Pi.single u (1 : ℝ))).map_tsum (hD3 v).2
      refine Eq.trans h3 (tsum_congr fun α => ?_)
      show A α * (α v : ℝ) * Dmo _ _ (Pi.single u 1) = _
      rw [Dmo_app]
    rw [ContinuousLinearMap.sum_apply, ContinuousLinearMap.sum_apply, Finset.sum_eq_single u']
    · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.proj_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
      rw [h1, tsum_eq_single (ex2 u u')]
      · have e1 : ex2 u u' - Pi.single u' 1 = Pi.single u 1 := by rw [ex2, add_tsub_cancel_right]
        rw [e1, tsub_self, mo_zero]
        by_cases h : u = u'
        · subst h; simp [ex2]; norm_num; ring
        · simp [ex2, h, Ne.symm h]
      · intro α hα
        rw [mo_zero]
        split_ifs with h
        · by_cases h2 : α u' = 0
          · simp [h2]
          · obtain ⟨β, hβ⟩ := SeP.peel h2
            rw [hβ, add_tsub_cancel_left] at h ⊢
            by_cases h3 : β u = 0
            · simp [h3]
            · obtain ⟨β', hβ'⟩ := SeP.peel h3
              rw [hβ', add_tsub_cancel_left] at h
              exact absurd (by rw [hβ, hβ', h, add_zero, ex2, add_comm]) hα
        · rw [mul_zero, mul_zero]
    · intro v _ hv
      simp [Pi.single_apply, hv]
    · intro h; exact absurd (Finset.mem_univ u') h

end

end VeP

end

end PaperLean

namespace PaperLean

noncomputable section

namespace VeP

open NewLeanP5 (cd dT)

/-! ## affine functions of the labels, the kernels -/

section
variable {L : Type} [Fintype L]

theorem sum_one {Q : Type} [Fintype Q] (a : Q) (c : ℝ) : ∑ q, (if a = q then c else 0) = c := by
  rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]

theorem single_ne {u u' : L} (h : u' ≠ u) : (Pi.single u (1 : ℝ) : L → ℝ) u' = 0 := Pi.single_eq_of_ne h _

def Aff (f : (L → ℝ) → ℝ) : Prop := ∃ (c : ℝ) (l : (L → ℝ) →L[ℝ] ℝ), ∀ η, f η = c + l η

theorem Aff.const (c : ℝ) : Aff (fun _ : L → ℝ => c) := ⟨c, 0, fun η => by simp⟩
theorem Aff.lab (c : ℝ) (u : L) : Aff (fun η : L → ℝ => c + η u) := ⟨c, ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : L => ℝ) u, fun η => rfl⟩
theorem Aff.add {f f' : (L → ℝ) → ℝ} (h : Aff f) (h' : Aff f') : Aff fun η => f η + f' η := by
  obtain ⟨c, l, e⟩ := h; obtain ⟨c', l', e'⟩ := h'
  exact ⟨c + c', l + l', fun η => by show f η + f' η = _; rw [e, e', ContinuousLinearMap.add_apply]; ring⟩
theorem Aff.mul {f : (L → ℝ) → ℝ} (a : ℝ) (h : Aff f) : Aff fun η => a * f η := by
  obtain ⟨c, l, e⟩ := h
  exact ⟨a * c, a • l, fun η => by show a * f η = _; rw [e, ContinuousLinearMap.smul_apply, smul_eq_mul]; ring⟩
theorem Aff.sum {ι : Type} (J : Finset ι) {f : ι → (L → ℝ) → ℝ} (h : ∀ i ∈ J, Aff (f i)) : Aff fun η => ∑ i ∈ J, f i η := by
  induction J using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Aff.const 0
  | @insert i J hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i J)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem Aff.sq {f : (L → ℝ) → ℝ} (h : Aff f) : C2 (fun η => f η ^ 2) ∧ ∀ η, T2 (fun η => f η ^ 2) η = f η ^ 2 - f 0 ^ 2 := by
  obtain ⟨c, l, e⟩ := h
  have : f = fun η => c + l η := funext e
  rw [this]; exact sq_aff c l

theorem T2_zero (f : (L → ℝ) → ℝ) : T2 f 0 = 0 := by simp [T2]

theorem T2_meas (f : (L → ℝ) → ℝ) : Measurable (T2 f) := by
  unfold T2
  refine (Finset.measurable_sum _ fun u _ => (measurable_pi_apply u).const_mul _).add ((Finset.measurable_sum _ fun u _ => Finset.measurable_sum _ fun u' _ => ((measurable_pi_apply u).mul (measurable_pi_apply u')).const_mul _).const_mul _)

end

/-! ## the links of a step read labels of two blocks -/

theorem setT_congr {n : ℕ} {u u' : Bo (5 * n) → Circle} {b' : Bo (5 * n)} (h : u b' = u' b') : setT u b' = setT u' b' := by
  by_cases ht : b' ∈ treeB n
  · rw [AvP.setT_tree u ht, AvP.setT_tree u' ht]
  · rw [AvP.setT_off u ht, AvP.setT_off u' ht, h]

theorem run_congr {n : ℕ} [NeZero n] {u u' : Bo (5 * n) → Circle} {e : Bo (5 * n)} (h : ∀ b' : Bo (5 * n), dT e.1 b'.1 ≤ 9 → u b' = u' b') (t : Offs) :
    run (cl (setT u)) (pt (bl e.1) t) e.2 5 = run (cl (setT u')) (pt (bl e.1) t) e.2 5 := by
  unfold run
  refine Finset.prod_congr rfl fun j hj => ?_
  have h1 := (TaP.dT_line e.1 t j (Finset.mem_range.1 hj) e.2).trans (show 8 ≤ 9 by norm_num)
  exact congrArg (fun c : Circle => (c : ℂ)) (setT_congr (h (pt (bl e.1) t + j • ev (5 * n) e.2, e.2) h1))

theorem trans_setT {n : ℕ} [NeZero n] (x : Bo (5 * n) → Circle) (y : Si n) (t : Offs) : trans (cl (setT x)) y t = 1 := AvP.axial_setT x y t

theorem avuC_congr {n : ℕ} [NeZero n] {u u' : Bo (5 * n) → Circle} {e : Bo (5 * n)} (h : ∀ b' : Bo (5 * n), dT e.1 b'.1 ≤ 9 → u b' = u' b') :
    avuC (setT u) (bl e.1, e.2) = avuC (setT u') (bl e.1, e.2) := by
  have h4 : run (cl (setT u)) (corner (bl e.1)) e.2 5 = run (cl (setT u')) (corner (bl e.1)) e.2 5 := run_congr h fun _ => 0
  unfold avuC avu loop
  simp only [trans_setT, run_congr h, h4]

theorem fib_congr {n : ℕ} [NeZero n] (v : Bo n → Circle) {u u' : Bo (5 * n) → Circle} {e : Bo (5 * n)} (h : ∀ b' : Bo (5 * n), dT e.1 b'.1 ≤ 9 → u b' = u' b') : fib v u e = fib v u' e := by
  have he : setT u e = setT u' e := setT_congr (h e (by rw [MiP.dT_self]; omega))
  by_cases h4 : (off e.1 e.2 : ℕ) = 4
  · rw [AvP.fib_face v u h4, AvP.fib_face v u' h4, avuC_congr h, he]
  · rw [AvP.fib_in v u h4, AvP.fib_in v u' h4, he]

section
variable {M κ : ℕ} [NeZero M] {g : Geom M κ} (P : RPar g) (h : ℕ) (σ : Fam g) (y : Yy (side M h)) (w : Wd M)

/-- the configuration reads the labels at live sites only. -/
theorem cn_dead [LamR] {l l' : Lb (side M h) → ℝ} (e : ∀ u, cbL u ∉ HO σ h → l u = l' u) : P.cn h σ y w l = P.cn h σ y w l' := by
  refine Prod.ext (funext fun x => ?_) ?_
  · rw [TyR.cn_fst, TyR.cn_fst]
    split_ifs with hx
    · rfl
    · rw [e (Sum.inl (x, 0)) hx, e (Sum.inl (x, 1)) hx]
  · rw [TyR.cn_snd, TyR.cn_snd]
    congr 2
    funext b
    unfold TyR.raw
    split_ifs with hx
    · rfl
    · rw [e (Sum.inr b) hx]

theorem cS_dead [LamR] {η η' : Lb (side M h) → ℝ} (e : ∀ u, cbL u ∉ HO σ h → η u = η' u) : P.cS h σ y w η = P.cS h σ y w η' :=
  cn_dead P h σ y w fun u hu => by rw [e u hu]

theorem cS_meas [LamR] : Measurable fun η => P.cS h σ y w η := by
  refine Measurable.prodMk (measurable_pi_iff.2 fun x => ?_) ?_
  · show Measurable fun η => (P.cS h σ y w η).1 x
    unfold RPar.cS
    simp only [TyR.cn_fst]
    split_ifs
    · exact measurable_const
    · exact ((Complex.measurable_ofReal.comp ((measurable_pi_apply _).const_add _)).add ((Complex.measurable_ofReal.comp ((measurable_pi_apply _).const_add _)).const_mul _)).const_add _
  · refine (CrP.meas_fib_lnk y.2).comp (measurable_pi_iff.2 fun b => ?_)
    split_ifs
    · exact measurable_const
    · exact (((measurable_pi_apply _).const_add _).const_mul _).const_add _

theorem ker_aff [LamR] (y₁ : Si (side M h)) : ∃ f f' : (Lb (side M h) → ℝ) → ℝ, Aff f ∧ Aff f' ∧ ∀ η, kerX y (P.cS h σ y w η) y₁ = f η ^ 2 + f' η ^ 2 := by
  have h1 : ∀ x, Aff (fun η => ((P.cS h σ y w η).1 x).re) ∧ Aff (fun η => ((P.cS h σ y w η).1 x).im) := fun x => by
    unfold RPar.cS
    simp only [TyR.cn_fst]
    split_ifs
    · exact ⟨Aff.const _, Aff.const _⟩
    · refine ⟨?_, ?_⟩
      · obtain ⟨c, l, e⟩ := Aff.lab ((P.p.zc h (P.s h) P.c₇ y x).re + P.shf h σ y w (Sum.inl (x, 0))) (Sum.inl (x, 0) : Lb (side M h))
        exact ⟨c, l, fun η => by rw [← e]; simp; ring⟩
      · obtain ⟨c, l, e⟩ := Aff.lab ((P.p.zc h (P.s h) P.c₇ y x).im + P.shf h σ y w (Sum.inl (x, 1))) (Sum.inl (x, 1) : Lb (side M h))
        exact ⟨c, l, fun η => by rw [← e]; simp; ring⟩
  refine ⟨fun η => (y.1 y₁).re + -(Real.sqrt 5 / 125) * ∑ t : Offs, ((P.cS h σ y w η).1 (pt (n := side M h) y₁ t)).re, fun η => (y.1 y₁).im + -(Real.sqrt 5 / 125) * ∑ t : Offs, ((P.cS h σ y w η).1 (pt (n := side M h) y₁ t)).im,
    (Aff.const _).add ((Aff.sum _ fun t _ => (h1 _).1).mul _), (Aff.const _).add ((Aff.sum _ fun t _ => (h1 _).2).mul _), fun η => ?_⟩
  have h2 : avz (cl (P.cS h σ y w η).2) (P.cS h σ y w η).1 y₁ = ((Real.sqrt 5 / 125 : ℝ) : ℂ) * ∑ t : Offs, (P.cS h σ y w η).1 (pt (n := side M h) y₁ t) := by
    unfold avz
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    have : trans (cl (P.cS h σ y w η).2) y₁ t = 1 := AvP.axial_fib y.2 _ y₁ t
    rw [this, one_mul]
  unfold kerX
  rw [h2, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.re_sum, Complex.im_sum]
  ring

/-! ## the function of one cube -/

/-- a cube near the live set. -/
def nearQ (q : Si (side M (h + 1))) : Prop := q ∉ RR σ (h + 1) ∧ ∃ x, x ∉ HO σ h ∧ dT q x ≤ P.rh (h + 1)

/-- the hole-free energy at a cube as a function of the fluctuation. -/
def fq [LamR] (q : Si (side M (h + 1))) (η : Lb (side M h) → ℝ) : ℝ := P.eL h (P.cS h σ y w η) q

def RW [LamR] (q : Si (side M (h + 1))) (η : Lb (side M h) → ℝ) : ℝ := if q ∈ RR σ (h + 1) then 0 else (P.Fh (h + 1)).WS σ (P.cS h σ y w η) w q
def RM [LamR] (q : Si (side M (h + 1))) (η : Lb (side M h) → ℝ) : ℝ := if q ∈ RR σ (h + 1) then 0 else (P.Fh (h + 1)).mS σ (P.cS h σ y w η) w q - if nearQ P h σ q then T2 (fq P h σ y w q) η else 0
def RG [LamR] (q : Si (side M (h + 1))) (η : Lb (side M h) → ℝ) : ℝ := ∑ u, if cbL u = q ∧ cbL u ∉ HO σ h then P.grK h σ y w (P.shf h σ y w) u * η u else 0
def RT [LamR] (q : Si (side M (h + 1))) (η : Lb (side M h) → ℝ) : ℝ :=
  ∑ i ∈ Ioo h g.N, ∑ q₁ ∈ HO σ i \ RR σ (i + 1), if prj (M := M) (i + 1) (h + 1) q₁ = q then (P.Fh (h + 1)).tS σ (P.cS h σ y w η) w i q₁ else 0
def Rq [LamR] (q : Si (side M (h + 1))) (η : Lb (side M h) → ℝ) : ℝ := RW P h σ y w q η + RM P h σ y w q η + (RG P h σ y w q η + RT P h σ y w q η)

variable {P h σ y w}

/-- **the exponent of the step** is the quadratic form and the sum of the functions `Rq`. -/
theorem Rq_sum [LamR] (hC : ∀ q, nearQ P h σ q → C2 (fq P h σ y w q)) (η : Lb (side M h) → ℝ) :
    P.EK h (P.Fh (h + 1)) σ y w η - P.EK h (P.Fh (h + 1)) σ y w 0 + 1 / 2 * ∑ u ∈ univ.filter (fun u => cbL u ∈ HO σ h), η u ^ 2 =
      1 / 2 * (η ⬝ᵥ (P.fmK h σ y w (P.shf h σ y w) *ᵥ η)) + ∑ q, (Rq P h σ y w q η - Rq P h σ y w q 0) := by
  set Nq : Finset (Si (side M (h + 1))) := univ.filter fun q => nearQ P h σ q with hNq
  set Ec : (Lb (side M h) → ℝ) → ℝ := fun η => P.E0K h σ y w fun v => P.shf h σ y w v + η v with hEc
  have hE : ∀ η, Ec η = ∑ q ∈ Nq, fq P h σ y w q η + ∑ y₁ ∈ univ \ RR σ h, kerX y (P.cS h σ y w η) y₁ := fun η => by
    rw [hEc]; unfold RPar.E0K
    refine congrArg₂ (· + ·) (Finset.sum_congr ?_ fun q _ => rfl) rfl
    exact Finset.filter_congr fun q _ => Iff.rfl
  have hk : ∀ y₁, C2 (fun η => kerX y (P.cS h σ y w η) y₁) ∧ ∀ η, T2 (fun η => kerX y (P.cS h σ y w η) y₁) η = kerX y (P.cS h σ y w η) y₁ - kerX y (P.cS h σ y w 0) y₁ := fun y₁ => by
    obtain ⟨f, f', a, a', e⟩ := ker_aff P h σ y w y₁
    have e1 : (fun η => kerX y (P.cS h σ y w η) y₁) = fun η => f η ^ 2 + f' η ^ 2 := funext e
    rw [e1]
    refine ⟨(a.sq.1.add a'.sq.1).1, fun η => ?_⟩
    rw [T2_add a.sq.1 a'.sq.1, a.sq.2, a'.sq.2, e, e]; ring
  have hC1 := (C2.sum Nq fun q hq => hC q (Finset.mem_filter.1 hq).2).1
  have hC2 := (C2.sum (univ \ RR σ h) fun y₁ _ => (hk y₁).1).1
  have hEC : C2 Ec := (hC1.add hC2).1.congr hE
  have hET : T2 Ec η = ∑ q ∈ Nq, T2 (fq P h σ y w q) η + ∑ y₁ ∈ univ \ RR σ h, (kerX y (P.cS h σ y w η) y₁ - kerX y (P.cS h σ y w 0) y₁) := by
    have e1 : Ec = fun η => ∑ q ∈ Nq, fq P h σ y w q η + ∑ y₁ ∈ univ \ RR σ h, kerX y (P.cS h σ y w η) y₁ := funext hE
    rw [e1, T2_add hC1 hC2, T2_sum _ fun q hq => hC q (Finset.mem_filter.1 hq).2, T2_sum _ fun y₁ _ => (hk y₁).1]
    congr 1
    exact Finset.sum_congr rfl fun y₁ _ => (hk y₁).2 η
  -- dead labels
  have hdead : ∀ u, cbL u ∈ HO σ h → dv1 Ec u = 0 ∧ ∀ u', dv2 Ec u u' = 0 ∧ dv2 Ec u' u = 0 := fun u hu => hEC.indep u fun η t => by
    rw [hE, hE]
    refine congrArg (fun Z : Yy (side M (h + 1)) => ∑ q ∈ Nq, P.eL h Z q + ∑ y₁ ∈ univ \ RR σ h, kerX y Z y₁) (cS_dead P h σ y w fun u' hu' => ?_)
    have hne : u' ≠ u := fun e => hu' (e ▸ hu)
    rw [Pi.add_apply, Pi.smul_apply, single_ne hne, smul_zero, add_zero]
  have hfm : η ⬝ᵥ (P.fmK h σ y w (P.shf h σ y w) *ᵥ η) = ∑ u ∈ univ.filter (fun u => cbL u ∈ HO σ h), η u ^ 2 + ∑ u, ∑ u', dv2 Ec u u' * (η u * η u') := by
    have e1 : ∀ u u', P.fmK h σ y w (P.shf h σ y w) u u' = (if u = u' then (if cbL u ∈ HO σ h then 1 else 0) else 0) + dv2 Ec u u' := fun u u' => by
      unfold RPar.fmK
      rw [Matrix.of_apply]
      by_cases hd : cbL u ∈ HO σ h ∨ cbL u' ∈ HO σ h
      · rw [ite_eq_left hd]
        have : dv2 Ec u u' = 0 := by
          rcases hd with hd | hd
          · exact ((hdead u hd).2 u').1
          · exact ((hdead u' hd).2 u).2
        rw [this, add_zero]
        by_cases e : u = u'
        · subst e; rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left (hd.elim id id)]
        · rw [ite_eq_right e, ite_eq_right e]
      · rw [ite_eq_right hd]
        push Not at hd
        rw [ite_eq_right hd.1, ite_self, zero_add]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, e1, add_mul, mul_add, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_eq_single u]
      · by_cases hu : cbL u ∈ HO σ h
        · simp [hu]; ring
        · simp [hu]
      · intro b _ hb; simp [Ne.symm hb]
      · intro hh; exact absurd (Finset.mem_univ u) hh
    · exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun u' _ => by ring
  have hgr : ∀ u, P.grK h σ y w (P.shf h σ y w) u = dv1 Ec u := fun u => rfl
  -- the sums of the parts
  have s1 : ∀ η, ∑ q, RW P h σ y w q η = ∑ q ∈ univ \ RR σ (h + 1), (P.Fh (h + 1)).WS σ (P.cS h σ y w η) w q := fun η => by
    rw [← Finset.filter_notMem_eq_sdiff, Finset.sum_filter]
    exact Finset.sum_congr rfl fun q _ => by unfold RW; simp only [ite_not]
  have s2 : ∀ η, ∑ q, RM P h σ y w q η = ∑ q ∈ univ \ RR σ (h + 1), (P.Fh (h + 1)).mS σ (P.cS h σ y w η) w q - ∑ q ∈ Nq, T2 (fq P h σ y w q) η := fun η => by
    have e2 : ∑ q ∈ Nq, T2 (fq P h σ y w q) η = ∑ q ∈ univ \ RR σ (h + 1), if nearQ P h σ q then T2 (fq P h σ y w q) η else 0 := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext q
      simp only [hNq, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
      exact ⟨fun h1 => ⟨h1.1, h1⟩, fun h1 => h1.2⟩
    rw [e2, ← Finset.sum_sub_distrib, ← Finset.filter_notMem_eq_sdiff, Finset.sum_filter]
    exact Finset.sum_congr rfl fun q _ => by unfold RM; simp only [ite_not]
  have s3 : ∀ η, ∑ q, RG P h σ y w q η = ∑ u, dv1 Ec u * η u := fun η => by
    unfold RG
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    have e1 : ∀ q : Si (side M (h + 1)), (if cbL (n := side M h) u = q ∧ cbL u ∉ HO σ h then P.grK h σ y w (P.shf h σ y w) u * η u else 0) = if cbL (n := side M h) u = q then dv1 Ec u * η u else 0 := fun q => by
      by_cases hq : cbL (n := side M h) u = q
      · by_cases hu : cbL u ∈ HO σ h
        · rw [ite_eq_right fun h1 => h1.2 hu, ite_eq_left hq, (hdead u hu).1, zero_mul]
        · rw [ite_eq_left ⟨hq, hu⟩, ite_eq_left hq, hgr]
      · rw [ite_eq_right fun h1 => hq h1.1, ite_eq_right hq]
    exact (Finset.sum_congr rfl fun q _ => e1 q).trans (sum_one (Q := Si (side M (h + 1))) (cbL (n := side M h) u) _)
  have s4 : ∀ η, ∑ q, RT P h σ y w q η = ∑ i ∈ Ioo h g.N, ∑ q ∈ HO σ i \ RR σ (i + 1), (P.Fh (h + 1)).tS σ (P.cS h σ y w η) w i q := fun η => by
    unfold RT
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q₁ _ => ?_
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]
  have s0 : ∀ η, ∑ q, Rq P h σ y w q η = P.EK h (P.Fh (h + 1)) σ y w η - ∑ y₁ ∈ univ \ RR σ h, kerX y (P.cS h σ y w η) y₁ - ∑ q ∈ Nq, T2 (fq P h σ y w q) η + ∑ u, dv1 Ec u * η u := fun η => by
    unfold Rq RPar.EK
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, s1, s2, s3, s4, Finset.sum_add_distrib]; ring
  rw [Finset.sum_sub_distrib, s0, s0, hfm]
  have h0 : ∑ q ∈ Nq, T2 (fq P h σ y w q) 0 = 0 := Finset.sum_eq_zero fun q _ => T2_zero _
  have h00 : ∑ u, dv1 Ec u * (0 : Lb (side M h) → ℝ) u = 0 := Finset.sum_eq_zero fun u _ => by simp
  rw [h0, h00]
  have h5 : ∑ u, dv1 Ec u * η u + 1 / 2 * ∑ u, ∑ u', dv2 Ec u u' * (η u * η u') = _ := hET
  rw [Finset.sum_sub_distrib] at h5
  linarith

end

end VeP

end

end PaperLean

namespace PaperLean

noncomputable section

namespace VeP

open NewLeanP5 (cd dT)

/-! ## mixed differences over switches -/

/-- the order of three systems. -/
def rot {A B C : Type} : (A ⊕ B) ⊕ C ↪ (A ⊕ C) ⊕ B where
  toFun := fun i => match i with
    | Sum.inl (Sum.inl a) => Sum.inl (Sum.inl a)
    | Sum.inl (Sum.inr b) => Sum.inr b
    | Sum.inr c => Sum.inl (Sum.inr c)
  inj' := by
    rintro ((a | b) | c) ((a' | b') | c') h <;> simp_all

theorem rot1 {A B C : Type} [Fintype A] [Fintype B] [Fintype C] (T : Finset ((A ⊕ B) ⊕ C)) : lft (lft (T.map rot)) = lft (lft T) := by
  ext i
  rw [NeP.mem_lft, NeP.mem_lft, NeP.mem_lft, NeP.mem_lft]
  exact Finset.mem_map' (f := rot) (a := Sum.inl (Sum.inl i))
theorem rot2 {A B C : Type} [Fintype A] [Fintype B] [Fintype C] (T : Finset ((A ⊕ B) ⊕ C)) : rgt (lft (T.map rot)) = rgt T := by
  ext i
  rw [NeP.mem_rgt, NeP.mem_lft, NeP.mem_rgt]
  exact Finset.mem_map' (f := rot) (a := Sum.inr i)
theorem rot3 {A B C : Type} [Fintype A] [Fintype B] [Fintype C] (T : Finset ((A ⊕ B) ⊕ C)) : rgt (T.map rot) = rgt (lft T) := by
  ext i
  rw [NeP.mem_rgt, NeP.mem_rgt, NeP.mem_lft]
  exact Finset.mem_map' (f := rot) (a := Sum.inl (Sum.inr i))

theorem dec_ins {Z : Type} {i j : Z} (S : Finset Z) (h : j ≠ i) : decide (j ∈ insert i S) = decide (j ∈ S) := by simp [h]

/-- **mixed differences over switches** of a function of three systems of parameters. -/
theorem mix0 {Q Z Jt : Type} [Fintype Z] [Fintype Jt] (s : Sys Q) (W : Wts Q Z) (w₁ w₂ : Wts Q Jt) (x : Q) (hw : ∀ T, w₂.wt x T ≤ w₁.wt x T) (H : (Jt → Bool) → s.Om → (Z → Bool) → ℂ) {B : ℝ}
    (hB : ((s.prod W.swi).prod w₁.swi).NB x (fun ω => H (fun c => (sndO ω c : Bool)) (fstO (fstO ω)) (fun z => (sndO (fstO ω) z : Bool))) B) (U : Finset Z) :
    (s.prod w₂.swi).NB x (fun ω => ∑ S' ∈ U.powerset, (-1 : ℂ) ^ (U.card - S'.card) * H (fun c => (sndO ω c : Bool)) (fstO ω) (fun z => decide (z ∈ S'))) (2 ^ U.card * B / W.wt x U) := by
  have h1 : ((s.prod w₂.swi).prod W.swi).NB x (fun ω => H (fun c => (sndO (fstO ω) c : Bool)) (fstO (fstO ω)) (fun z => (sndO ω z : Bool))) B := by
    refine nb_emb (s := (s.prod w₂.swi).prod W.swi) (s' := (s.prod W.swi).prod w₁.swi) rot (fun ω => pairO (pairO (fstO (fstO ω)) (sndO ω)) (sndO (fstO ω))) ?_ (fun T => ?_) hB
    · rintro ω ω' ((i | i) | i) hi
      · exact hi
      · exact hi
      · exact hi
    · show s.wt x (lft (lft (T.map rot))) * w₂.wt x (rgt (lft (T.map rot))) * W.wt x (rgt (T.map rot)) ≤ s.wt x (lft (lft T)) * W.wt x (rgt (lft T)) * w₁.wt x (rgt T)
      refine le_trans (le_of_eq (congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg (s.wt x) (rot1 T)) (congrArg (w₂.wt x) (rot2 T))) (congrArg (W.wt x) (rot3 T)))) ?_
      have a1 := zero_le_one.trans (s.one_le x (lft (lft T)))
      have a2 := zero_le_one.trans (W.one_le x (rgt (lft T)))
      have a3 := hw (rgt T)
      exact (le_of_eq (mul_right_comm _ _ _)).trans (mul_le_mul_of_nonneg_left a3 (mul_nonneg a1 a2))
  exact NeP.mixed h1 U (fun S' z => decide (z ∈ S')) fun T hT => by
    obtain ⟨i, hi, hiT⟩ := Finset.not_subset.1 hT
    exact ⟨i, hi, fun S' _ _ j hj => dec_ins S' fun e => hiT (e ▸ hj)⟩

/-! ## the switches of the labels -/

section
variable [LamR]
variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {A : RBase} {K cR Cc : ℝ} {h : ℕ} {K₁ J : Fam g}

theorem fib_ne' {N i : ℕ} (hi : i ≤ N) (z : Si (side M i)) : (MiP.fib N i z).Nonempty := by
  obtain ⟨x, hx⟩ := MiP.fib_ne hi z; exact ⟨x, MiP.mem_fib.2 hx⟩

/-- one switch for every cube of the height `h+1`, at the fine sites over it. -/
def swW (g : Geom M κ) {h : ℕ} (hh : h < g.N) (a : Si (side M (h + 1)) → ℝ) (ha : ∀ z, 1 ≤ a z) (r₂ : ℝ) (hr₂ : 0 ≤ r₂) : Wts (Si (side M g.N)) (Si (side M (h + 1))) :=
  swL (g := g) (h + 1) (fun z => MiP.fib g.N (h + 1) z) a r₂ (fun z => fib_ne' hh z) ha hr₂

theorem swW_low {hh : h < g.N} {a : Si (side M (h + 1)) → ℝ} {ha : ∀ z, 1 ≤ a z} {r₂ : ℝ} {hr₂ : 0 ≤ r₂} (h1 : r₂ ≤ 1) (x : Si (side M g.N)) (U : Finset (Si (side M (h + 1)))) :
    (∏ z ∈ U, a z) * Real.exp (r₂ * (nq dT (prj g.N (h + 1) x) U : ℝ)) ≤ 27 ^ U.card * (swW g hh a ha r₂ hr₂).wt x U := by
  have h2 := TaP.lbW_low (M := M) (N := g.N) (i := h + 1) hh (fun z : Si (side M (h + 1)) => z) r₂ hr₂ h1 x U
  rw [TaP.lbW_wt] at h2
  have h3 : 0 ≤ ∏ z ∈ U, a z := Finset.prod_nonneg fun z _ => zero_le_one.trans (ha z)
  calc _ ≤ (∏ z ∈ U, a z) * (27 ^ U.card * Real.exp (r₂ * (1 / 5 : ℝ) ^ (g.N - (h + 1)) * (netp dT (fun u => MiP.fib g.N (h + 1) u) x U : ℝ))) := mul_le_mul_of_nonneg_left h2 h3
    _ = 27 ^ U.card * ((∏ z ∈ U, a z) * Real.exp (r₂ * (1 / 5 : ℝ) ^ (g.N - (h + 1)) * (netp dT (fun u => MiP.fib g.N (h + 1) u) x U : ℝ))) := by ring
    _ = _ := rfl

theorem swW_one {hh : h < g.N} {a : Si (side M (h + 1)) → ℝ} {ha : ∀ z, 1 ≤ a z} {r₂ : ℝ} {hr₂ : 0 ≤ r₂} (h1 : r₂ ≤ 1) (x : Si (side M g.N)) (z : Si (side M (h + 1))) {k : ℕ} (hk : dT (prj g.N (h + 1) x) z ≤ k) :
    (swW g hh a ha r₂ hr₂).wt x {z} ≤ a z * 3 ^ (k + 1) := by
  show (∏ i ∈ {z}, a i) * Real.exp (r₂ * (1 / 5 : ℝ) ^ (g.N - (h + 1)) * (netp dT (fun u => MiP.fib g.N (h + 1) u) x {z} : ℝ)) ≤ _
  rw [Finset.prod_singleton]
  refine mul_le_mul_of_nonneg_left (MiP.rate_le (N := g.N) (h := h + 1) hr₂ h1 (k := k + 1) ?_) (zero_le_one.trans (ha z))
  have h2 : netp dT (fun u => MiP.fib g.N (h + 1) u) x {z} ≤ dT x (MiP.lft (M := M) (N := g.N) (i := h + 1) hh z) := by
    refine Nat.sInf_le ⟨{(x, MiP.lft (M := M) (N := g.N) (i := h + 1) hh z)}, Finset.sum_singleton _ _, fun v hv => ?_⟩
    rw [Finset.mem_singleton.1 hv]
    exact ⟨_, MiP.mem_fib.2 (MiP.prj_lft (M := M) (N := g.N) (i := h + 1) hh z), Relation.ReflTransGen.single (Or.inl (Finset.mem_singleton_self _))⟩
  have h3 := MiP.dT_prj (M := M) (N := g.N) (i := h + 1) hh x (MiP.lft (M := M) (N := g.N) (i := h + 1) hh z)
  rw [MiP.prj_lft] at h3
  have h4 : 5 ^ (g.N - (h + 1)) * (dT (prj g.N (h + 1) x) z + 1) ≤ 5 ^ (g.N - (h + 1)) * (k + 1) := Nat.mul_le_mul_left _ (by omega)
  rw [mul_comm (k + 1)]; omega

/-- the labels over the cubes of `U` that are on. -/
def labS {Q L : Type} (cb : L → Q) (U : Finset Q) (η : L → ℝ) (b : Q → Bool) : L → ℝ := fun u => if cb u ∈ U ∧ b (cb u) = true then η u else 0

theorem labS_cut {Q L : Type} {cb : L → Q} {U S : Finset Q} (hS : S ⊆ U) (η : L → ℝ) : labS cb U η (fun z => decide (z ∈ S)) = cut cb S η := by
  funext u
  unfold labS cut
  by_cases h : cb u ∈ S
  · simp [h, hS h]
  · simp [h]
theorem labS_congr {Q L : Type} {cb : L → Q} {U : Finset Q} {η : L → ℝ} {b b' : Q → Bool} {u : L} (h : b (cb u) = b' (cb u)) : labS cb U η b u = labS cb U η b' u := by
  unfold labS; rw [h]
theorem labS_le {Q L : Type} {cb : L → Q} {U : Finset Q} {η : L → ℝ} {b : Q → Bool} {u : L} : |labS cb U η b u| ≤ |η u| := by
  unfold labS; split_ifs
  · exact le_rfl
  · rw [abs_zero]; exact abs_nonneg _
theorem labS_off {Q L : Type} {cb : L → Q} {U : Finset Q} {η : L → ℝ} {b : Q → Bool} {u : L} (h : cb u ∉ U) : labS cb U η b u = 0 := by
  unfold labS; rw [ite_eq_right fun e => h e.1]

/-- **the size of the labels with switches**. -/
theorem labS_bd (H : TyR.Num P A K cR Cc h) (s : Sys (Si (side M g.N))) {a : Si (side M (h + 1)) → ℝ} (ha : ∀ z, 1 ≤ a z) {r₂ : ℝ} (hr₂ : 0 ≤ r₂) (h1 : r₂ ≤ 1) {U : Finset (Si (side M (h + 1)))} {η : Lb (side M h) → ℝ} {c τ : ℝ} (hc : 0 ≤ c)
    (hη : ∀ u, cbL (n := side M h) u ∈ U → a (cbL (n := side M h) u) * |η u| ≤ c / P.p.ek h) (hτ : 6 * 3 ^ 9 * c ≤ τ) :
    let W := swW g H.hh a ha r₂ hr₂
    DBd g.N (h + 1) (s.prod W.swi) (fun ω => dsZ (n := side M h) (P.p.ep h) fun u => (labS (Q := Si (side M (h + 1))) (cbL (n := side M h)) U η (fun z => (sndO ω z : Bool)) u : ℂ)) (fun ω => dsZ' (n := side M h) (P.p.ep h) fun u => (labS (Q := Si (side M (h + 1))) (cbL (n := side M h)) U η (fun z => (sndO ω z : Bool)) u : ℂ))
      (fun ω => dsB (n := side M h) (P.p.ep h) fun u => (labS (Q := Si (side M (h + 1))) (cbL (n := side M h)) U η (fun z => (sndO ω z : Bool)) u : ℂ)) τ := by
  intro W
  have hek := TyR.ek_pos H
  have hep : P.p.ep h = (1 / 5 : ℝ) ^ (g.N - (h + 1)) * P.p.ek h := (TyR.ep_ek H).symm
  have h5 : (0 : ℝ) < (1 / 5 : ℝ) ^ (g.N - (h + 1)) := by positivity
  have hep0 : 0 < P.p.ep h := by rw [hep]; positivity
  have hne : ‖((P.p.ep h : ℝ) : ℂ)‖ = P.p.ep h := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hep0]
  have hce : 0 ≤ c / P.p.ek h := by positivity
  have hlab : ∀ (x : Si (side M g.N)) (u : Lb (side M h)) (k : ℕ), dT (prj g.N (h + 1) x) (cbL (n := side M h) u) ≤ k → W.swi.NB x (fun ω => ((labS (Q := Si (side M (h + 1))) (cbL (n := side M h)) U η (fun z => (ω z : Bool)) u : ℝ) : ℂ)) (c / P.p.ek h * 3 ^ (k + 1)) := fun x u k hk => by
    by_cases hu : cbL (n := side M h) u ∈ U
    · refine (Sys.NB.of_reads (s := W.swi) x ({cbL (n := side M h) u} : Finset (Si (side M (h + 1)))) (abs_nonneg (η u)) (fun ω ω' e => ?_) fun ω => ?_).mono ?_
      · exact congrArg (fun r : ℝ => (r : ℂ)) (labS_congr (e _ (Finset.mem_singleton_self _)))
      · rw [Complex.norm_real, Real.norm_eq_abs]
        exact labS_le
      · calc W.wt x {cbL (n := side M h) u} * |η u| ≤ (a (cbL (n := side M h) u) * 3 ^ (k + 1)) * |η u| := mul_le_mul_of_nonneg_right (swW_one h1 x _ hk) (abs_nonneg _)
          _ = (a (cbL (n := side M h) u) * |η u|) * 3 ^ (k + 1) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (hη u hu) (by positivity)
    · refine (CoP.nb0 (s := W.swi) x (by positivity)).congr fun ω => ?_
      exact (congrArg (fun r : ℝ => (r : ℂ)) (labS_off hu)).trans Complex.ofReal_zero
  have h0 : ∀ (x : Si (side M g.N)) (j : Fin 2), W.swi.NB x (fun ω => ((labS (Q := Si (side M (h + 1))) (cbL (n := side M h)) U η (fun z => (ω z : Bool)) (Sum.inl (prj g.N (h + 1) x, j)) : ℝ) : ℂ)) (c / P.p.ek h * 3) := fun x j =>
    (hlab x (Sum.inl (prj g.N (h + 1) x, j)) 0 (le_of_eq (MiP.dT_self _))).mono (by norm_num)
  have hfin : ∀ K' : ℝ, 0 ≤ K' → K' ≤ 6 * 3 ^ 9 → P.p.ep h * (c / P.p.ek h * K') ≤ τ * (1 / 5 : ℝ) ^ (g.N - (h + 1)) := fun K' h0' hK' => by
    calc P.p.ep h * (c / P.p.ek h * K') = K' * c * (1 / 5 : ℝ) ^ (g.N - (h + 1)) := by rw [hep]; field_simp
      _ ≤ τ * (1 / 5 : ℝ) ^ (g.N - (h + 1)) := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hK' hc).trans hτ) h5.le
  refine ⟨fun x => NeP.snd_NB (s := s) (s' := W.swi) (q := x) (F := fun ω => dsZ (n := side M h) (P.p.ep h) (fun u => (labS (Q := Si (side M (h + 1))) (cbL (n := side M h)) U η (fun z => (ω z : Bool)) u : ℂ)) (prj g.N (h + 1) x)) ?_,
    fun x => NeP.snd_NB (s := s) (s' := W.swi) (q := x) (F := fun ω => dsZ' (n := side M h) (P.p.ep h) (fun u => (labS (Q := Si (side M (h + 1))) (cbL (n := side M h)) U η (fun z => (ω z : Bool)) u : ℂ)) (prj g.N (h + 1) x)) ?_,
    fun x μ => NeP.snd_NB (s := s) (s' := W.swi) (q := x) (F := fun ω => dsB (n := side M h) (P.p.ep h) (fun u => (labS (Q := Si (side M (h + 1))) (cbL (n := side M h)) U η (fun z => (ω z : Bool)) u : ℂ)) (prj g.N (h + 1) x, μ)) ?_⟩
  · have h2 := ((h0 x 0).add ((h0 x 1).const_mul Complex.I)).const_mul ((P.p.ep h : ℝ) : ℂ)
    refine h2.mono ?_
    rw [hne, Complex.norm_I, one_mul]
    refine le_trans (le_of_eq ?_) (hfin 6 (by norm_num) (by norm_num))
    ring
  · have h2 := ((h0 x 0).sub ((h0 x 1).const_mul Complex.I)).const_mul ((P.p.ep h : ℝ) : ℂ)
    refine h2.mono ?_
    rw [hne, Complex.norm_I, one_mul]
    refine le_trans (le_of_eq ?_) (hfin 6 (by norm_num) (by norm_num))
    ring
  · have h2 := (TaP.extB_NB (n := side M h) (s := W.swi) (q := x) (P := c / P.p.ek h * 3 ^ 9) (by positivity) (fun ω b => ((labS (Q := Si (side M (h + 1))) (cbL (n := side M h)) U η (fun z => (ω z : Bool)) (Sum.inr b) : ℝ) : ℂ)) (prj g.N (h + 1) x, μ)
      fun b' hb' => hlab x (Sum.inr b') 8 hb').const_mul ((P.p.ep h : ℝ) : ℂ)
    refine h2.mono ?_
    rw [hne]
    refine le_trans (le_of_eq ?_) (hfin (6 * 3 ^ 9) (by norm_num) le_rfl)
    ring

/-- the class of the references with a larger number `t`. -/
theorem adm_mono {t t' : ℝ} (hcR : 0 ≤ cR) (hO : 0 ≤ P.Omg K h) (ht : t ≤ t') {s : Sys (Si (side M g.N))} {w : Wd M} {Y : s.Om → (↥J → Bool) → Yy (side M h)} (H : P.Adm K cR t h s K₁ J w Y) : P.Adm K cR t' h s K₁ J w Y where
  A1 := H.A1
  A2 := H.A2
  A3 := fun k q hq => by
    obtain ⟨lam, F, h1, h2, h3⟩ := H.A3 k q hq
    exact ⟨lam, F, MiP.FBd.mono' h1 (mul_le_mul_of_nonneg_right ht hcR), fun ω p hp => (h2 ω p hp).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht hO) (by positivity)), h3⟩
  A4 := H.A4

/-- the systems of the step with switches of the labels. -/
theorem sys_step (hA : 0 ≤ A.γ) (hh : h < g.N) {s : Sys (Si (side M g.N))} {r : ℝ} {hr : 0 ≤ r} (hs : AdmSys A.γ h s J r hr) {a : Si (side M (h + 1)) → ℝ} (ha : ∀ z, 1 ≤ a z) (hr₂ : 0 ≤ 7 / 10 * A.γ) (hr' : 0 ≤ A.γ / 80) :
    AdmSys A.γ (h + 1) (s.prod (swW g hh a ha (7 / 10 * A.γ) hr₂).swi) J (A.γ / 80) hr' := by
  refine ⟨by linarith, ?_⟩
  have h0 : s.Lip dT 1 (9 / 10 * A.γ * (1 / 5 : ℝ) ^ (g.N - h)) := TyR.sys_fst hs.2
  have h1 : (swW g hh a ha (7 / 10 * A.γ) hr₂).swi.Lip dT 1 (7 / 10 * A.γ * (1 / 5 : ℝ) ^ (g.N - (h + 1))) := netWts_lip (d := dT) (pl := fun z => MiP.fib g.N (h + 1) z) a (7 / 10 * A.γ * (1 / 5 : ℝ) ^ (g.N - (h + 1))) (fun z => fib_ne' hh z) ha (by positivity) _
  have h2 : (regW (h + 1) J (A.γ / 80) hr').swi.Lip dT 1 (A.γ / 80 * (1 / 5 : ℝ) ^ (g.N - (h + 1))) := netWts_lip (d := dT) (pl := fun c : ↥J => plW c.1) (fun _ : ↥J => (1 : ℝ)) (A.γ / 80 * (1 / 5 : ℝ) ^ (g.N - (h + 1))) (fun c => plW_ne c.1) (fun _ => le_refl 1) (by positivity) _
  have h3 := (prodNB s (swW g hh a ha (7 / 10 * A.γ) hr₂).swi (MiP.lft (M := M) (N := g.N) (i := h + 1) hh 0)).2.2.2.1 dT 1 1 _ _ zero_le_one zero_le_one h0 h1
  have h4 := (prodNB (s.prod (swW g hh a ha (7 / 10 * A.γ) hr₂).swi) (regW (h + 1) J (A.γ / 80) hr').swi (MiP.lft (M := M) (N := g.N) (i := h + 1) hh 0)).2.2.2.1 dT (1 * 1) 1 _ _ (by norm_num) zero_le_one h3 h2
  rw [one_mul, one_mul] at h4
  refine TaP.lip_mono h4 ?_
  have e : (1 / 5 : ℝ) ^ (g.N - h) = 1 / 5 * (1 / 5 : ℝ) ^ (g.N - (h + 1)) := by rw [← pow_succ']; congr 1; omega
  have h5 : (0 : ℝ) < (1 / 5 : ℝ) ^ (g.N - (h + 1)) := by positivity
  rw [e]; nlinarith

end

end VeP

end

end PaperLean

namespace PaperLean

noncomputable section

namespace VeP

open NewLeanP5 (cd dT)

variable {M κ : ℕ} [NeZero M] {g : Geom M κ}

/-! ## the lemmas that are used, for given parameters -/

def AdN [LamR] (P : RPar g) (A : RBase) (K cR : ℝ) : Prop := ∀ h, h < g.N → ∀ (K₁ J : Fam g) (w : Wd M) (s sL : Sys (Si (side M g.N))) (r r' : ℝ) (hr : 0 ≤ r) (hr' : 0 ≤ r') (Y : s.Om → (↥J → Bool) → Yy (side M h)),
  IsFam g (K₁ ∪ J) → Disjoint K₁ J → AdmSys A.γ h s J r hr → AdmSys A.γ (h + 1) (s.prod sL) J r' hr' → P.Adm K cR 1 h s K₁ J w Y → ∀ S, P.ShOK K h K₁ J S →
    ∀ lab : (s.prod sL).Om → Lb (side M h) → ℝ, (∀ ω u, |lab ω u| ≤ 2 * K ^ 2 * P.pk (h + 1)) →
      DBd g.N (h + 1) (s.prod sL) (fun ω => dsZ (n := side M h) (P.p.ep h) fun u => (lab ω u : ℂ)) (fun ω => dsZ' (n := side M h) (P.p.ep h) fun u => (lab ω u : ℂ)) (fun ω => dsB (n := side M h) (P.p.ep h) fun u => (lab ω u : ℂ)) (cR / (40 * A.k.Cm)) →
        ∃ gam : (s.prod sL).Om → (↥J → Bool) → Si (side M (h + 1)) → Circle, (∀ ω k, ∀ x ∈ HO (stK K₁ J k) h, gam ω k x = 1) ∧
          (∀ k x, (s.prod sL).NB x (fun ω => ((gam ω k (prj g.N (h + 1) x) : Circle) : ℂ)) 2) ∧
          P.Adm K cR (1 / 2) (h + 1) (s.prod sL) K₁ J w fun ω k => gY (gam ω k) (P.stepY h K₁ J w Y S (fstO ω) k (lab ω))

def RegP [LamR] (P : RPar g) : Prop := ∀ h, h ≤ g.N → ∀ σ : Fam g,
  (∀ (lam : Si (side M h) → Circle) (y : Yy (side M h)) (w : Wd M), (∀ q, (P.Fh h).mS σ (gY lam y) (lamW h lam w) q = (P.Fh h).mS σ y w q ∧ (P.Fh h).WS σ (gY lam y) (lamW h lam w) q = (P.Fh h).WS σ y w q) ∧
    ∀ i q, (P.Fh h).tS σ (gY lam y) (lamW h lam w) i q = (P.Fh h).tS σ y w i q) ∧
  (IsFam g σ → ∀ (y : Yy (side M h)) (w w' : Wd M), HeldEq h σ w w' → (∀ q, (P.Fh h).mS σ y w q = (P.Fh h).mS σ y w' q ∧ (P.Fh h).WS σ y w q = (P.Fh h).WS σ y w' q) ∧ ∀ i q, (P.Fh h).tS σ y w i q = (P.Fh h).tS σ y w' i q) ∧
  (∀ q, Measurable (fun z : Yy (side M h) × Wd M => (P.Fh h).mS σ z.1 z.2 q) ∧ Measurable (fun z : Yy (side M h) × Wd M => (P.Fh h).WS σ z.1 z.2 q)) ∧
  ∀ i q, Measurable (fun z : Yy (side M h) × Wd M => (P.Fh h).tS σ z.1 z.2 i q)

example [LamR] : AdmStepN = RLem fun A K cR => fun {_ _} _ {_} P => AdN P A K cR := rfl
example [LamR] : RegLaw = RLem fun _ _ _ => fun {_ _} _ {_} P => RegP P := rfl

/-- what is given at the height `h`. -/
structure Dat [LamR] (P : RPar g) (A : RBase) (K cR Cc : ℝ) (h : ℕ) (K₁ J : Fam g) (w : Wd M) (s : Sys (Si (side M g.N))) (r : ℝ) (hr : 0 ≤ r) (Y : s.Om → (↥J → Bool) → Yy (side M h)) : Prop where
  num : TyR.Num P A K cR Cc h
  cR0 : 0 < cR
  γ0 : 0 < A.γ
  γ1 : 64 * A.γ ≤ 1
  adN : AdN P A K cR
  reg : RegP P
  fam : IsFam g (K₁ ∪ J)
  dis : Disjoint K₁ J
  sys : AdmSys A.γ h s J r hr
  adm : P.Adm K cR 1 h s K₁ J w Y

theorem stK_sub (K₁ J : Fam g) (k : ↥J → Bool) : stK K₁ J k ⊆ K₁ ∪ J := by
  unfold stK
  refine Finset.union_subset_union_right fun c hc => ?_
  obtain ⟨c', -, rfl⟩ := Finset.mem_image.1 hc
  exact c'.2

theorem fam_sub {σ σ' : Fam g} (h : IsFam g σ) (hs : σ' ⊆ σ) : IsFam g σ' := ⟨fun s hs' => h.1 s (hs hs'), fun s h1 s' h2 => h.2 s (hs h1) s' (hs h2)⟩

theorem RR_mono {σ σ' : Fam g} (h : IsFam g σ) (hs : σ' ⊆ σ) {i : ℕ} (hi : i ≤ g.N) : RR σ' i ⊆ RR σ i := by
  rw [GeP.RR_union h hi, GeP.RR_union (fam_sub h hs) hi]
  exact Finset.biUnion_subset_biUnion_of_subset_left _ hs

theorem HO_mono {σ σ' : Fam g} (h : IsFam g σ) (hs : σ' ⊆ σ) {i : ℕ} (hi : i < g.N) : HO σ' i ⊆ HO σ i := by
  rw [GeP.HO_union h hi, GeP.HO_union (fam_sub h hs) hi]
  exact Finset.biUnion_subset_biUnion_of_subset_left _ hs

/-! ## covariance with held labels that do not change -/

/-- the cube of a label, as a site of the height `h+1`. -/
def cbh (M : ℕ) [NeZero M] (h : ℕ) : Lb (side M h) → Si (side M (h + 1)) := cbL (n := side M h)

theorem dnTo_lt {h i : ℕ} (hi : i + 1 ≠ h) (x : Si (side M (i + 1))) : dnTo (M := M) h (i + 1) x = dnTo h i (bl (n := side M i) x) := by
  show (if e : i + 1 = h then (e ▸ x : Si (side M h)) else dnTo h i (bl (n := side M i) x)) = _
  exact dite_eq_right hi

theorem dn_RR (σ : Fam g) {h : ℕ} : ∀ n, h ≤ n → n ≤ g.N → ∀ z ∈ RR σ n, dnTo (M := M) h n z ∈ RR σ h := by
  intro n
  induction n with
  | zero =>
    intro h1 _ z hz
    have : h = 0 := by omega
    subst this
    unfold dnTo; rw [dite_eq_left rfl]; exact hz
  | succ n ih =>
    intro h1 h2 z hz
    by_cases e : n + 1 = h
    · subst e
      unfold dnTo; rw [dite_eq_left rfl]; exact hz
    · rw [dnTo_lt e]
      refine ih (by omega) (by omega) _ ?_
      rw [GeP.RR_image σ (show n < g.N by omega)]
      exact Finset.mem_image_of_mem _ (GeP.RR_sub σ n hz)

theorem held_same {σ : Fam g} {h : ℕ} (w : Wd M) {lam : Si (side M (h + 1)) → Circle} (hl : ∀ x ∈ RR σ (h + 1), lam x = 1) : HeldEq (h + 1) σ (lamW (h + 1) lam w) w := by
  intro i hi hiN x hx
  unfold lamW
  rw [ite_eq_left hi]
  refine ⟨?_, fun _ _ => rfl⟩
  have h1 : dnTo (M := M) (h + 1) (i + 1) x ∈ RR σ (h + 1) := by
    rw [dnTo_lt (by omega)]
    refine dn_RR σ i hi hiN.le _ ?_
    rw [GeP.RR_image σ hiN]
    exact Finset.mem_image_of_mem _ hx
  show (lam (dnTo (h + 1) (i + 1) x) : ℂ) * (w i).1 x = _
  rw [hl _ h1, Circle.coe_one, one_mul]

theorem reg_cov [LamR] {P : RPar g} (hR : RegP P) {h : ℕ} (hh : h < g.N) {σ : Fam g} (hσ : IsFam g σ) (w : Wd M) {lam : Si (side M (h + 1)) → Circle} (hl : ∀ x ∈ HO σ h, lam x = 1) (y : Yy (side M (h + 1))) :
    (∀ q, (P.Fh (h + 1)).mS σ (gY lam y) w q = (P.Fh (h + 1)).mS σ y w q ∧ (P.Fh (h + 1)).WS σ (gY lam y) w q = (P.Fh (h + 1)).WS σ y w q) ∧ ∀ i q, (P.Fh (h + 1)).tS σ (gY lam y) w i q = (P.Fh (h + 1)).tS σ y w i q := by
  have h1 := held_same (σ := σ) (h := h) w fun x hx => hl x (GeP.RR_sub σ h hx)
  obtain ⟨a, b, -⟩ := hR (h + 1) hh σ
  have a1 := a lam y w
  have b1 := b hσ (gY lam y) _ _ h1
  exact ⟨fun q => ⟨(b1.1 q).1.symm.trans (a1.1 q).1, (b1.1 q).2.symm.trans (a1.1 q).2⟩, fun i q => (b1.2 i q).symm.trans (a1.2 i q)⟩

/-! ## the numbers of the switches -/

section
variable {Q L : Type} [Fintype Q] [Fintype L]

/-- the size of the labels over a cube. -/
def mz (cb : L → Q) (η : L → ℝ) (z : Q) : ℝ := ∑ u ∈ labs cb {z}, |η u|

theorem mz_nn (cb : L → Q) (η : L → ℝ) (z : Q) : 0 ≤ mz cb η z := sum_abs_nn _ _
theorem mz_ge {cb : L → Q} (η : L → ℝ) (u : L) : |η u| ≤ mz cb η (cb u) :=
  Finset.single_le_sum (f := fun u => |η u|) (fun _ _ => abs_nonneg _) (SeP.mem_labs.2 (Finset.mem_singleton_self _))
theorem mz_sum {cb : L → Q} (η : L → ℝ) {U : Finset Q} {z : Q} (hz : z ∈ U) : mz cb η z ≤ ∑ u ∈ labs cb U, |η u| :=
  Finset.sum_le_sum_of_subset_of_nonneg (fun u hu => by
    rw [SeP.mem_labs] at hu ⊢; rwa [Finset.mem_singleton.1 hu]) fun _ _ _ => abs_nonneg _
theorem mz_le {cb : L → Q} (hcb : ∀ z, (labs cb {z}).card ≤ 5) {η : L → ℝ} {PP : ℝ} (hP : 0 ≤ PP) (hη : ∀ u, |η u| ≤ PP) (z : Q) : mz cb η z ≤ 5 * PP := by
  refine (Finset.sum_le_sum fun u _ => hη u).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcb z) hP

theorem wa_on {cb : L → Q} {U : Finset Q} {η : L → ℝ} {c K : ℝ} {z : Q} (h : z ∈ U) : (if z ∈ U then c / mz cb η z else K) = c / mz cb η z := ite_eq_left h

theorem Mix_z0 {cb : L → Q} {U : Finset Q} {η : L → ℝ} {z : Q} (hz : z ∈ U) (h0 : mz cb η z = 0) {Ω : Type} (f : (L → ℝ) → Ω → ℂ) (ω : Ω) : Mix cb U f η ω = 0 := by
  refine Mix_zero hz fun S _ => ?_
  have h1 : ∀ u, cb u = z → η u = 0 := fun u hu => by
    have := mz_ge (cb := cb) η u
    rw [hu] at this
    exact abs_nonpos_iff.1 (this.trans h0.le)
  have h2 : cut cb (insert z S) η = cut cb S η := by
    funext u
    unfold cut
    by_cases hu : cb u = z
    · rw [h1 u hu]; simp
    · simp [hu]
  rw [h2]

/-- the numbers of the switches. -/
def wa (cb : L → Q) (U : Finset Q) (η : L → ℝ) (c K : ℝ) (z : Q) : ℝ := if z ∈ U then c / mz cb η z else K

theorem wa_ge {cb : L → Q} {U : Finset Q} {η : L → ℝ} {c K PP : ℝ} (hc : K * (5 * PP) ≤ c) (hK : 0 ≤ K) (hm : ∀ z ∈ U, 0 < mz cb η z) (hm5 : ∀ z, mz cb η z ≤ 5 * PP) (z : Q) : K ≤ wa cb U η c K z := by
  unfold wa; split_ifs with h
  · rw [le_div_iff₀ (hm z h)]; exact (mul_le_mul_of_nonneg_left (hm5 z) hK).trans hc
  · exact le_rfl

/-- the bound of a mixed difference from the weights of the switches. -/
theorem wt_bd {cb : L → Q} {U : Finset Q} (hU : U.Nonempty) {η : L → ℝ} {c K K' PP β n W B : ℝ} (hc : 0 < c) (hK' : 0 < K') (hP : 0 < PP) (hB : 0 ≤ B) (hm : ∀ z ∈ U, 0 < mz cb η z) (hm5 : ∀ z, mz cb η z ≤ 5 * PP)
    (hW : (∏ z ∈ U, wa cb U η c K z / K') * Real.exp (β * n) ≤ 27 ^ U.card * W) :
    2 ^ U.card * B / W ≤ B * (54 * (K' * (5 * PP)) / c) ^ U.card * Real.exp (-β * n) * (PP⁻¹ * ∑ u ∈ labs cb U, |η u|) := by
  set pm : ℝ := ∏ z ∈ U, mz cb η z with hpm
  have hpm0 : 0 < pm := Finset.prod_pos hm
  have e1 : ∏ z ∈ U, wa cb U η c K z / K' = (c / K') ^ U.card / pm := by
    rw [hpm, ← Finset.prod_const, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun z hz => ?_
    unfold wa; rw [ite_eq_left hz]; field_simp
  rw [e1] at hW
  have hW0 : 0 < W := by
    have : 0 < (27 : ℝ) ^ U.card * W := lt_of_lt_of_le (by positivity) hW
    exact pos_of_mul_pos_right this (by positivity)
  obtain ⟨z₀, hz₀⟩ := hU
  have h1 : pm ≤ (5 * PP) ^ U.card * (PP⁻¹ * ∑ u ∈ labs cb U, |η u|) := by
    rw [hpm, ← Finset.mul_prod_erase U _ hz₀]
    have h2 : ∏ z ∈ U.erase z₀, mz cb η z ≤ (5 * PP) ^ (U.erase z₀).card := by
      rw [← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun z _ => mz_nn _ _ _) fun z _ => hm5 z
    rw [Finset.card_erase_of_mem hz₀] at h2
    have h3 := mz_sum (cb := cb) η hz₀
    have h4 := sum_abs_nn (labs cb U) η
    have h5 : (5 * PP) ^ U.card = (5 * PP) ^ (U.card - 1) * (5 * PP) := by
      rw [← pow_succ, Nat.sub_add_cancel (Finset.card_pos.2 ⟨z₀, hz₀⟩)]
    calc mz cb η z₀ * ∏ z ∈ U.erase z₀, mz cb η z ≤ (∑ u ∈ labs cb U, |η u|) * (5 * PP) ^ (U.card - 1) := mul_le_mul h3 h2 (Finset.prod_nonneg fun z _ => mz_nn _ _ _) h4
      _ ≤ (∑ u ∈ labs cb U, |η u|) * (5 * PP) ^ (U.card - 1) * 5 := le_mul_of_one_le_right (by positivity) (by norm_num)
      _ = _ := by rw [h5]; field_simp
  rw [div_le_iff₀ hW0]
  have h6 : (c / K') ^ U.card * Real.exp (β * n) ≤ 27 ^ U.card * W * pm := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hpm0] at hW; exact hW
  have hs0 : 0 ≤ PP⁻¹ * ∑ u ∈ labs cb U, |η u| := mul_nonneg (by positivity) (sum_abs_nn _ _)
  have e2 : (54 * (K' * (5 * PP)) / c) ^ U.card = 2 ^ U.card * 27 ^ U.card * (5 * PP) ^ U.card * (K' / c) ^ U.card := by
    rw [← mul_pow, ← mul_pow, ← mul_pow]; congr 1; ring
  have e3 : (K' / c) ^ U.card * (c / K') ^ U.card = 1 := by
    rw [← mul_pow]; have : K' / c * (c / K') = 1 := by field_simp
    rw [this, one_pow]
  have e4 : Real.exp (-β * n) * Real.exp (β * n) = 1 := by rw [← Real.exp_add]; simp
  calc 2 ^ U.card * B = B * 2 ^ U.card * ((K' / c) ^ U.card * (c / K') ^ U.card) * (Real.exp (-β * n) * Real.exp (β * n)) := by rw [e3, e4]; ring
    _ = B * 2 ^ U.card * (K' / c) ^ U.card * Real.exp (-β * n) * ((c / K') ^ U.card * Real.exp (β * n)) := by ring
    _ ≤ B * 2 ^ U.card * (K' / c) ^ U.card * Real.exp (-β * n) * (27 ^ U.card * W * pm) := mul_le_mul_of_nonneg_left h6 (by positivity)
    _ ≤ B * 2 ^ U.card * (K' / c) ^ U.card * Real.exp (-β * n) * (27 ^ U.card * W * ((5 * PP) ^ U.card * (PP⁻¹ * ∑ u ∈ labs cb U, |η u|))) := by gcongr
    _ = _ := by rw [e2]; ring

end

/-! ## the bound of a mixed difference for a function with regions -/

/-- the constant of the labels. -/
def C2k [LamR] (A : RBase) : ℝ := 6 * 3 ^ 9 * (40 * A.k.Cm)

theorem C2k_pos [LamR] (A : RBase) : 0 < C2k A := by unfold C2k; have := A.k.Cm_le; positivity

section
variable [LamR]
variable {P : RPar g} {A : RBase} {K cR Cc : ℝ} {h : ℕ} {K₁ J : Fam g} {w : Wd M} {s : Sys (Si (side M g.N))} {r : ℝ} {hr : 0 ≤ r} {Y : s.Om → (↥J → Bool) → Yy (side M h)}

/-- the number of the labels in units of `1/e`. -/
def cl0 (P : RPar g) (A : RBase) (cR : ℝ) (h : ℕ) : ℝ := cR / C2k A / P.p.ek h

theorem card5 (z : Si (side M (h + 1))) : (labs (cbh M h) {z}).card ≤ 5 := by
  have h1 := ((flucCoord (side M h)).2.2.2.2 z).2
  have e : ∀ u, u ∈ labs (cbh M h) {z} ↔ cbL (n := side M h) u = z := fun u => SeP.mem_labs.trans Finset.mem_singleton
  refine le_trans (Finset.card_le_card fun u hu => ?_) h1
  exact (@Finset.mem_filter _ _ (_) _ _).2 ⟨Finset.mem_univ u, (e u).1 hu⟩

/-- **one step with switches of the labels** is admissible. -/
theorem step_adm (D : Dat P A K cR Cc h K₁ J w s r hr Y) {S : (↥J → Bool) → Lb (side M h) → ℝ} (hS : P.ShOK K h K₁ J S) (hsm : K * (5 * P.PP h) ≤ cl0 P A cR h) {U : Finset (Si (side M (h + 1)))} {η : Lb (side M h) → ℝ} (hη : ∀ u, |η u| ≤ P.PP h)
    (hm : ∀ z ∈ U, 0 < mz (cbh M h) η z) (ha : ∀ z, 1 ≤ wa (cbh M h) U η (cl0 P A cR h) K z) (hr₂ : 0 ≤ 7 / 10 * A.γ) (hr' : 0 ≤ A.γ / 80) :
    let W := swW g D.num.hh (wa (cbh M h) U η (cl0 P A cR h) K) ha (7 / 10 * A.γ) hr₂
    AdmSys A.γ (h + 1) (s.prod W.swi) J (A.γ / 80) hr' ∧
    ∃ gam : (s.prod W.swi).Om → (↥J → Bool) → Si (side M (h + 1)) → Circle, (∀ ω k, ∀ x ∈ HO (stK K₁ J k) h, gam ω k x = 1) ∧
      P.Adm K cR 1 (h + 1) (s.prod W.swi) K₁ J w fun ω k => gY (gam ω k) (P.stepY h K₁ J w Y S (fstO ω) k (labS (cbh M h) U η (fun z => (sndO ω z : Bool)))) := by
  intro W
  have hsys := sys_step (g := g) (A := A) D.γ0.le D.num.hh D.sys ha hr₂ hr'
  refine ⟨hsys, ?_⟩
  have hek := TyR.ek_pos D.num
  have hC2 := C2k_pos A
  have hCm : 0 < A.k.Cm := lt_of_lt_of_le one_pos A.k.Cm_le
  have hγ1 := D.γ1
  have hcR := D.cR0
  obtain ⟨gam, h1, -, h2⟩ := D.adN h D.num.hh K₁ J w s W.swi r (A.γ / 80) hr hr' Y D.fam D.dis D.sys hsys D.adm S hS
    (fun ω => labS (cbh M h) U η (fun z => (sndO ω z : Bool))) (fun ω u => by
      refine (labS_le.trans (hη u)).trans ?_
      rw [TyR.PP_eq D.num]
      have := TyR.pk_nn (P := P) (h + 1)
      have h3 : 0 ≤ K ^ 2 * P.pk (h + 1) := by positivity
      linarith)
    (labS_bd (c := cR / C2k A) D.num s ha hr₂ (by linarith) (by positivity) (fun u hu => by
      have h3 : 0 < mz (cbh M h) η (cbh M h u) := hm _ hu
      have h4 : |η u| ≤ mz (cbh M h) η (cbh M h u) := mz_ge η u
      have h5 : wa (cbh M h) U η (cl0 P A cR h) K (cbh M h u) = cl0 P A cR h / mz (cbh M h) η (cbh M h u) := ite_eq_left hu
      show wa (cbh M h) U η (cl0 P A cR h) K (cbh M h u) * |η u| ≤ _
      rw [h5, div_mul_eq_mul_div, div_le_iff₀ h3]
      exact mul_le_mul_of_nonneg_left h4 (by unfold cl0; positivity)) (le_of_eq (by unfold C2k; field_simp)))
  refine ⟨gam, h1, adm_mono hcR.le ?_ (by norm_num) h2⟩
  have hK := D.num.K1
  have := TyR.pk_nn (P := P) (h + 1)
  have he : 0 ≤ P.p.eh (h + 1) := hek.le
  unfold RPar.Omg; positivity

/-- **functions with regions**: the mixed differences in the fluctuation, from a bound for all admissible families of the height `h+1`. -/
theorem sw_bd (D : Dat P A K cR Cc h K₁ J w s r hr Y) {S : (↥J → Bool) → Lb (side M h) → ℝ} (hS : P.ShOK K h K₁ J S) (hSe : ∀ ω k, P.shf h (stK K₁ J k) (Y ω k) w = S k) (hsm : K * (5 * P.PP h) ≤ cl0 P A cR h) (hP : 0 < P.PP h) (hr' : 0 ≤ A.γ / 80)
    (G : Fam g → Yy (side M (h + 1)) → ℝ) {x : Si (side M g.N)} {B : ℝ} (hcov : ∀ (k : ↥J → Bool) (lam : Si (side M (h + 1)) → Circle) (y : Yy (side M (h + 1))), (∀ x ∈ HO (stK K₁ J k) h, lam x = 1) → G (stK K₁ J k) (gY lam y) = G (stK K₁ J k) y)
    (hB : ∀ (sL : Sys (Si (side M g.N))) (Y' : (s.prod sL).Om → (↥J → Bool) → Yy (side M (h + 1))), AdmSys A.γ (h + 1) (s.prod sL) J (A.γ / 80) hr' → P.Adm K cR 1 (h + 1) (s.prod sL) K₁ J w Y' →
      (sysJ (h + 1) (s.prod sL) J (A.γ / 80) hr').NB x (fun ω => ((G (stK K₁ J (kapO ω)) (Y' (ordO ω) (kapO ω)) : ℝ) : ℂ)) B)
    (hB0 : 0 ≤ B) {U : Finset (Si (side M (h + 1)))} (hU : U.Nonempty) {η : Lb (side M h) → ℝ} (hη : ∀ u, |η u| ≤ P.PP h) :
    (sysJ (h + 1) s J (A.γ / 80) hr').NB x (Mix (cbh M h) U (fun η ω => ((G (stK K₁ J (kapO ω)) (P.cS h (stK K₁ J (kapO ω)) (Y (ordO ω) (kapO ω)) w η) : ℝ) : ℂ)) η)
      (B * (54 * (1 * (5 * P.PP h)) / cl0 P A cR h) ^ U.card * Real.exp (-(7 / 10 * A.γ) * (nq dT (prj g.N (h + 1) x) U : ℝ)) * ((P.PP h)⁻¹ * ∑ u ∈ labs (cbh M h) U, |η u|)) := by
  have hγ := D.γ0
  have hγ1 := D.γ1
  have hK := D.num.K1
  have hc0 : 0 < cl0 P A cR h := by have := D.cR0; have := C2k_pos A; have := TyR.ek_pos D.num; unfold cl0; positivity
  have hrhs : 0 ≤ B * (54 * (1 * (5 * P.PP h)) / cl0 P A cR h) ^ U.card * Real.exp (-(7 / 10 * A.γ) * (nq dT (prj g.N (h + 1) x) U : ℝ)) * ((P.PP h)⁻¹ * ∑ u ∈ labs (cbh M h) U, |η u|) := by
    have := sum_abs_nn (labs (cbh M h) U) η
    positivity
  by_cases hm : ∀ z ∈ U, 0 < mz (cbh M h) η z
  swap
  · push Not at hm
    obtain ⟨z, hz, h0⟩ := hm
    exact (CoP.nb0 x hrhs).congr fun ω => Mix_z0 hz (le_antisymm h0 (mz_nn _ _ _)) _ ω
  have hm5 := mz_le (cb := cbL (n := side M h)) (card5 (M := M) (h := h)) hP.le hη
  have ha : ∀ z, 1 ≤ wa (cbh M h) U η (cl0 P A cR h) K z := fun z => hK.trans (wa_ge hsm (by linarith) hm hm5 z)
  have hr₂ : 0 ≤ 7 / 10 * A.γ := by positivity
  obtain ⟨hsys, gam, hg1, hY'⟩ := step_adm D hS hsm hη hm ha hr₂ hr'
  set W := swW g D.num.hh (wa (cbh M h) U η (cl0 P A cR h) K) ha (7 / 10 * A.γ) hr₂ with hW
  have h1 := hB W.swi _ hsys hY'
  have h2 := mix0 s W (regW (h + 1) J (A.γ / 80) hr') (regW (h + 1) J (A.γ / 80) hr') x (fun _ => le_rfl)
    (fun k ω b => ((G (stK K₁ J k) (P.cS h (stK K₁ J k) (Y ω k) w (labS (cbh M h) U η b)) : ℝ) : ℂ)) (B := B) (h1.congr fun ω => by
      refine congrArg (fun r : ℝ => (r : ℂ)) ?_
      refine Eq.trans ?_ (hcov _ _ _ (hg1 (ordO ω) (kapO ω))).symm
      refine congrArg (G _) ?_
      exact congrArg (fun T : Lb (side M h) → ℝ => P.cn h (stK K₁ J (kapO ω)) (Y (fstO (ordO ω)) (kapO ω)) w fun u => T u + labS (cbh M h) U η (fun z => (sndO (ordO ω) z : Bool)) u) (hSe (fstO (ordO ω)) (kapO ω))) U
  have hlow := swW_low (hh := D.num.hh) (ha := ha) (hr₂ := hr₂) (by linarith) x U
  refine (h2.congr fun ω => ?_).mono (wt_bd (K := K) (K' := 1) hU hc0 one_pos hP hB0 hm hm5 (W := W.wt x U) (β := 7 / 10 * A.γ) (n := (nq dT (prj g.N (h + 1) x) U : ℝ)) ?_)
  · unfold Mix
    refine Finset.sum_congr rfl fun S' hS' => ?_
    exact congrArg (fun T => (-1 : ℂ) ^ (U.card - S'.card) * ((G (stK K₁ J (kapO ω)) (P.cS h (stK K₁ J (kapO ω)) (Y (ordO ω) (kapO ω)) w T) : ℝ) : ℂ)) (labS_cut (cb := cbh M h) (Finset.mem_powerset.1 hS') η).symm
  · simp only [div_one]; exact hlow

end

end VeP

end

end PaperLean

namespace PaperLean

noncomputable section

namespace VeP

open NewLeanP5 (cd dT)

variable {M κ : ℕ} [NeZero M] {g : Geom M κ}

/-! ## the hole-free energy is invariant under gauge functions -/

section
variable {N : ℕ}

theorem dif_mul {n : ℕ} (c : ℂ) (α : Bo n → ℂ) (ψ : Si n → ℂ) (b : Bo n) : dif α (fun x => c * ψ x) b = c * dif α ψ b := by unfold dif; ring
theorem lapA_mul {n : ℕ} (c : ℂ) (α : Bo n → ℂ) (ψ : Si n → ℂ) (x : Si n) : lapA α (fun x => c * ψ x) x = c * lapA α ψ x := by
  unfold lapA; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun μ _ => by ring
theorem mea_mul (c : ℂ) (h : ℕ) (α : Bf M N) (ψ : Sc M N) (y : Si (side M h)) : mea N h α (fun x => c * ψ x) y = c * mea N h α ψ y := by
  unfold mea
  rw [mul_left_comm]
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => mul_left_comm _ _ _
theorem dat_mul [LamR] {c c' : ℂ} (hc : c' * c = 1) (h : ℕ) (x₀ : ℝ) (α : Bf M N) (ψ ψ' : Sc M N) (y : Si (side M h)) : PaperLean.dat N h x₀ α (fun x => c * ψ x) (fun x => c' * ψ' x) y = c * PaperLean.dat N h x₀ α ψ ψ' y := by
  unfold PaperLean.dat
  rw [← mea_mul]
  congr 1
  funext x
  rw [lapA_mul, show c' * ψ' x * (c * ψ x) = (c' * c) * (ψ' x * ψ x) by ring, hc]; ring
theorem rsd_mul (c : ℂ) (h : ℕ) (α : Bf M N) (ζ₁ : Sc M (h + 1)) (ζ : Sc M h) (y : Si (side M h)) : rsd N h α (fun x => c * ζ₁ x) (fun x => c * ζ x) y = c * rsd N h α ζ₁ ζ y := by
  unfold rsd
  rw [mul_sub, mul_left_comm]
  congr 2
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ => mul_left_comm _ _ _

/-- the local energy does not see a constant phase. -/
theorem mE_ph [LamR] {c c' : ℂ} (hc : c' * c = 1) (h : ℕ) (x₀ : ℝ) (F : FF M N) (q : Si (side M h)) : mE h x₀ (⟨fun x => c * F.ψ x, fun x => c' * F.ψ' x, F.α⟩ : FF M N) q = mE h x₀ F q := by
  have hc2 : c * c' = 1 := by rw [mul_comm]; exact hc
  have h1 : ∀ i, (⟨fun x => c * F.ψ x, fun x => c' * F.ψ' x, F.α⟩ : FF M N).dat i x₀ = fun y => c * F.dat i x₀ y := fun i => funext fun y => dat_mul hc i x₀ F.α F.ψ F.ψ' y
  have h2 : ∀ i, (⟨fun x => c * F.ψ x, fun x => c' * F.ψ' x, F.α⟩ : FF M N).dat' i x₀ = fun y => c' * F.dat' i x₀ y := fun i => funext fun y => dat_mul hc2 i x₀ (-F.α) F.ψ' F.ψ y
  unfold mE
  congr 1
  · refine Finset.sum_congr rfl fun x _ => ?_
    unfold enD
    dsimp only
    congr 1
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [dif_mul, dif_mul, show c * dif F.α F.ψ (x, μ) * (c' * dif (-F.α) F.ψ' (x, μ)) = (c' * c) * (dif F.α F.ψ (x, μ) * dif (-F.α) F.ψ' (x, μ)) by ring, hc, one_mul]
    · rw [show c' * F.ψ' x * (c * F.ψ x) = (c' * c) * (F.ψ' x * F.ψ x) by ring, hc, one_mul]
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun y _ => ?_
    rw [h1, h1, h2, h2]
    unfold kerE
    dsimp only
    rw [rsd_mul, rsd_mul]
    linear_combination ((5 : ℂ) ^ (N - i) * (rsd N i F.α (F.dat (i + 1) x₀) (F.dat i x₀) y * rsd N i (-F.α) (F.dat' (i + 1) x₀) (F.dat' i x₀) y)) * hc

end

theorem eL_gY [LamR] {P : RPar g} {A : RBase} {K cR Cc : ℝ} {h : ℕ} (hA : A.OK) (H : TyR.Num P A K cR Cc h) (lam : Si (side M (h + 1)) → Circle) (y : Yy (side M (h + 1))) (q : Si (side M (h + 1))) : P.eL h (gY lam y) q = P.eL h y q := by
  have h1 := (H.good.side_le (h + 1) H.hh).2
  have h2 := H.rh100
  have h3 := cenCov A.δ A.Mc A.gM A.k hA.δ_pos hA.Mc_le hA.gM_pos hA.gM_le hA.F1 M g.N (h + 1) (P.rh (h + 1) / 4) H.hh P.p H.good.hδ H.good.hMc H.good.hc₀ H.good.x_pos.le (TyR.pow_xh H) H.good.div (by omega) (by omega) lam y q
  unfold RPar.eL RPar.cL
  rw [h3, mE_ph]
  rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, Circle.norm_coe]; norm_num

/-! ## near a cube that is not over `W c` nothing depends on the state of `c` -/

section
variable {K₁ J : Fam g}

theorem mem_ovW {h : ℕ} {c : Str g.p} {x : Si (side M h)} : x ∈ ovW h c ↔ up M h x ∈ c.WW g := by simp [ovW]

theorem st_HO' (hF : IsFam g (K₁ ∪ J)) {i : ℕ} (hi : i < g.N) {q : Si (side M (i + 1))} (hq : ∀ c ∈ J, q ∉ ovW (i + 1) c) (k : ↥J → Bool) : (q ∈ HO (stK K₁ J k) i ↔ q ∈ HO K₁ i) ∧ (q ∈ RR (stK K₁ J k) (i + 1) ↔ q ∈ RR K₁ (i + 1)) := by
  have hs : K₁ ⊆ stK K₁ J k := Finset.subset_union_left
  have hF' := fam_sub hF (stK_sub K₁ J k)
  have hc : ∀ c ∈ stK K₁ J k, c ∈ K₁ ∨ c ∈ J := fun c hc => Finset.mem_union.1 (stK_sub K₁ J k hc)
  refine ⟨⟨fun h => ?_, fun h => HO_mono hF' hs hi h⟩, ⟨fun h => ?_, fun h => RR_mono hF' hs hi h⟩⟩
  · rw [GeP.HO_union hF' hi, Finset.mem_biUnion] at h
    obtain ⟨c, h1, h2⟩ := h
    rcases hc c h1 with h3 | h3
    · exact HO_mono hF (Finset.singleton_subset_iff.2 (Finset.mem_union_left _ h3) : ({c} : Fam g) ⊆ K₁ ∪ J) hi h2 |> fun _ => by
        rw [GeP.HO_union (fam_sub hF Finset.subset_union_left) hi, Finset.mem_biUnion]; exact ⟨c, h3, h2⟩
    · exact absurd (mem_ovW.2 (GeP.HO_single_WW c hi h2)) (hq c h3)
  · rw [GeP.RR_union hF' hi, Finset.mem_biUnion] at h
    obtain ⟨c, h1, h2⟩ := h
    rcases hc c h1 with h3 | h3
    · rw [GeP.RR_union (fam_sub hF Finset.subset_union_left) hi, Finset.mem_biUnion]; exact ⟨c, h3, h2⟩
    · rw [GeP.RR_single] at h2
      exact absurd (mem_ovW.2 (SbP.R_WW c hi h2)) (hq c h3)

variable [LamR]
variable {P : RPar g} {A : RBase} {K cR Cc : ℝ} {h : ℕ}

theorem st_near (H : TyR.Num P A K cR Cc h) (hF : IsFam g (K₁ ∪ J)) {q : Si (side M (h + 1))} (hq : ∀ c ∈ J, q ∉ ovW (h + 1) c) (k : ↥J → Bool) : nearQ P h (stK K₁ J k) q ↔ nearQ P h K₁ q := by
  unfold nearQ
  rw [(st_HO' hF H.hh hq k).2]
  refine and_congr_right fun _ => exists_congr fun x => ?_
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun h3 => h1 ((TyR.st_HO H.K1 H.good H.hh hF hq (by rw [GeP.dT_comm]; exact h2) k).2 h3), h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun h3 => h1 ((TyR.st_HO H.K1 H.good H.hh hF hq (by rw [GeP.dT_comm]; exact h2) k).1 h3), h2⟩

end

/-! ## the finest level near the violated elements -/

theorem Fh_top [LamR] (P : RPar g) {h : ℕ} (hN : h = g.N) : P.Fh h = P.topF h := by
  unfold RPar.Fh
  have : g.N - h = 0 := by omega
  rw [this]; rfl

theorem topF_congr [LamR] (P : RPar g) {h : ℕ} (σ : Fam g) (w : Wd M) {y y' : Yy (side M h)} {q : Si (side M h)} (h1 : ∀ x, dT q x ≤ 1 → y.1 x = y'.1 x) (h2 : ∀ b : Bo (side M h), dT q b.1 ≤ 1 → y.2 b = y'.2 b) :
    (P.topF h).mS σ y w q = (P.topF h).mS σ y' w q ∧ (P.topF h).WS σ y w q = (P.topF h).WS σ y' w q := by
  have h0 : dT q q ≤ 1 := by rw [MiP.dT_self]; omega
  have e0 := h1 q h0
  refine ⟨?_, ?_⟩
  · show _ + _ + _ = _ + _ + _
    congr 1
    · congr 1
      · congr 1
        refine Finset.sum_congr rfl fun μ _ => ?_
        unfold covD cl
        rw [e0, h1 _ (MiP.dT_ev1 q μ), h2 (q, μ) h0]
      · rw [e0]
    · congr 1
      refine Finset.sum_congr rfl fun r hr => ?_
      have hr' := (Finset.mem_filter.1 hr).2
      unfold plaqU cl
      rw [hr', h2 (q, r.2.1.1) h0, h2 (q, r.2.1.2) h0, h2 (q + ev _ r.2.1.1, r.2.1.2) (MiP.dT_ev1 q _), h2 (q + ev _ r.2.1.2, r.2.1.1) (MiP.dT_ev1 q _)]
  · show P.μ₀ * _ = P.μ₀ * _
    rw [e0]

theorem held_const [LamR] {P : RPar g} {h : ℕ} (hN : h + 1 = g.N) (σ : Fam g) (y : Yy (side M h)) (w : Wd M) {q : Si (side M (h + 1))} (hq : ∀ x, dT q x ≤ 10 → x ∈ HO σ h) (η η' : Lb (side M h) → ℝ) :
    (P.Fh (h + 1)).mS σ (P.cS h σ y w η) w q = (P.Fh (h + 1)).mS σ (P.cS h σ y w η') w q ∧ (P.Fh (h + 1)).WS σ (P.cS h σ y w η) w q = (P.Fh (h + 1)).WS σ (P.cS h σ y w η') w q := by
  rw [Fh_top P hN]
  refine topF_congr P σ w (fun x hx => ?_) fun b hb => ?_
  · unfold RPar.cS
    rw [TyR.cn_fst, TyR.cn_fst, ite_eq_left (hq x (by omega)), ite_eq_left (hq x (by omega))]
  · unfold RPar.cS
    rw [TyR.cn_snd, TyR.cn_snd]
    refine fib_congr (n := side M h) y.2 fun b' hb' => ?_
    unfold lnk
    split_ifs with h1
    · have h2 : b'.1 ∈ HO σ h := hq _ (by have := MiP.dT_tri (n := side M (h + 1)) q b.1 b'.1; have h3 : dT b.1 b'.1 ≤ 9 := hb'; omega)
      unfold TyR.raw
      rw [ite_eq_left h2, ite_eq_left h2]
    · rfl

end VeP

end

end PaperLean

namespace PaperLean

noncomputable section

namespace VeP

/-! ## the orders at least 3 of a power series -/

section
variable {Q' Q L : Type} [Fintype Q] [Fintype L]

theorem nbz {S : Sys Q'} (x : Q') {B : ℝ} (hB : 0 ≤ B) : S.NB x (fun _ => 0) B := (Sys.NB.const x 0).mono (by rw [norm_zero]; exact hB)

theorem nq_lab {d : Q → Q → ℕ} {cb : L → Q} {q : Q} {U : Finset Q} {S : Finset L} (h : ∀ z ∈ U, ∃ u ∈ S, cb u = z) : nq d q U ≤ netp d (fun u : L => ({cb u} : Finset Q)) q S := by
  obtain ⟨G, h1, h2⟩ := netp_spec (d := d) (pl := fun u : L => ({cb u} : Finset Q)) (fun u => Finset.singleton_nonempty _) q S
  refine Nat.sInf_le ⟨G, h1, fun z hz => ?_⟩
  obtain ⟨u, hu, rfl⟩ := h z hz
  obtain ⟨y, hy, hr⟩ := h2 u hu
  exact ⟨y, hy, hr⟩

theorem cut_mo_zero {cb : L → Q} {S : Finset Q} {α : L → ℕ} {u : L} (hu : α u ≠ 0) (h : cb u ∉ S) (η : L → ℝ) : SeP.mo (cut cb S η) α = 0 :=
  Finset.prod_eq_zero (Finset.mem_univ u) (by unfold cut; rw [ite_eq_right h, zero_pow hu])

theorem cut_abs (cb : L → Q) (S : Finset Q) (η : L → ℝ) (u : L) : |cut cb S η u| ≤ |η u| := by
  unfold cut; split_ifs
  · exact le_rfl
  · rw [abs_zero]; exact abs_nonneg _

/-- the mixed difference of a monomial. -/
theorem mix_mo {cb : L → Q} {U : Finset Q} {PP : ℝ} (hP : 0 ≤ PP) {η : L → ℝ} (hη : ∀ u, |η u| ≤ PP) {α : L → ℕ} (h0 : α ≠ 0) :
    (¬ ((∀ u ∈ SeP.sp α, cb u ∈ U) ∧ ∀ z ∈ U, ∃ u ∈ SeP.sp α, cb u = z) → ∑ S ∈ U.powerset, (-1 : ℂ) ^ (U.card - S.card) * ((SeP.mo (cut cb S η) α : ℝ) : ℂ) = 0) ∧
    ((∀ u ∈ SeP.sp α, cb u ∈ U) → ‖∑ S ∈ U.powerset, (-1 : ℂ) ^ (U.card - S.card) * ((SeP.mo (cut cb S η) α : ℝ) : ℂ)‖ ≤ 2 ^ U.card * (PP ^ (SeP.dg α - 1) * ∑ u ∈ labs cb U, |η u|)) := by
  constructor
  · intro h
    rw [not_and_or] at h
    rcases h with h | h
    · push Not at h
      obtain ⟨u, hu, hU⟩ := h
      refine Finset.sum_eq_zero fun S hS => ?_
      rw [cut_mo_zero (SeP.mem_sp.1 hu) fun h1 => hU (Finset.mem_powerset.1 hS h1), Complex.ofReal_zero, mul_zero]
    · push Not at h
      obtain ⟨z, hz, h⟩ := h
      refine NeP.alt_zero U (fun S => ((SeP.mo (cut cb S η) α : ℝ) : ℂ)) z hz fun S _ _ => ?_
      rw [SeP.mo_reads α fun u hu => ?_]
      unfold cut
      have := h u hu
      simp [this]
  · intro h
    refine NeP.alt_norm U (fun S => ((SeP.mo (cut cb S η) α : ℝ) : ℂ)) _ fun S _ => ?_
    rw [Complex.norm_real, Real.norm_eq_abs]
    refine (SeP.mo_lin hP h0 fun u _ => cut_le hP S hη u).trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hP _))
    exact (Finset.sum_le_sum fun u _ => cut_abs cb S η u).trans (Finset.sum_le_sum_of_subset_of_nonneg (fun u hu => SeP.mem_labs.2 (h u hu)) fun _ _ _ => abs_nonneg _)

/-- **the orders at least 3**: a function that is a power series in the labels with coefficients that decay in the network. -/
theorem t3_bd {d : Q → Q → ℕ} {cb : L → Q} (hcb : ∀ z, (labs cb {z}).card ≤ 5) {S : Sys Q'} {x : Q'} {q : Q} {f : (L → ℝ) → S.Om → ℝ} {a : (L → ℕ) → S.Om → ℂ} {D θ PP gE β lam : ℝ} (hD : 0 ≤ D) (hθ : 0 ≤ θ) (hP : 0 < PP) (hg : 0 ≤ β) (hβ : β ≤ gE)
    (hs : 8 * (θ * PP) ≤ 1) (hl1 : lam ≤ 1) (hl : 128 * (θ * PP) ≤ lam) (hl3 : D * (128 * (θ * PP)) ^ 3 ≤ lam ^ 3)
    (ha : ∀ α, S.NB x (a α) (D * θ ^ SeP.dg α * Real.exp (-gE * (netp d (fun u : L => ({cb u} : Finset Q)) q (SeP.sp α) : ℝ))))
    (hf : ∀ η : L → ℝ, (∀ u, |η u| ≤ PP) → ∀ ω, HasSum (fun α => a α ω * ((SeP.mo η α : ℝ) : ℂ)) ((f η ω : ℝ) : ℂ)) :
    (∀ ω, C2 fun η => f η ω) ∧ ∀ U : Finset Q, U.Nonempty → ∀ η : L → ℝ, (∀ u, |η u| ≤ PP) →
      S.NB x (Mix cb U (fun η ω => ((f η ω - T2 (fun η => f η ω) η : ℝ) : ℂ)) η) (lam ^ U.card * (Real.exp (-β * (nq d q U : ℝ)) * (PP⁻¹ * ∑ u ∈ labs cb U, |η u|))) := by
  have hexp1 : ∀ n : ℕ, Real.exp (-gE * (n : ℝ)) ≤ 1 := fun n => Real.exp_le_one_iff.2 (by have := Nat.cast_nonneg (α := ℝ) n; nlinarith)
  have hAb : ∀ ω α, |(a α ω).re| ≤ D * θ ^ SeP.dg α := fun ω α => (Complex.abs_re_le_norm _).trans (((ha α).norm_le ω).trans (mul_le_of_le_one_right (by positivity) (hexp1 _)))
  have hfr : ∀ η : L → ℝ, (∀ u, |η u| ≤ PP) → ∀ ω, HasSum (fun α => (a α ω).re * SeP.mo η α) (f η ω) := fun η hη ω => by
    have h1 := Complex.hasSum_re (hf η hη ω)
    simpa [Complex.re_mul_ofReal] using h1
  have hC := fun ω => ser_C2 (f := fun η => f η ω) (A := fun α => (a α ω).re) hD hθ hP (by linarith) (hAb ω) fun η hη => hfr η hη ω
  refine ⟨fun ω => (hC ω).1, fun U hU η hη => ?_⟩
  -- the series of the orders at least 3
  let t : (L → ℕ) → (L → ℝ) → S.Om → ℂ := fun α η ω => if 3 ≤ SeP.dg α then (((a α ω).re : ℝ) : ℂ) * ((SeP.mo η α : ℝ) : ℂ) else 0
  have hts : ∀ η : L → ℝ, (∀ u, |η u| ≤ PP) → ∀ ω, HasSum (fun α => t α η ω) (((f η ω - T2 (fun η => f η ω) η : ℝ) : ℂ) - (((a 0 ω).re : ℝ) : ℂ)) := fun η hη ω => by
    let G : (L → ℕ) → ℂ := fun α => (((a α ω).re * SeP.mo η α : ℝ) : ℂ)
    have h1 : HasSum G ((f η ω : ℝ) : ℂ) := Complex.hasSum_ofReal.2 (hfr η hη ω)
    have h2 := SeP.low_sum G
    have h3 := hasSum_ite_eq (0 : L → ℕ) (G 0)
    have h4 := (h1.sub h2).sub h3
    have e0 : G 0 = (((a 0 ω).re : ℝ) : ℂ) := by simp [G, SeP.mo]
    have e1 : ∑ u, G (ex1 u) + 1 / 2 * ∑ u, ∑ u', (if u = u' then (2 : ℂ) else 1) * G (ex2 u u') = ((T2 (fun η => f η ω) η : ℝ) : ℂ) := by
      unfold T2
      simp only [(hC ω).2.1, (hC ω).2.2, G, SeP.mo_ex1, SeP.mo_ex2]
      push_cast
      congr 2
      refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun u' _ => ?_
      split_ifs <;> push_cast <;> ring
    rw [e1, e0] at h4
    rw [Complex.ofReal_sub]
    refine h4.congr_fun fun α => ?_
    show t α η ω = _
    by_cases hα : α = 0
    · subst hα
      simp [t, SeP.dg, e0]
    · by_cases h5 : 3 ≤ SeP.dg α
      · simp [t, hα, h5, G]
      · simp [t, hα, h5]
  have hM : ∀ ω, HasSum (fun α => Mix cb U (t α) η ω) (Mix cb U (fun η ω => ((f η ω - T2 (fun η => f η ω) η : ℝ) : ℂ)) η ω) := fun ω => by
    have h1 : HasSum (fun α => Mix cb U (t α) η ω) (Mix cb U (fun η ω => ((f η ω - T2 (fun η => f η ω) η : ℝ) : ℂ) - (((a 0 ω).re : ℝ) : ℂ)) η ω) :=
      hasSum_sum fun S' _ => (hts (cut cb S' η) (cut_le hP.le S' hη) ω).mul_left _
    have h2 : Mix cb U (fun η ω => ((f η ω - T2 (fun η => f η ω) η : ℝ) : ℂ) - (((a 0 ω).re : ℝ) : ℂ)) η ω = Mix cb U (fun η ω => ((f η ω - T2 (fun η => f η ω) η : ℝ) : ℂ)) η ω := by
      simp only [sub_eq_add_neg]
      rw [Mix_add, Mix_const hU (fun ω => -(((a 0 ω).re : ℝ) : ℂ)), add_zero]
    rwa [h2] at h1
  -- the bounds
  set ϑ : ℝ := θ * PP with hϑ
  have hϑ0 : 0 ≤ ϑ := by positivity
  set E : ℝ := Real.exp (-β * (nq d q U : ℝ)) * (PP⁻¹ * ∑ u ∈ labs cb U, |η u|) with hE
  have hsn := sum_abs_nn (labs cb U) η
  have hE0 : 0 ≤ E := by positivity
  have hcU : 1 ≤ U.card := hU.card_pos
  set C0 : ℝ := D * 2 ^ U.card * (2 * ϑ) ^ max 3 U.card * E with hC0
  have hC00 : 0 ≤ C0 := by positivity
  have hterm : ∀ α, S.NB x (Mix cb U (t α) η) (if α = 0 then 0 else (C0 * if SeP.sp α ⊆ labs cb U then 1 else 0) * (1 / 2) ^ SeP.dg α) := fun α => by
    have e1 : ∀ ω, Mix cb U (t α) η ω = if 3 ≤ SeP.dg α then (∑ S ∈ U.powerset, (-1 : ℂ) ^ (U.card - S.card) * ((SeP.mo (cut cb S η) α : ℝ) : ℂ)) * (((a α ω).re : ℝ) : ℂ) else 0 := fun ω => by
      by_cases h3 : 3 ≤ SeP.dg α
      · simp only [Mix, t, h3, ite_true]
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => by ring
      · simp [Mix, t, h3]
    have hrhs : 0 ≤ (if α = 0 then 0 else (C0 * if SeP.sp α ⊆ labs cb U then 1 else 0) * (1 / 2 : ℝ) ^ SeP.dg α) := by split_ifs <;> positivity
    by_cases h3 : 3 ≤ SeP.dg α
    swap
    · exact (nbz x hrhs).congr fun ω => by rw [e1, ite_eq_right h3]
    have hα : α ≠ 0 := SeP.ne_of_dg (by omega)
    obtain ⟨m1, m2⟩ := mix_mo (cb := cb) (U := U) hP.le hη hα
    by_cases hc : (∀ u ∈ SeP.sp α, cb u ∈ U) ∧ ∀ z ∈ U, ∃ u ∈ SeP.sp α, cb u = z
    swap
    · exact (nbz x hrhs).congr fun ω => by rw [e1, ite_eq_left h3, m1 hc, zero_mul]
    have hsub : SeP.sp α ⊆ labs cb U := fun u hu => SeP.mem_labs.2 (hc.1 u hu)
    refine (((TyR.NB_re (ha α)).const_mul (∑ S ∈ U.powerset, (-1 : ℂ) ^ (U.card - S.card) * ((SeP.mo (cut cb S η) α : ℝ) : ℂ))).congr fun ω => by rw [e1, ite_eq_left h3]).mono ?_
    rw [ite_eq_right hα, ite_eq_left hsub, mul_one]
    have hcard : U.card ≤ SeP.dg α := by
      refine le_trans ?_ (SeP.sp_le α)
      have : U ⊆ (SeP.sp α).image cb := fun z hz => by
        obtain ⟨u, hu, rfl⟩ := hc.2 z hz; exact Finset.mem_image_of_mem _ hu
      exact (Finset.card_le_card this).trans Finset.card_image_le
    have hmax : max 3 U.card ≤ SeP.dg α := max_le h3 hcard
    have hx1 : Real.exp (-gE * (netp d (fun u : L => ({cb u} : Finset Q)) q (SeP.sp α) : ℝ)) ≤ Real.exp (-β * (nq d q U : ℝ)) := by
      refine Real.exp_le_exp.2 ?_
      have h5 : (nq d q U : ℝ) ≤ netp d (fun u : L => ({cb u} : Finset Q)) q (SeP.sp α) := by exact_mod_cast nq_lab hc.2
      have h6 : (0 : ℝ) ≤ nq d q U := Nat.cast_nonneg _
      nlinarith
    have hpow : θ ^ SeP.dg α * PP ^ (SeP.dg α - 1) = PP⁻¹ * ((2 * ϑ) ^ SeP.dg α * (1 / 2) ^ SeP.dg α) := by
      rw [← mul_pow, show 2 * ϑ * (1 / 2) = θ * PP by rw [hϑ]; ring, mul_pow]
      have : PP ^ SeP.dg α = PP ^ (SeP.dg α - 1) * PP := by rw [← pow_succ]; congr 1; omega
      rw [this]; field_simp
    have hpow2 : (2 * ϑ) ^ SeP.dg α ≤ (2 * ϑ) ^ max 3 U.card := pow_le_pow_of_le_one (by positivity) (by linarith) hmax
    calc _ ≤ 2 ^ U.card * (PP ^ (SeP.dg α - 1) * ∑ u ∈ labs cb U, |η u|) * (D * θ ^ SeP.dg α * Real.exp (-β * (nq d q U : ℝ))) := mul_le_mul (m2 hc.1) (mul_le_mul_of_nonneg_left hx1 (by positivity)) (by positivity) (by positivity)
      _ = D * 2 ^ U.card * (θ ^ SeP.dg α * PP ^ (SeP.dg α - 1)) * (Real.exp (-β * (nq d q U : ℝ)) * ∑ u ∈ labs cb U, |η u|) := by ring
      _ = D * 2 ^ U.card * (2 * ϑ) ^ SeP.dg α * E * (1 / 2) ^ SeP.dg α := by rw [hpow, hE]; ring
      _ ≤ _ := by rw [hC0]; gcongr
  have hsum := SeP.sum_supp (L := L) fun S => C0 * if S ⊆ labs cb U then 1 else 0
  refine (NeP.NB_hasSum hterm hM hsum).mono ?_
  have h1 : ∑ S ∈ univ.filter (fun S : Finset L => S.Nonempty), (C0 * if S ⊆ labs cb U then 1 else 0) ≤ C0 * 2 ^ (5 * U.card) := by
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hC00
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
    have h2 : ((univ.filter fun S : Finset L => S.Nonempty).filter fun S => S ⊆ labs cb U).card ≤ 2 ^ (labs cb U).card := by
      rw [← Finset.card_powerset]
      exact Finset.card_le_card fun S hS => Finset.mem_powerset.2 (Finset.mem_filter.1 hS).2
    have h3 : (labs cb U).card ≤ 5 * U.card := by
      have : labs cb U = U.biUnion fun z => labs cb {z} := by
        ext u; simp [SeP.mem_labs]
      rw [this, mul_comm]
      exact Finset.card_biUnion_le_card_mul _ _ _ fun z _ => hcb z
    have h4 : 2 ^ (labs cb U).card ≤ 2 ^ (5 * U.card) := Nat.pow_le_pow_right (by norm_num) h3
    exact_mod_cast h2.trans h4
  refine h1.trans ?_
  have h2 : (2 : ℝ) ^ U.card * 2 ^ (5 * U.card) ≤ 64 ^ max 3 U.card := by
    rw [← pow_add, show U.card + 5 * U.card = 6 * U.card by ring, pow_mul]
    exact (pow_le_pow_right₀ (by norm_num) (le_max_right 3 _)).trans (le_of_eq (by norm_num))
  have h3 : D * (128 * ϑ) ^ max 3 U.card ≤ lam ^ U.card := by
    have h4 : max 3 U.card = 3 + (max 3 U.card - 3) := by omega
    have hl0 : 0 ≤ lam := le_trans (by positivity) hl
    calc D * (128 * ϑ) ^ max 3 U.card = D * (128 * ϑ) ^ 3 * (128 * ϑ) ^ (max 3 U.card - 3) := by rw [h4, pow_add]; ring_nf; simp
      _ ≤ lam ^ 3 * lam ^ (max 3 U.card - 3) := mul_le_mul hl3 (pow_le_pow_left₀ (by positivity) hl _) (by positivity) (by positivity)
      _ = lam ^ max 3 U.card := by rw [← pow_add, ← h4]
      _ ≤ lam ^ U.card := pow_le_pow_of_le_one hl0 hl1 (le_max_right _ _)
  calc C0 * 2 ^ (5 * U.card) = D * (2 * ϑ) ^ max 3 U.card * (2 ^ U.card * 2 ^ (5 * U.card)) * E := by rw [hC0]; ring
    _ ≤ D * (2 * ϑ) ^ max 3 U.card * 64 ^ max 3 U.card * E := by gcongr
    _ = D * (128 * ϑ) ^ max 3 U.card * E := by
      rw [mul_assoc D, ← mul_pow]; congr 3; ring
    _ ≤ lam ^ U.card * E := mul_le_mul_of_nonneg_right h3 hE0

end

end VeP

end

end PaperLean

namespace PaperLean

noncomputable section

namespace VeP

open NewLeanP5 (cd dT)

/-! ## points over another cube -/

theorem lift1 {n : ℕ} [NeZero n] (x : Si (5 * n)) (z : Si n) : ∃ x' : Si (5 * n), bl x' = z ∧ dT x x' ≤ 5 * dT (bl x) z := by
  refine ⟨pt z (off x), AvP.bl_pt z _, Finset.sup_le fun i _ => ?_⟩
  obtain ⟨k, hk, e⟩ := MiP.cd_ex (bl x i) (z i)
  have h1 := MiP.cd_le (bl x) z i
  have hx : x i = ((5 * (bl x i).val + (off x i : ℕ) : ℕ) : ZMod (5 * n)) := by
    conv_lhs => rw [← AvP.pt_bl_off x]
    rfl
  have h2 : ((5 * k : ℤ) : ZMod (5 * n)) = x i - pt z (off x) i := by
    have h3 : ((k - ((bl x i).val : ℤ) + ((z i).val : ℤ) : ℤ) : ZMod n) = 0 := by
      push_cast
      rw [hk, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; ring
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h3
    obtain ⟨m, hm⟩ := h3
    have h4 : ((5 * k - (5 * ((bl x i).val : ℤ) + (off x i : ℤ)) + (5 * ((z i).val : ℤ) + (off x i : ℤ)) : ℤ) : ZMod (5 * n)) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact ⟨m, by push_cast; linear_combination 5 * hm⟩
    rw [hx]
    show _ = _ - ((5 * (z i).val + (off x i : ℕ) : ℕ) : ZMod (5 * n))
    push_cast at h4 ⊢
    linear_combination h4
  have h5 := MiP.cd_cast (a := x i) (b := pt z (off x) i) (5 * k) h2
  have h6 : (5 * k).natAbs = 5 * k.natAbs := by rw [Int.natAbs_mul]; rfl
  omega

theorem lift_dT {M N : ℕ} [NeZero M] : ∀ (n i : ℕ), N - i = n → i ≤ N → ∀ (x : Si (side M N)) (z : Si (side M i)), ∃ x' : Si (side M N), prj N i x' = z ∧ dT x x' ≤ 5 ^ (N - i) * dT (prj N i x) z := by
  intro n
  induction n with
  | zero =>
    intro i hi hiN x z
    have : i = N := by omega
    subst this
    exact ⟨z, MiP.prj_self z, by rw [MiP.prj_self]; simp⟩
  | succ n ih =>
    intro i hi hiN x z
    have hlt : i < N := by omega
    obtain ⟨z', h1, h2⟩ := lift1 (n := side M i) (prj N (i + 1) x) z
    obtain ⟨x', h3, h4⟩ := ih (i + 1) (by omega) (by omega) x z'
    refine ⟨x', by rw [MiP.prj_lt hlt, h3]; exact h1, h4.trans ?_⟩
    have h5 : 5 ^ (N - i) = 5 ^ (N - (i + 1)) * 5 := by rw [← pow_succ]; congr 1; omega
    rw [h5, mul_assoc, MiP.prj_lt hlt x]
    exact Nat.mul_le_mul_left _ h2

variable {M κ : ℕ} [NeZero M] {g : Geom M κ}

def TayP [LamR] (P : RPar g) (A : RBase) (K cR : ℝ) : Prop := ∀ h, h < g.N → ∀ (K₁ J : Fam g) (w : Wd M) (s : Sys (Si (side M g.N))) (r : ℝ) (hr : 0 ≤ r) (Y : s.Om → (↥J → Bool) → Yy (side M h)),
  IsFam g (K₁ ∪ J) → Disjoint K₁ J → AdmSys A.γ h s J r hr → P.Adm K cR 1 h s K₁ J w Y → ∀ S, P.ShOK K h K₁ J S → ∀ q : Si (side M (h + 1)), (∃ y, y ∉ HO K₁ h ∧ NewLeanP5.dT q y ≤ P.rh (h + 1)) → (∀ c ∈ J, q ∉ ovW (h + 1) c) →
    ∃ a b : (Lb (side M h) → ℕ) → s.Om → ℂ,
      (∀ x, prj g.N (h + 1) x = q → ∀ α,
        s.NB x (a α) (K * (P.p.ek h)⁻¹ ^ 2 * (K * P.p.ek h / cR) ^ (∑ u, α u) * Real.exp (-(7 * A.γ) * (netL (n := side M h) q (univ.filter fun u => α u ≠ 0) : ℝ))) ∧
        s.NB x (b α) (K * (K * P.p.ek h / cR) ^ (∑ u, α u) * Real.exp (-(7 / 10 * A.γ) * (netL (n := side M h) q (univ.filter fun u => α u ≠ 0) : ℝ)))) ∧
      ∀ η : Lb (side M h) → ℝ, (∀ u, |η u| ≤ P.PP h) → ∀ ω k,
        HasSum (fun α => a α ω * ((∏ u, η u ^ α u : ℝ) : ℂ)) ((P.eL h (P.stepY h K₁ J w Y S ω k η) q : ℝ) : ℂ) ∧ HasSum (fun α => b α ω * ((∏ u, η u ^ α u : ℝ) : ℂ)) ((P.wL h (P.stepY h K₁ J w Y S ω k η) q : ℝ) : ℂ)

example [LamR] : TayReg = RLem fun A K cR => fun {_ _} _ {_} P => TayP P A K cR := rfl

/-! ## the bounds of the parts at a cube that is not over the regions of `J` -/

/-- the small numbers of one step. -/
structure Sml [LamR] (P : RPar g) (A : RBase) (K cR : ℝ) (h : ℕ) (lam : ℝ) : Prop where
  l0 : 0 < lam
  l1 : lam ≤ 1
  PP0 : 0 < P.PP h
  LL0 : 0 ≤ P.LL (h + 1)
  s1 : K * (5 * P.PP h) ≤ cl0 P A cR h
  s2 : K * (54 * (K * (5 * P.PP h)) / cl0 P A cR h) ≤ lam
  s3 : 8 * (K * P.p.ek h / cR * P.PP h) ≤ 1
  s4 : 128 * (K * P.p.ek h / cR * P.PP h) ≤ lam
  s5 : K * (P.p.ek h)⁻¹ ^ 2 * (128 * (K * P.p.ek h / cR * P.PP h)) ^ 3 ≤ lam ^ 3
  s6 : 2 * (P.PP h * (K ^ 10 * cR⁻¹ ^ 3 * P.pk (h + 1) ^ 2 * P.p.ek h + Real.exp (-(A.γ / 6) * P.rh (h + 1)))) ≤ lam
  s7 : 3 * P.LL (h + 1) ≤ A.γ / 100 * P.rh (h + 1)
  s8 : ∑ i ∈ Ioo h g.N, (125 : ℝ) ^ (i - h) * (3 * (2 * K * Real.exp (-(3 / 2) * A.γ * 5 ^ (i + 1 - (h + 1)) * P.rh (h + 1)))) ≤ 1

/-- the size of a mixed difference over the cubes `U` with the origin `q`. -/
def Eb [LamR] (P : RPar g) (A : RBase) (h : ℕ) (q : Si (side M (h + 1))) (U : Finset (Si (side M (h + 1)))) (η : Lb (side M h) → ℝ) : ℝ :=
  Real.exp (-(69 / 100 * A.γ) * (nq dT q U : ℝ)) * ((P.PP h)⁻¹ * ∑ u ∈ labs (cbh M h) U, |η u|)

/-- the mixed differences of a function of the state, the parameters and the labels are small. -/
def PB [LamR] (P : RPar g) (A : RBase) (h : ℕ) (K₁ J : Fam g) (s : Sys (Si (side M g.N))) (Y : s.Om → (↥J → Bool) → Yy (side M h)) (hr' : 0 ≤ A.γ / 80) (q : Si (side M (h + 1))) (b : ℕ → ℝ) (f : Fam g → Yy (side M h) → (Lb (side M h) → ℝ) → ℝ) : Prop :=
  ∀ U : Finset (Si (side M (h + 1))), U.Nonempty → ∀ η : Lb (side M h) → ℝ, (∀ u, |η u| ≤ P.PP h) → ∀ x, prj g.N (h + 1) x = q →
    (sysJ (h + 1) s J (A.γ / 80) hr').NB x (Mix (cbh M h) U (fun η ω => ((f (stK K₁ J (kapO ω)) (Y (ordO ω) (kapO ω)) η : ℝ) : ℂ)) η) (b U.card * Eb P A h q U η)

section
variable [LamR]
variable {P : RPar g} {A : RBase} {K cR Cc lam : ℝ} {h : ℕ} {K₁ J : Fam g} {w : Wd M} {s : Sys (Si (side M g.N))} {r : ℝ} {hr : 0 ≤ r} {Y : s.Om → (↥J → Bool) → Yy (side M h)} {hr' : 0 ≤ A.γ / 80} {q : Si (side M (h + 1))}

theorem Eb_nn (H : Sml P A K cR h lam) (U : Finset (Si (side M (h + 1)))) (η : Lb (side M h) → ℝ) : 0 ≤ Eb P A h q U η := by
  have := sum_abs_nn (labs (cbh M h) U) η
  have := H.PP0
  unfold Eb; positivity

theorem PB.add {b b' : ℕ → ℝ} {f f' : Fam g → Yy (side M h) → (Lb (side M h) → ℝ) → ℝ} (H : PB P A h K₁ J s Y hr' q b f) (H' : PB P A h K₁ J s Y hr' q b' f') : PB P A h K₁ J s Y hr' q (fun n => b n + b' n) (fun σ y η => f σ y η + f' σ y η) := by
  intro U hU η hη x hx
  refine (((H U hU η hη x hx).add (H' U hU η hη x hx)).congr fun ω => ?_).mono (le_of_eq (by ring))
  rw [← Mix_add]
  exact Finset.sum_congr rfl fun _ _ => by push_cast; rfl

theorem num1 {B t lam K : ℝ} (hB : 0 ≤ B) (hBK : B ≤ K) (hK : 1 ≤ K) (ht : 0 ≤ t) (h1 : K * t ≤ lam) {n : ℕ} (hn : 1 ≤ n) : B * t ^ n ≤ lam ^ n := by
  have h2 : K ≤ K ^ n := by simpa using pow_le_pow_right₀ hK hn
  calc B * t ^ n ≤ K ^ n * t ^ n := mul_le_mul_of_nonneg_right (hBK.trans h2) (by positivity)
    _ = (K * t) ^ n := (mul_pow _ _ _).symm
    _ ≤ lam ^ n := pow_le_pow_left₀ (by positivity) h1 _

theorem cl0_pos (D : Dat P A K cR Cc h K₁ J w s r hr Y) : 0 < cl0 P A cR h := by
  have := D.cR0; have := C2k_pos A; have := TyR.ek_pos D.num; unfold cl0; positivity

/-- the size of `sw_bd`. -/
theorem sw_num (D : Dat P A K cR Cc h K₁ J w s r hr Y) (H : Sml P A K cR h lam) {U : Finset (Si (side M (h + 1)))} (hU : U.Nonempty) (η : Lb (side M h) → ℝ) {B K' : ℝ} (hK' : 0 ≤ K') (hKK : K' ≤ K) (hB : 0 ≤ B)
    (h1 : B * Real.exp (-(1 / 100 * A.γ) * (nq dT q U : ℝ)) ≤ K) :
    B * (54 * (K' * (5 * P.PP h)) / cl0 P A cR h) ^ U.card * Real.exp (-(7 / 10 * A.γ) * (nq dT q U : ℝ)) * ((P.PP h)⁻¹ * ∑ u ∈ labs (cbh M h) U, |η u|) ≤ lam ^ U.card * Eb P A h q U η := by
  have hc := cl0_pos D
  have hP := H.PP0
  have hs := sum_abs_nn (labs (cbh M h) U) η
  have hK := D.num.K1
  have e1 : Real.exp (-(7 / 10 * A.γ) * (nq dT q U : ℝ)) = Real.exp (-(1 / 100 * A.γ) * (nq dT q U : ℝ)) * Real.exp (-(69 / 100 * A.γ) * (nq dT q U : ℝ)) := by
    rw [← Real.exp_add]; congr 1; ring
  have h2 := num1 (t := 54 * (K' * (5 * P.PP h)) / cl0 P A cR h) (lam := lam) (mul_nonneg hB (Real.exp_pos (-(1 / 100 * A.γ) * (nq dT q U : ℝ))).le) h1 hK (by positivity) (by
    refine le_trans ?_ H.s2
    gcongr) hU.card_pos
  calc _ = (B * Real.exp (-(1 / 100 * A.γ) * (nq dT q U : ℝ)) * (54 * (K' * (5 * P.PP h)) / cl0 P A cR h) ^ U.card) * Eb P A h q U η := by rw [e1]; unfold Eb; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h2 (Eb_nn H U η)

/-- the ball of a cube misses the deep sites, or nothing varies at the cube. -/
theorem ball_or (D : Dat P A K cR Cc h K₁ J w s r hr Y) (hq : q ∉ RR K₁ (h + 1)) : (∀ x, dT x q ≤ P.rh (h + 1) → x ∉ dpS K₁ (h + 1)) ∨ (h + 1 = g.N ∧ ∀ k : ↥J → Bool, ∀ x, dT q x ≤ 10 → x ∈ HO (stK K₁ J k) h) := by
  have H := D.num
  have hrh := H.rh100
  have hrh1 : ∀ i, 25 ≤ P.rh i := fun i => by
    have h1 : 25 ≤ P.rh 1 := GeP.rh_ge H.K1 H.good le_rfl (by have := H.hh; omega)
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · rw [H.good.rh_zero.1]; exact h1
    · exact h1.trans (monotone_nat_of_le_succ H.good.rh_mono hi)
  have hF₁ : IsFam g K₁ := fam_sub D.fam Finset.subset_union_left
  have hG := geoDist M κ g P.rh H.good.pav H.good.rh_mono hrh1 K₁ hF₁
  have e : dpS K₁ (h + 1) = if h + 1 < g.N then deepS K₁ (h + 1) else layA K₁ h 1 := rfl
  by_cases hN : h + 1 < g.N
  · refine Or.inl fun x hx hx1 => ?_
    rw [e, ite_eq_left hN] at hx1
    have h2 := (hG (h + 1) hN).2.2.2.2.1 q hq x hx1
    rw [GeP.dT_comm] at h2
    omega
  · by_cases hb : ∀ x, dT x q ≤ P.rh (h + 1) → x ∉ dpS K₁ (h + 1)
    · exact Or.inl hb
    · push Not at hb
      obtain ⟨x, hx, hx1⟩ := hb
      rw [e, ite_eq_right hN] at hx1
      refine Or.inr ⟨by have := H.hh; omega, fun k z hz => ?_⟩
      refine HO_mono (fam_sub D.fam (stK_sub K₁ J k)) Finset.subset_union_left H.hh ?_
      by_contra hz1
      have h2 := ((hG h H.hh).2.2.2.1 z hz1).2 1 (by norm_num) x hx1
      have h3 := GeP.dT_tri z q x
      rw [GeP.dT_comm z q, GeP.dT_comm q x] at h3
      omega

variable (hq : ∀ c ∈ J, q ∉ ovW (h + 1) c)
include hq

/-- the interactions. -/
theorem partW (D : Dat P A K cR Cc h K₁ J w s r hr Y) (H : Sml P A K cR h lam) (hI : P.RegInd A K cR (h + 1)) {S : (↥J → Bool) → Lb (side M h) → ℝ} (hS : P.ShOK K h K₁ J S) (hSe : ∀ ω k, P.shf h (stK K₁ J k) (Y ω k) w = S k) :
    PB P A h K₁ J s Y hr' q (fun n => lam ^ n) (fun σ y η => RW P h σ y w q η) := by
  intro U hU η hη x hx
  have hl := H.l0
  have hrhs : 0 ≤ lam ^ U.card * Eb P A h q U η := mul_nonneg (by positivity) (Eb_nn H U η)
  have hRR := fun k => (st_HO' D.fam D.num.hh hq k).2
  by_cases hqR : q ∈ RR K₁ (h + 1)
  · refine (nbz x hrhs).congr fun ω => ?_
    have : ∀ η, RW P h (stK K₁ J (kapO ω)) (Y (ordO ω) (kapO ω)) w q η = 0 := fun η => ite_eq_left ((hRR _).2 hqR)
    unfold Mix
    simp only [this, Complex.ofReal_zero, mul_zero, Finset.sum_const_zero]
  have hRW : ∀ k y η, RW P h (stK K₁ J k) y w q η = (P.Fh (h + 1)).WS (stK K₁ J k) (P.cS h (stK K₁ J k) y w η) w q := fun k y η => ite_eq_right fun h1 => hqR ((hRR k).1 h1)
  rcases ball_or D hqR with hb | ⟨hN, hb⟩
  · have h1 := sw_bd (hr' := hr') D hS hSe H.s1 H.PP0 (fun σ y => (P.Fh (h + 1)).WS σ y w q) (x := x) (B := K) (fun k lam' y hl' => ((reg_cov D.reg D.num.hh (fam_sub D.fam (stK_sub K₁ J k)) w hl' y).1 q).2)
      (fun sL Y' h1 h2 => (hI.C1 K₁ J w (s.prod sL) _ _ Y' D.fam D.dis h1 h2 q hqR hq hb x hx).1) (by have := D.num.K1; linarith) hU hη
    rw [hx] at h1
    refine (h1.congr fun ω => ?_).mono (sw_num D H hU η zero_le_one D.num.K1 (by have := D.num.K1; linarith) ?_)
    · exact Mix_congr fun S' _ => congrArg (fun r : ℝ => (r : ℂ)) (hRW _ _ _)
    · refine mul_le_of_le_one_right (by have := D.num.K1; linarith) (Real.exp_le_one_iff.2 ?_)
      have := D.γ0
      have : (0 : ℝ) ≤ nq dT q U := Nat.cast_nonneg _
      nlinarith
  · refine (nbz x hrhs).congr fun ω => ?_
    obtain ⟨z, hz⟩ := hU
    exact Mix_zero hz fun S' _ => congrArg (fun r : ℝ => (r : ℂ)) ((hRW _ _ _).trans ((held_const hN _ _ w (hb _) _ _).2.trans (hRW _ _ _).symm))

/-- the hole-free energy at a cube near the live set is a power series. -/
theorem near_ser (D : Dat P A K cR Cc h K₁ J w s r hr Y) (H : Sml P A K cR h lam) (hT : TayP P A K cR) {S : (↥J → Bool) → Lb (side M h) → ℝ} (hS : P.ShOK K h K₁ J S) (hSe : ∀ ω k, P.shf h (stK K₁ J k) (Y ω k) w = S k) (hn : nearQ P h K₁ q) :
    (∀ ω k, C2 (fq P h (stK K₁ J k) (Y ω k) w q)) ∧ PB P A h K₁ J s Y hr' q (fun n => lam ^ n) (fun σ y η => fq P h σ y w q η - T2 (fq P h σ y w q) η) := by
  obtain ⟨a, b, ha, hf⟩ := hT h D.num.hh K₁ J w s r hr Y D.fam D.dis D.sys D.adm S hS q hn.2 hq
  have hek := TyR.ek_pos D.num
  have hK := D.num.K1
  have hcR := D.cR0
  have hγ := D.γ0
  have hst : ∀ ω k η, P.eL h (P.stepY h K₁ J w Y S ω k η) q = fq P h (stK K₁ J k) (Y ω k) w q η := fun ω k η => by
    unfold fq
    refine congrArg (fun y => P.eL h y q) ?_
    exact (congrArg (fun T : Lb (side M h) → ℝ => P.cn h (stK K₁ J k) (Y ω k) w fun u => T u + η u) (hSe ω k)).symm
  have key : ∀ x, prj g.N (h + 1) x = q → _ := fun x hx => t3_bd (d := dT) (cb := cbh M h) (card5 (M := M) (h := h)) (S := sysJ (h + 1) s J (A.γ / 80) hr') (x := x) (q := q)
    (f := fun η ω => fq P h (stK K₁ J (kapO ω)) (Y (ordO ω) (kapO ω)) w q η) (a := fun α ω => a α (ordO ω)) (D := K * (P.p.ek h)⁻¹ ^ 2) (θ := K * P.p.ek h / cR) (PP := P.PP h) (gE := 7 * A.γ) (β := 69 / 100 * A.γ) (lam := lam)
    (by positivity) (by positivity) H.PP0 (by positivity) (by linarith) H.s3 H.l1 H.s4 H.s5 (fun α => NeP.fst_NB (s := s) (s' := (regW (h + 1) J (A.γ / 80) hr').swi) (ha x hx α).1)
    (fun η hη ω => by
      have h1 := (hf η hη (ordO ω) (kapO ω)).1
      rw [hst] at h1
      exact h1)
  refine ⟨fun ω k => ?_, fun U hU η hη x hx => (key x hx).2 U hU η hη⟩
  obtain ⟨x, hx⟩ := MiP.fib_ne (M := M) (N := g.N) (i := h + 1) D.num.hh q
  exact (key x hx).1 (pairO ω fun c => k c)

/-- the energies. -/
theorem partM (hA : A.OK) (D : Dat P A K cR Cc h K₁ J w s r hr Y) (H : Sml P A K cR h lam) (hI : P.RegInd A K cR (h + 1)) (hT : TayP P A K cR) {S : (↥J → Bool) → Lb (side M h) → ℝ} (hS : P.ShOK K h K₁ J S) (hSe : ∀ ω k, P.shf h (stK K₁ J k) (Y ω k) w = S k) :
    PB P A h K₁ J s Y hr' q (fun n => 2 * lam ^ n) (fun σ y η => RM P h σ y w q η) := by
  have hl := H.l0
  have hγ := D.γ0
  have hK := D.num.K1
  have hRR := fun k => (st_HO' D.fam D.num.hh hq k).2
  have hnr := fun k => st_near D.num D.fam hq k
  have hF₁ : IsFam g K₁ := fam_sub D.fam Finset.subset_union_left
  have hw2 : ∀ {f : Fam g → Yy (side M h) → (Lb (side M h) → ℝ) → ℝ}, PB P A h K₁ J s Y hr' q (fun n => lam ^ n) f → PB P A h K₁ J s Y hr' q (fun n => 2 * lam ^ n) f := fun Hf U hU η hη x hx =>
    (Hf U hU η hη x hx).mono (mul_le_mul_of_nonneg_right (by have : 0 ≤ lam ^ U.card := by positivity
                                                             linarith) (Eb_nn H U η))
  by_cases hqR : q ∈ RR K₁ (h + 1)
  · refine hw2 fun U hU η hη x hx => ?_
    refine (nbz x (mul_nonneg (by positivity) (Eb_nn H U η))).congr fun ω => ?_
    have : ∀ η, RM P h (stK K₁ J (kapO ω)) (Y (ordO ω) (kapO ω)) w q η = 0 := fun η => ite_eq_left ((hRR _).2 hqR)
    unfold Mix
    simp only [this, Complex.ofReal_zero, mul_zero, Finset.sum_const_zero]
  by_cases hn : nearQ P h K₁ q
  · -- near the live set
    have hRM : ∀ k y η, RM P h (stK K₁ J k) y w q η = ((P.Fh (h + 1)).mS (stK K₁ J k) (P.cS h (stK K₁ J k) y w η) w q - P.eL h (P.cS h (stK K₁ J k) y w η) q) + (fq P h (stK K₁ J k) y w q η - T2 (fq P h (stK K₁ J k) y w q) η) := fun k y η => by
      unfold RM
      rw [ite_eq_right fun h1 => hqR ((hRR k).1 h1), ite_eq_left ((hnr k).2 hn)]
      unfold fq; ring
    have hb : ∀ x, dT x q ≤ P.rh (h + 1) → x ∉ dpS K₁ (h + 1) := fun x hx => TyR.dpS_free D.num hF₁ hn.2 hx
    have hfar : ∀ z ∈ RR K₁ (h + 1), P.rh (h + 1) ≤ dT q z := fun z hz => by
      obtain ⟨y₀, hy₀, h2⟩ := hn.2
      have h3 := GeP.far_RR (D.num.good.pav h D.num.hh) hy₀ hz
      have h4 := GeP.dT_tri y₀ q z
      rw [GeP.dT_comm y₀ q] at h4
      omega
    have p1 : PB P A h K₁ J s Y hr' q (fun n => lam ^ n) (fun σ y η => (P.Fh (h + 1)).mS σ (P.cS h σ y w η) w q - P.eL h (P.cS h σ y w η) q) := fun U hU η hη x hx => by
      have hB1 : Real.exp (-(A.γ / 200) * (K * P.LL (h + 1))) ≤ 1 := Real.exp_le_one_iff.2 (by
        have h1 := H.LL0
        have h2 : 0 ≤ A.γ / 200 * (K * P.LL (h + 1)) := by positivity
        linarith)
      have h1 := sw_bd (hr' := hr') D hS hSe H.s1 H.PP0 (fun σ y => (P.Fh (h + 1)).mS σ y w q - P.eL h y q) (x := x) (B := Real.exp (-(A.γ / 200) * (K * P.LL (h + 1))))
        (fun k lam' y hl' => congrArg₂ (· - ·) ((reg_cov D.reg D.num.hh (fam_sub D.fam (stK_sub K₁ J k)) w hl' y).1 q).1 (eL_gY hA D.num lam' y q))
        (fun sL Y' h1 h2 => ((hI.C1 K₁ J w (s.prod sL) _ _ Y' D.fam D.dis h1 h2 q hqR hq hb x hx).2.2 hfar).1) (Real.exp_pos _).le hU hη
      rw [hx] at h1
      refine h1.mono (sw_num D H hU η zero_le_one D.num.K1 (Real.exp_pos _).le ?_)
      refine le_trans (mul_le_one₀ hB1 (Real.exp_pos _).le (Real.exp_le_one_iff.2 ?_)) hK
      have : (0 : ℝ) ≤ nq dT q U := Nat.cast_nonneg _
      nlinarith
    have p2 := p1.add (near_ser hq D H hT hS hSe hn).2
    intro U hU η hη x hx
    refine ((p2 U hU η hη x hx).congr fun ω => ?_).mono (le_of_eq (by ring))
    exact Mix_congr fun S' _ => congrArg (fun r : ℝ => (r : ℂ)) (hRM _ _ _)
  · -- far from the live set
    refine hw2 fun U hU η hη x hx => ?_
    have hrhs : 0 ≤ lam ^ U.card * Eb P A h q U η := mul_nonneg (by positivity) (Eb_nn H U η)
    have hRM : ∀ k y η, RM P h (stK K₁ J k) y w q η = (P.Fh (h + 1)).mS (stK K₁ J k) (P.cS h (stK K₁ J k) y w η) w q := fun k y η => by
      unfold RM
      rw [ite_eq_right fun h1 => hqR ((hRR k).1 h1), ite_eq_right fun h1 => hn ((hnr k).1 h1), sub_zero]
    by_cases hz : ∃ z ∈ U, dT q z ≤ P.rh (h + 1)
    · obtain ⟨z, hz, hz1⟩ := hz
      refine (nbz x hrhs).congr fun ω => ?_
      refine Mix_zero hz fun S' _ => congrArg (fun r : ℝ => (r : ℂ)) ((hRM _ _ _).trans (Eq.trans ?_ (hRM _ _ _).symm))
      have hzd : z ∈ HO (stK K₁ J (kapO ω)) h := by
        by_contra h1
        exact hn ((hnr (kapO ω)).1 ⟨fun h2 => hqR ((hRR _).1 h2), z, h1, hz1⟩)
      refine congrArg (fun y => (P.Fh (h + 1)).mS _ y w q) (cS_dead P h _ _ w fun u hu => ?_)
      have hne : cbh M h u ≠ z := fun e => hu (by rw [← e] at hzd; exact hzd)
      unfold cut
      simp [hne]
    · push Not at hz
      have hnq : (P.rh (h + 1) : ℝ) ≤ nq dT q U := by
        obtain ⟨z, hzU⟩ := hU
        obtain ⟨z', h1, h2⟩ := netLow dT (fun z : Si (side M (h + 1)) => ({z} : Finset _)) MiP.cubesT (fun z => Finset.singleton_nonempty z) q U z hzU
        rw [Finset.mem_singleton.1 h1] at h2
        have h3 := hz z hzU
        exact_mod_cast h3.le.trans h2
      rcases ball_or D hqR with hb | ⟨hN, hb⟩
      · have h1 := sw_bd (hr' := hr') D hS hSe H.s1 H.PP0 (fun σ y => (P.Fh (h + 1)).mS σ y w q) (x := x) (B := Real.exp (3 * P.LL (h + 1))) (fun k lam' y hl' => ((reg_cov D.reg D.num.hh (fam_sub D.fam (stK_sub K₁ J k)) w hl' y).1 q).1)
          (fun sL Y' h1 h2 => (hI.C1 K₁ J w (s.prod sL) _ _ Y' D.fam D.dis h1 h2 q hqR hq hb x hx).2.1) (Real.exp_pos _).le hU hη
        rw [hx] at h1
        refine (h1.congr fun ω => Mix_congr fun S' _ => congrArg (fun r : ℝ => (r : ℂ)) (hRM _ _ _)).mono (sw_num D H hU η zero_le_one D.num.K1 (Real.exp_pos _).le ?_)
        rw [← Real.exp_add]
        refine le_trans (Real.exp_le_one_iff.2 ?_) hK
        have h7 := H.s7
        have := mul_le_mul_of_nonneg_left hnq (show 0 ≤ 1 / 100 * A.γ by positivity)
        linarith
      · refine (nbz x hrhs).congr fun ω => ?_
        obtain ⟨z, hz⟩ := hU
        exact Mix_zero hz fun S' _ => congrArg (fun r : ℝ => (r : ℂ)) ((hRM _ _ _).trans ((held_const hN _ _ w (hb _) _ _).1.trans (hRM _ _ _).symm))

end

end VeP

end

end PaperLean

namespace PaperLean

noncomputable section

namespace VeP

open NewLeanP5 (cd dT)

theorem Mix_subc {Q L : Type} [Fintype Q] [Fintype L] {cb : L → Q} {U : Finset Q} (hU : U.Nonempty) {Ω : Type} (f : (L → ℝ) → Ω → ℝ) (c : Ω → ℝ) (η : L → ℝ) (ω : Ω) :
    Mix cb U (fun η ω => ((f η ω - c ω : ℝ) : ℂ)) η ω = Mix cb U (fun η ω => ((f η ω : ℝ) : ℂ)) η ω := by
  have h1 := Mix_add (cb := cb) (U := U) (fun η ω => ((f η ω : ℝ) : ℂ)) (fun _ ω => ((-c ω : ℝ) : ℂ)) η ω
  rw [Mix_const hU, add_zero] at h1
  rw [← h1]
  exact Mix_congr fun S _ => by push_cast; ring

theorem prj_comp {M : ℕ} [NeZero M] {N m : ℕ} (hm : m ≤ N) (x : Si (side M N)) : ∀ n i, m - i = n → i ≤ m → prj N i x = prj m i (prj N m x) := by
  intro n
  induction n with
  | zero =>
    intro i hi him
    have : i = m := by omega
    subst this
    rw [MiP.prj_self]
  | succ n ih =>
    intro i hi him
    rw [MiP.prj_lt (show i < N by omega), MiP.prj_lt (show i < m by omega), ih (i + 1) (by omega) (by omega)]

theorem up_prj {M : ℕ} [NeZero M] : ∀ (m i : ℕ), i ≤ m → ∀ y : Si (side M m), up M m y = up M i (prj m i y) := by
  intro m
  induction m with
  | zero =>
    intro i hi y
    have : i = 0 := by omega
    subst this
    rw [MiP.prj_self]
  | succ m ih =>
    intro i hi y
    rcases Nat.lt_or_ge m i with h | h
    · have : i = m + 1 := by omega
      subst this
      rw [MiP.prj_self]
    · have h1 : prj (M := M) (m + 1) m y = bl (n := side M m) y := by rw [MiP.prj_lt (Nat.lt_succ_self m), MiP.prj_self]; rfl
      rw [prj_comp (M := M) (N := m + 1) (Nat.le_succ m) y (m - i) i rfl h, h1]
      exact ih i h (bl (n := side M m) y)

theorem fam_WW {M κ : ℕ} [NeZero M] {g : Geom M κ} {h i : ℕ} (hi : h + 1 ≤ i + 1) {c : Str g.p} {q₁ : Si (side M (i + 1))} {q : Si (side M (h + 1))} (e : prj (M := M) (i + 1) (h + 1) q₁ = q) (hq : q ∉ ovW (h + 1) c) : q₁ ∉ ovW (i + 1) c := fun h1 => by
  rw [mem_ovW, up_prj (i + 1) (h + 1) hi, e] at h1
  exact hq (mem_ovW.2 h1)

section
variable [LamR]
variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {A : RBase} {K cR Cc lam : ℝ} {h : ℕ} {K₁ J : Fam g} {w : Wd M} {s : Sys (Si (side M g.N))} {r : ℝ} {hr : 0 ≤ r} {Y : s.Om → (↥J → Bool) → Yy (side M h)} {hr' : 0 ≤ A.γ / 80} {q : Si (side M (h + 1))}
variable (hq : ∀ c ∈ J, q ∉ ovW (h + 1) c)
include hq

/-- the first order. -/
theorem partG (D : Dat P A K cR Cc h K₁ J w s r hr Y) (H : Sml P A K cR h lam) {S : (↥J → Bool) → Lb (side M h) → ℝ} (hSe : ∀ ω k, P.shf h (stK K₁ J k) (Y ω k) w = S k)
    (hG1 : ∀ k u, cbL u ∉ HO (stK K₁ J k) h → ∀ x, prj g.N (h + 1) x = cbL u →
      s.NB x (fun ω => ((P.grK h (stK K₁ J k) (Y ω k) w (S k) u : ℝ) : ℂ)) (K ^ 10 * cR⁻¹ ^ 3 * P.pk (h + 1) ^ 2 * P.p.ek h + Real.exp (-(A.γ / 6) * P.rh (h + 1))))
    (hG2 : ∀ (k k' : ↥J → Bool) (c : ↥J), (∀ c', c' ≠ c → k c' = k' c') → ∀ u, cbL u ∉ ovW (h + 1) c.1 → ∀ ω, P.grK h (stK K₁ J k) (Y ω k) w (S k) u = P.grK h (stK K₁ J k') (Y ω k') w (S k') u) :
    PB P A h K₁ J s Y hr' q (fun n => lam ^ n) (fun σ y η => RG P h σ y w q η) := by
  intro U hU η hη x hx
  have hl := H.l0
  have hP := H.PP0
  have hrhs : 0 ≤ lam ^ U.card * Eb P A h q U η := mul_nonneg (by positivity) (Eb_nn H U η)
  by_cases hz : ∃ z ∈ U, z ≠ q
  · obtain ⟨z, hz, hzq⟩ := hz
    refine (nbz x hrhs).congr fun ω => ?_
    refine Mix_zero hz fun S' _ => congrArg (fun r : ℝ => (r : ℂ)) ?_
    unfold RG
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hu : cbL u = q ∧ cbL u ∉ HO (stK K₁ J (kapO ω)) h
    · rw [ite_eq_left hu, ite_eq_left hu]
      have hne : cbh M h u ≠ z := fun e => hzq (e.symm.trans hu.1)
      congr 1
      unfold cut
      simp [hne]
    · rw [ite_eq_right hu, ite_eq_right hu]
  · push Not at hz
    have hUq : U = {q} := by
      obtain ⟨z, hz'⟩ := hU
      refine Finset.eq_singleton_iff_unique_mem.2 ⟨hz z hz' ▸ hz', hz⟩
    set Gb := K ^ 10 * cR⁻¹ ^ 3 * P.pk (h + 1) ^ 2 * P.p.ek h + Real.exp (-(A.γ / 6) * P.rh (h + 1)) with hGb
    have hGb0 : 0 ≤ Gb := by
      have := TyR.ek_pos D.num; have := D.cR0; have := D.num.K1; have := TyR.pk_nn (P := P) (h + 1)
      positivity
    let k₀ : ↥J → Bool := fun _ => false
    have hlive : ∀ k, (q ∈ HO (stK K₁ J k) h ↔ q ∈ HO (stK K₁ J k₀) h) := fun k => (st_HO' D.fam D.num.hh hq k).1.trans (st_HO' D.fam D.num.hh hq k₀).1.symm
    have hlv : ∀ (k : ↥J → Bool) (u : Lb (side M h)), cbL u = q → (cbL u ∈ HO (stK K₁ J k) h ↔ cbL u ∈ HO (stK K₁ J k₀) h) := fun k u hu => by
      have h4 : ∀ q' : Si (side M (h + 1)), q' = q → (q' ∈ HO (stK K₁ J k) h ↔ q' ∈ HO (stK K₁ J k₀) h) := fun q' e => by rw [e]; exact hlive k
      exact h4 _ hu
    have hnW : ∀ (u : Lb (side M h)), cbL u = q → ∀ c ∈ J, cbL u ∉ ovW (h + 1) c := fun u hu => by
      have h4 : ∀ q' : Si (side M (h + 1)), q' = q → ∀ c ∈ J, q' ∉ ovW (h + 1) c := fun q' e => by rw [e]; exact hq
      exact h4 _ hu
    have hkk : ∀ (ω₁ : s.Om) (k : ↥J → Bool) (u : Lb (side M h)), cbL u = q → P.grK h (stK K₁ J k) (Y ω₁ k) w (S k) u = P.grK h (stK K₁ J k₀) (Y ω₁ k₀) w (S k₀) u := fun ω₁ k u hu =>
      TyR.sw_const (J := ↥J) (α := ℝ) (fun k => P.grK h (stK K₁ J k) (Y ω₁ k) w (S k) u) (fun k k' c hc => hG2 k k' c hc u (hnW u hu c.1 c.2) ω₁) k k₀
    have h1 : ∀ η' : Lb (side M h) → ℝ, (∀ u, |η' u| ≤ |η u|) → (sysJ (h + 1) s J (A.γ / 80) hr').NB x (fun ω => ((RG P h (stK K₁ J (kapO ω)) (Y (ordO ω) (kapO ω)) w q η' : ℝ) : ℂ)) (Gb * ∑ u ∈ labs (cbh M h) U, |η u|) := fun η' hη' => by
      have h2 : ∀ u, (sysJ (h + 1) s J (A.γ / 80) hr').NB x (fun ω => ((if cbL u = q ∧ cbL u ∉ HO (stK K₁ J k₀) h then P.grK h (stK K₁ J k₀) (Y (ordO ω) k₀) w (S k₀) u * η' u else 0 : ℝ) : ℂ)) (if cbh M h u = q then Gb * |η u| else 0) := fun u => by
        by_cases hu : cbL u = q ∧ cbL u ∉ HO (stK K₁ J k₀) h
        · have h3 := NeP.fst_NB (s := s) (s' := (regW (h + 1) J (A.γ / 80) hr').swi) (hG1 k₀ u hu.2 x (hx.trans hu.1.symm))
          have h4 : cbh M h u = q := hu.1
          rw [ite_eq_left h4]
          refine ((h3.const_mul ((η' u : ℝ) : ℂ)).congr fun ω => ?_).mono ?_
          · rw [ite_eq_left hu]; push_cast; rw [mul_comm]; rfl
          · rw [Complex.norm_real, Real.norm_eq_abs, mul_comm]
            exact mul_le_mul_of_nonneg_left (hη' u) hGb0
        · refine (nbz x ?_).congr fun ω => ?_
          · split_ifs <;> positivity
          · rw [ite_eq_right hu, Complex.ofReal_zero]
      refine ((Sys.NB.sum univ fun u _ => h2 u).congr fun ω => ?_).mono (le_of_eq ?_)
      · unfold RG
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun u _ => congrArg (fun r : ℝ => (r : ℂ)) ?_
        have hiff : (cbL u = q ∧ cbL u ∉ HO (stK K₁ J (kapO ω)) h) ↔ (cbL u = q ∧ cbL u ∉ HO (stK K₁ J k₀) h) := and_congr_right fun h3 => not_congr (hlv (kapO ω) u h3)
        by_cases hu : cbL u = q ∧ cbL u ∉ HO (stK K₁ J k₀) h
        · rw [ite_eq_left hu, ite_eq_left (hiff.2 hu)]
          exact congrArg (· * η' u) ((congrArg (fun T => P.grK h (stK K₁ J (kapO ω)) (Y (ordO ω) (kapO ω)) w T u) (hSe (ordO ω) (kapO ω))).trans (hkk (ordO ω) (kapO ω) u hu.1))
        · rw [ite_eq_right hu, ite_eq_right fun h3 => hu (hiff.1 h3)]
      · rw [hUq, ← Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext u; simp [labs]
    refine (Sys.NB.sum U.powerset fun S' _ => (h1 (cut (cbh M h) S' η) (cut_abs _ _ _)).const_mul ((-1 : ℂ) ^ (U.card - S'.card))).mono ?_
    have h5 : ∀ n : ℕ, ‖(-1 : ℂ) ^ n‖ = 1 := fun n => by rw [norm_pow, norm_neg, norm_one, one_pow]
    simp only [h5, one_mul]
    have hn0 : nq dT q U = 0 := by
      rw [hUq]
      exact Nat.sInf_eq_zero.mpr (Or.inl ⟨∅, Finset.sum_empty, fun i hi => ⟨q, by rw [Finset.mem_singleton.1 hi]; exact Finset.mem_singleton_self _, Relation.ReflTransGen.refl⟩⟩)
    have hs := sum_abs_nn (labs (cbh M h) U) η
    rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul]
    unfold Eb
    rw [hn0, hUq, Finset.card_singleton]
    rw [hUq] at hs
    have h6 := H.s6
    rw [← hGb] at h6
    simp only [pow_one, Nat.cast_zero, mul_zero, Real.exp_zero, one_mul]
    calc _ = 2 * (P.PP h * Gb) * ((P.PP h)⁻¹ * ∑ u ∈ labs (cbh M h) {q}, |η u|) := by push_cast; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right h6 (by positivity)


omit hq in
/-- the rate of the system of the step. -/
theorem sysH1 (hA : 0 ≤ A.γ) (hh : h < g.N) (hs : AdmSys A.γ h s J r hr) (hr' : 0 ≤ A.γ / 80) : SysH g.N (h + 1) (sigS A.γ) (sysJ (h + 1) s J (A.γ / 80) hr') := by
  have h0 : s.Lip dT 1 (9 / 10 * A.γ * (1 / 5 : ℝ) ^ (g.N - h)) := TyR.sys_fst hs.2
  have h2 : (regW (h + 1) J (A.γ / 80) hr').swi.Lip dT 1 (A.γ / 80 * (1 / 5 : ℝ) ^ (g.N - (h + 1))) := netWts_lip (d := dT) (pl := fun c : ↥J => plW c.1) (fun _ : ↥J => (1 : ℝ)) (A.γ / 80 * (1 / 5 : ℝ) ^ (g.N - (h + 1))) (fun c => plW_ne c.1) (fun _ => le_refl 1) (by positivity) _
  have h4 := (prodNB s (regW (h + 1) J (A.γ / 80) hr').swi (MiP.lft (M := M) (N := g.N) (i := h + 1) hh 0)).2.2.2.1 dT 1 1 _ _ zero_le_one zero_le_one h0 h2
  rw [one_mul] at h4
  refine TaP.lip_mono h4 ?_
  have e : (1 / 5 : ℝ) ^ (g.N - h) = 1 / 5 * (1 / 5 : ℝ) ^ (g.N - (h + 1)) := by rw [← pow_succ']; congr 1; omega
  have h5 : (0 : ℝ) < (1 / 5 : ℝ) ^ (g.N - (h + 1)) := by positivity
  unfold sigS
  rw [e]; nlinarith

omit hq in
/-- one term that was taken out. -/
theorem termT (D : Dat P A K cR Cc h K₁ J w s r hr Y) (H : Sml P A K cR h lam) (hI : P.RegInd A K cR (h + 1)) {S : (↥J → Bool) → Lb (side M h) → ℝ} (hS : P.ShOK K h K₁ J S) (hSe : ∀ ω k, P.shf h (stK K₁ J k) (Y ω k) w = S k)
    {i : ℕ} (hi : h + 1 ≤ i) (hiN : i < g.N) {q₁ : Si (side M (i + 1))} (hq₁ : q₁ ∈ HO K₁ i \ RR K₁ (i + 1)) (hW : ∀ c ∈ J, q₁ ∉ ovW (i + 1) c) {x : Si (side M g.N)} (hx : prj g.N (i + 1) x = q₁)
    {U : Finset (Si (side M (h + 1)))} (hU : U.Nonempty) {η : Lb (side M h) → ℝ} (hη : ∀ u, |η u| ≤ P.PP h) (hr' : 0 ≤ A.γ / 80) :
    (sysJ (h + 1) s J (A.γ / 80) hr').NB x (Mix (cbh M h) U (fun η ω => (((P.Fh (h + 1)).tS (stK K₁ J (kapO ω)) (P.cS h (stK K₁ J (kapO ω)) (Y (ordO ω) (kapO ω)) w η) w i q₁ : ℝ) : ℂ)) η)
      (2 * K * Real.exp (-(3 / 2) * A.γ * 5 ^ (i + 1 - (h + 1)) * P.rh (h + 1)) * (54 * (K * (5 * P.PP h)) / cl0 P A cR h) ^ U.card * Real.exp (-(7 / 10 * A.γ) * (nq dT (prj g.N (h + 1) x) U : ℝ)) * ((P.PP h)⁻¹ * ∑ u ∈ labs (cbh M h) U, |η u|)) := by
  have hγ := D.γ0
  have hγ1 := D.γ1
  have hK := D.num.K1
  have hK0 : 0 < K := by linarith
  have hc0 := cl0_pos D
  have hP := H.PP0
  have hrhs : 0 ≤ 2 * K * Real.exp (-(3 / 2) * A.γ * 5 ^ (i + 1 - (h + 1)) * P.rh (h + 1)) * (54 * (K * (5 * P.PP h)) / cl0 P A cR h) ^ U.card * Real.exp (-(7 / 10 * A.γ) * (nq dT (prj g.N (h + 1) x) U : ℝ)) * ((P.PP h)⁻¹ * ∑ u ∈ labs (cbh M h) U, |η u|) := by
    have := sum_abs_nn (labs (cbh M h) U) η
    positivity
  by_cases hm : ∀ z ∈ U, 0 < mz (cbh M h) η z
  swap
  · push Not at hm
    obtain ⟨z, hz, h0⟩ := hm
    exact (nbz x hrhs).congr fun ω => Mix_z0 hz (le_antisymm h0 (mz_nn _ _ _)) _ ω
  have hm5 := mz_le (cb := cbh M h) (card5 (M := M) (h := h)) hP.le hη
  have hKa : ∀ z, K ≤ wa (cbh M h) U η (cl0 P A cR h) K z := fun z => wa_ge H.s1 hK0.le hm hm5 z
  have ha : ∀ z, 1 ≤ wa (cbh M h) U η (cl0 P A cR h) K z := fun z => hK.trans (hKa z)
  have hK1 : ∀ z, 1 ≤ wa (cbh M h) U η (cl0 P A cR h) K z / K := fun z => (one_le_div hK0).2 (hKa z)
  have hr₂ : 0 ≤ 7 / 10 * A.γ := by positivity
  have hr20 : 0 ≤ A.γ / 20 := by positivity
  obtain ⟨hsys, gam, hg1, hY'⟩ := step_adm D hS H.s1 hη hm ha hr₂ hr'
  have h1 := hI.C3 K₁ J w s (Si (side M (h + 1))) (fun z => MiP.fib g.N (h + 1) z) (wa (cbh M h) U η (cl0 P A cR h) K) (7 / 10 * A.γ) (fun z => fib_ne' D.num.hh z) ha hr₂ (A.γ / 80) hr' D.fam D.dis hKa hK1 hsys _ hY' i hi hiN q₁ hq₁ hW x hx hr20
  set W := swW g D.num.hh (fun z => wa (cbh M h) U η (cl0 P A cR h) K z / K) hK1 (7 / 10 * A.γ) hr₂ with hWd
  have hcov := fun (k : ↥J → Bool) (lam' : Si (side M (h + 1)) → Circle) hl' y => (reg_cov D.reg D.num.hh (fam_sub D.fam (stK_sub K₁ J k)) w (lam := lam') hl' y).2 i q₁
  let Hf : (↥J → Bool) → s.Om → (Si (side M (h + 1)) → Bool) → ℂ := fun k ω b => (((P.Fh (h + 1)).tS (stK K₁ J k) (P.cS h (stK K₁ J k) (Y ω k) w (labS (cbh M h) U η b)) w i q₁ -
    (P.Fh (h + 1)).tS (stK K₁ J k) (P.cS h (stK K₁ J k) (Y ω k) w (labS (cbh M h) U η fun _ => false)) w i q₁ : ℝ) : ℂ)
  have hstp : ∀ (ω : s.Om) (k : ↥J → Bool) (l : Lb (side M h) → ℝ), P.cS h (stK K₁ J k) (Y ω k) w l = P.stepY h K₁ J w Y S ω k l := fun ω k l =>
    congrArg (fun T : Lb (side M h) → ℝ => P.cn h (stK K₁ J k) (Y ω k) w fun u => T u + l u) (hSe ω k)
  have h2 := mix0 s W (regW (i + 1) J (A.γ / 20) hr20) (regW (h + 1) J (A.γ / 80) hr') x (fun T => ?_) Hf (h1.congr fun ω => ?_) U
  · have hlow := swW_low (hh := D.num.hh) (ha := hK1) (hr₂ := hr₂) (by linarith) x U
    refine (h2.congr fun ω => ?_).mono (wt_bd (K := K) (K' := K) hU hc0 hK0 hP (by positivity) hm hm5 (W := W.wt x U) (β := 7 / 10 * A.γ) (n := (nq dT (prj g.N (h + 1) x) U : ℝ)) hlow)
    refine (Mix_subc hU (fun η ω => (P.Fh (h + 1)).tS (stK K₁ J (kapO ω)) (P.cS h (stK K₁ J (kapO ω)) (Y (ordO ω) (kapO ω)) w η) w i q₁)
      (fun ω => (P.Fh (h + 1)).tS (stK K₁ J (kapO ω)) (P.cS h (stK K₁ J (kapO ω)) (Y (ordO ω) (kapO ω)) w (labS (cbh M h) U η fun _ => false)) w i q₁) η ω).symm.trans ?_
    unfold Mix
    refine Finset.sum_congr rfl fun S' hS' => congrArg (fun c : ℂ => (-1 : ℂ) ^ (U.card - S'.card) * c) ?_
    rw [← labS_cut (cb := cbh M h) (Finset.mem_powerset.1 hS') η]
    rfl
  · show (∏ _c ∈ T, (1 : ℝ)) * _ ≤ (∏ _c ∈ T, (1 : ℝ)) * _
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))) (Finset.prod_nonneg fun _ _ => zero_le_one)
    refine mul_le_mul (by linarith) (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) (by positivity) hr20
  · refine congrArg (fun r : ℝ => (r : ℂ)) (congrArg₂ (· - ·) ?_ ?_)
    · refine Eq.trans ?_ (hcov (kapO ω) _ (hg1 _ (kapO ω)) _).symm
      exact congrArg (fun y => (P.Fh (h + 1)).tS (stK K₁ J (kapO ω)) y w i q₁) (hstp _ _ _)
    · refine Eq.trans ?_ (hcov (kapO ω) _ (hg1 _ (kapO ω)) _).symm
      exact congrArg (fun y => (P.Fh (h + 1)).tS (stK K₁ J (kapO ω)) y w i q₁) (hstp _ _ _)

/-- the terms that were taken out. -/
theorem partT (D : Dat P A K cR Cc h K₁ J w s r hr Y) (H : Sml P A K cR h lam) (hI : P.RegInd A K cR (h + 1)) {S : (↥J → Bool) → Lb (side M h) → ℝ} (hS : P.ShOK K h K₁ J S) (hSe : ∀ ω k, P.shf h (stK K₁ J k) (Y ω k) w = S k) :
    PB P A h K₁ J s Y hr' q (fun n => lam ^ n) (fun σ y η => RT P h σ y w q η) := by
  intro U hU η hη x hx
  have hγ := D.γ0
  have hγ1 := D.γ1
  have hK := D.num.K1
  have hh := D.num.hh
  let Fi : (i : ℕ) → Finset (Si (side M (i + 1))) := fun i => (HO K₁ i \ RR K₁ (i + 1)).filter fun q₁ => prj (M := M) (i + 1) (h + 1) q₁ = q
  have hRT : ∀ k y η, RT P h (stK K₁ J k) y w q η = ∑ i ∈ Ioo h g.N, ∑ q₁ ∈ Fi i, (P.Fh (h + 1)).tS (stK K₁ J k) (P.cS h (stK K₁ J k) y w η) w i q₁ := fun k y η => by
    unfold RT
    refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨hi1, hi2⟩ := Finset.mem_Ioo.1 hi
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext q₁
    simp only [Fi, Finset.mem_filter, Finset.mem_sdiff]
    refine and_congr_left fun e => ?_
    have h1 := st_HO' D.fam hi2 (fun c hc => fam_WW (by omega) e (hq c hc)) k
    rw [h1.1, h1.2]
  set Bs : ℝ := (54 * (K * (5 * P.PP h)) / cl0 P A cR h) ^ U.card * Real.exp (-(7 / 10 * A.γ) * (nq dT q U : ℝ)) * ((P.PP h)⁻¹ * ∑ u ∈ labs (cbh M h) U, |η u|) with hBs
  have hBs0 : 0 ≤ Bs := by
    have := sum_abs_nn (labs (cbh M h) U) η
    have := cl0_pos D
    have := H.PP0
    positivity
  have h1 : (sysJ (h + 1) s J (A.γ / 80) hr').NB x (Mix (cbh M h) U (fun η ω => ((RT P h (stK K₁ J (kapO ω)) (Y (ordO ω) (kapO ω)) w q η : ℝ) : ℂ)) η)
      (∑ i ∈ Ioo h g.N, ∑ _q₁ ∈ Fi i, 3 * (2 * K * Real.exp (-(3 / 2) * A.γ * 5 ^ (i + 1 - (h + 1)) * P.rh (h + 1)) * Bs)) := by
    refine (Sys.NB.sum (Ioo h g.N) (F := fun i ω => ∑ q₁ ∈ Fi i, Mix (cbh M h) U (fun η ω => (((P.Fh (h + 1)).tS (stK K₁ J (kapO ω)) (P.cS h (stK K₁ J (kapO ω)) (Y (ordO ω) (kapO ω)) w η) w i q₁ : ℝ) : ℂ)) η ω) fun i hi =>
      Sys.NB.sum (Fi i) fun q₁ hq₁ => ?_).congr fun ω => ?_
    · obtain ⟨hi1, hi2⟩ := Finset.mem_Ioo.1 hi
      obtain ⟨m1, m2⟩ := Finset.mem_filter.1 hq₁
      obtain ⟨x', hx'⟩ := MiP.fib_ne (M := M) (N := g.N) (i := i + 1) hi2 q₁
      have hx2 : prj g.N (h + 1) x' = q := by rw [prj_comp (M := M) (N := g.N) (m := i + 1) hi2 x' _ (h + 1) rfl (by omega), hx', m2]
      have h2 := termT D H hI hS hSe (show h + 1 ≤ i by omega) hi2 m1 (fun c hc => fam_WW (by omega) m2 (hq c hc)) hx' hU hη hr'
      rw [hx2] at h2
      have h3 := MiP.mv (sysH1 hγ.le hh D.sys hr') (by unfold sigS; positivity) (by unfold sigS; linarith) 1 (x := x) (x' := x') (by rw [one_mul]; exact MiP.dT_fib (M := M) (N := g.N) (i := h + 1) hh (hx2.trans hx.symm)) h2
      refine h3.mono (le_of_eq ?_)
      rw [hBs]; ring
    · rw [← Finset.sum_congr rfl fun i _ => Mix_sum (Fi i) _ η ω, ← Mix_sum]
      exact Mix_congr fun S' _ => by rw [hRT]; push_cast; rfl
  refine h1.mono ?_
  have h2 : ∑ i ∈ Ioo h g.N, ∑ _q₁ ∈ Fi i, 3 * (2 * K * Real.exp (-(3 / 2) * A.γ * 5 ^ (i + 1 - (h + 1)) * P.rh (h + 1)) * Bs) ≤ 1 * Bs := by
    refine le_trans (Finset.sum_le_sum (g := fun i => (125 : ℝ) ^ (i - h) * (3 * (2 * K * Real.exp (-(3 / 2) * A.γ * 5 ^ (i + 1 - (h + 1)) * P.rh (h + 1)))) * Bs) fun i hi => ?_) ?_
    · obtain ⟨hi1, hi2⟩ := Finset.mem_Ioo.1 hi
      rw [Finset.sum_const, nsmul_eq_mul]
      have h3 : (Fi i).card ≤ 125 ^ (i - h) := by
        have h4 : Fi i ⊆ MiP.fib (M := M) (i + 1) (h + 1) q := fun q₁ hq₁ => MiP.mem_fib.2 (Finset.mem_filter.1 hq₁).2
        refine (Finset.card_le_card h4).trans (le_of_eq ?_)
        rw [MiP.card_fib (by omega)]; congr 1; omega
      have h5 : ((Fi i).card : ℝ) ≤ 125 ^ (i - h) := by exact_mod_cast h3
      calc _ ≤ (125 : ℝ) ^ (i - h) * (3 * (2 * K * Real.exp (-(3 / 2) * A.γ * 5 ^ (i + 1 - (h + 1)) * P.rh (h + 1)) * Bs)) := mul_le_mul_of_nonneg_right h5 (by positivity)
        _ = _ := by ring
    · rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right H.s8 hBs0
  refine h2.trans ?_
  have h3 := sw_num D H hU η (q := q) (B := 1) (K' := K) (by linarith) le_rfl zero_le_one (by
    rw [one_mul]
    refine (Real.exp_le_one_iff.2 ?_).trans hK
    have : (0 : ℝ) ≤ nq dT q U := Nat.cast_nonneg _
    nlinarith)
  refine le_trans (le_of_eq ?_) h3
  rw [hBs]; ring

end

end VeP

end

end PaperLean

namespace PaperLean

noncomputable section

namespace VeP

open NewLeanP5 (cd dT)

variable {M κ : ℕ} [NeZero M] {g : Geom M κ}

def ShP [LamR] (P : RPar g) (A : RBase) (K cR : ℝ) : Prop := ∀ h, h < g.N → ∀ (K₁ J : Fam g) (w : Wd M) (s : Sys (Si (side M g.N))) (r : ℝ) (hr : 0 ≤ r) (Y : s.Om → (↥J → Bool) → Yy (side M h)),
  IsFam g (K₁ ∪ J) → Disjoint K₁ J → AdmSys A.γ h s J r hr → P.Adm K cR 1 h s K₁ J w Y → ∀ ω₀ : s.Om,
    (∀ ω k u, P.shf h (stK K₁ J k) (Y ω k) w u = P.shf h (stK K₁ J k) (Y ω₀ k) w u) ∧ P.ShOK K h K₁ J (fun k => P.shf h (stK K₁ J k) (Y ω₀ k) w) ∧
    ∀ ω k u, cbL u ∉ HO (stK K₁ J k) h →
      |P.grK h (stK K₁ J k) (Y ω k) w 0 u + ∑ u', P.fmK h (stK K₁ J k) (Y ω k) w 0 u u' * P.shf h (stK K₁ J k) (Y ω₀ k) w u'| ≤ Real.exp (-(A.γ / 5) * P.rh (h + 1))

def GrP [LamR] (P : RPar g) (A : RBase) (K cR : ℝ) : Prop := ∀ h, h < g.N → ∀ (K₁ J : Fam g) (w : Wd M) (s : Sys (Si (side M g.N))) (r : ℝ) (hr : 0 ≤ r) (Y : s.Om → (↥J → Bool) → Yy (side M h)),
  IsFam g (K₁ ∪ J) → Disjoint K₁ J → AdmSys A.γ h s J r hr → P.Adm K cR 1 h s K₁ J w Y → ∀ ω₀ : s.Om, let S := fun k => P.shf h (stK K₁ J k) (Y ω₀ k) w
    (∀ k u, cbL u ∉ HO (stK K₁ J k) h → ∀ x, prj g.N (h + 1) x = cbL u →
      s.NB x (fun ω => ((P.grK h (stK K₁ J k) (Y ω k) w (S k) u : ℝ) : ℂ)) (K ^ 10 * cR⁻¹ ^ 3 * P.pk (h + 1) ^ 2 * P.p.ek h + Real.exp (-(A.γ / 6) * P.rh (h + 1)))) ∧
    ∀ (k k' : ↥J → Bool) (c : ↥J), (∀ c', c' ≠ c → k c' = k' c') → ∀ u, cbL u ∉ ovW (h + 1) c.1 → ∀ ω, P.grK h (stK K₁ J k) (Y ω k) w (S k) u = P.grK h (stK K₁ J k') (Y ω k') w (S k') u

example [LamR] : ShiftBd = RLem fun A K cR => fun {_ _} _ {_} P => ShP P A K cR := rfl
example [LamR] : GradBd = RLem fun A K cR => fun {_ _} _ {_} P => GrP P A K cR := rfl

/-- what is claimed at one cube. -/
def Core [LamR] (P : RPar g) (A : RBase) (h : ℕ) (K₁ J : Fam g) (w : Wd M) (s : Sys (Si (side M g.N))) (Y : s.Om → (↥J → Bool) → Yy (side M h)) (hr' : 0 ≤ A.γ / 80) (q : Si (side M (h + 1))) (b : ℕ → ℝ) : Prop :=
  PB P A h K₁ J s Y hr' q b (fun σ y η => Rq P h σ y w q η) ∧ ∀ ω k, nearQ P h (stK K₁ J k) q → C2 (fq P h (stK K₁ J k) (Y ω k) w q)

section
variable [LamR]
variable {P : RPar g} {A : RBase} {K cR Cc lam : ℝ} {h : ℕ} {K₁ J : Fam g} {w : Wd M} {s : Sys (Si (side M g.N))} {r : ℝ} {hr : 0 ≤ r} {Y : s.Om → (↥J → Bool) → Yy (side M h)}

theorem core_q (hA : A.OK) (D : Dat P A K cR Cc h K₁ J w s r hr Y) (H : Sml P A K cR h lam) (hI : P.RegInd A K cR (h + 1)) (hT : TayP P A K cR) (hSh : ShP P A K cR) (hGr : GrP P A K cR) (ω₀ : s.Om) (hr' : 0 ≤ A.γ / 80) {q : Si (side M (h + 1))}
    (hq : ∀ c ∈ J, q ∉ ovW (h + 1) c) : Core P A h K₁ J w s Y hr' q (fun n => 5 * lam ^ n) := by
  obtain ⟨h1, h2, -⟩ := hSh h D.num.hh K₁ J w s r hr Y D.fam D.dis D.sys D.adm ω₀
  obtain ⟨h3, h4⟩ := hGr h D.num.hh K₁ J w s r hr Y D.fam D.dis D.sys D.adm ω₀
  have hSe : ∀ ω k, P.shf h (stK K₁ J k) (Y ω k) w = (fun k => P.shf h (stK K₁ J k) (Y ω₀ k) w) k := fun ω k => funext fun u => h1 ω k u
  have a1 := ((partW (hr' := hr') hq D H hI h2 hSe).add (partM hq hA D H hI hT h2 hSe)).add ((partG hq D H hSe h3 h4).add (partT hq D H hI h2 hSe))
  refine ⟨fun U hU η hη x hx => (a1 U hU η hη x hx).mono (le_of_eq (by ring)), fun ω k hn => ?_⟩
  exact (near_ser (hr' := hr') hq D H hT h2 hSe ((st_near D.num D.fam hq k).1 hn)).1 ω k

/-! ## one region with a fixed state -/

/-- the state of `c₀` is `b`. -/
def exK (c₀ : Str g.p) (b : Bool) (k' : ↥(J.erase c₀) → Bool) : ↥J → Bool := fun c => if e : c.1 = c₀ then b else k' ⟨c.1, Finset.mem_erase.2 ⟨e, c.2⟩⟩
def onK (c₀ : Str g.p) (b : Bool) (K₁ : Fam g) : Fam g := if b = true then insert c₀ K₁ else K₁
def reK (c₀ : Str g.p) (k : ↥J → Bool) : ↥(J.erase c₀) → Bool := fun c => k ⟨c.1, Finset.mem_of_mem_erase c.2⟩

theorem ex_re {c₀ : Str g.p} (hc : c₀ ∈ J) (k : ↥J → Bool) : exK c₀ (k ⟨c₀, hc⟩) (reK c₀ k) = k := by
  funext c
  unfold exK reK
  split_ifs with e
  · congr 1; exact Subtype.ext e.symm
  · rfl

theorem mem_stK {K₁ J : Fam g} {k : ↥J → Bool} {c : Str g.p} : c ∈ stK K₁ J k ↔ c ∈ K₁ ∨ ∃ h : c ∈ J, k ⟨c, h⟩ = true := by
  unfold stK
  rw [Finset.mem_union, Finset.mem_image]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨c', h1, rfl⟩
    exact ⟨c'.2, (Finset.mem_filter.1 h1).2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨c, h1⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, h2⟩, rfl⟩

theorem stK_ex {c₀ : Str g.p} (hc : c₀ ∈ J) (b : Bool) (k' : ↥(J.erase c₀) → Bool) : stK (onK c₀ b K₁) (J.erase c₀) k' = stK K₁ J (exK c₀ b k') := by
  ext c
  rw [mem_stK, mem_stK]
  by_cases e : c = c₀
  · subst e
    have h1 : ¬ ∃ h : c ∈ J.erase c, k' ⟨c, h⟩ = true := fun ⟨h, _⟩ => (Finset.notMem_erase c J) h
    have h2 : (∃ h : c ∈ J, exK c b k' ⟨c, h⟩ = true) ↔ b = true := by
      constructor
      · rintro ⟨h, h2⟩; unfold exK at h2; rwa [dite_eq_left rfl] at h2
      · intro h2; exact ⟨hc, by unfold exK; rw [dite_eq_left rfl]; exact h2⟩
    rw [h2]
    unfold onK
    cases b
    · simp
    · simp
  · have h1 : c ∈ onK c₀ b K₁ ↔ c ∈ K₁ := by unfold onK; split_ifs <;> simp [e]
    rw [h1]
    refine or_congr_right ⟨?_, ?_⟩
    · rintro ⟨h2, h3⟩
      exact ⟨Finset.mem_of_mem_erase h2, by unfold exK; rw [dite_eq_right e]; exact h3⟩
    · rintro ⟨h2, h3⟩
      unfold exK at h3; rw [dite_eq_right e] at h3
      exact ⟨_, h3⟩

theorem netp_map {Q I I' : Type} {d : Q → Q → ℕ} {pl : I → Finset Q} (e : I' ↪ I) (q : Q) (T : Finset I') : netp d pl q (T.map e) = netp d (fun i => pl (e i)) q T := by
  unfold netp netS
  congr 1
  ext n
  refine exists_congr fun G => and_congr_right fun _ => ?_
  simp only [Finset.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]

/-- the inclusion of the smaller set of regions. -/
def inJ (c₀ : Str g.p) : ↥(J.erase c₀) ↪ ↥J := ⟨fun c => ⟨c.1, Finset.mem_of_mem_erase c.2⟩, fun c c' e => Subtype.ext (show c.1 = c'.1 from congrArg (fun z : ↥J => z.1) e)⟩

theorem regW_res (c₀ : Str g.p) (i : ℕ) (r : ℝ) (hr : 0 ≤ r) (x : Si (side M g.N)) (T : Finset ↥(J.erase c₀)) : (regW i J r hr).wt x (T.map (inJ c₀)) = (regW i (J.erase c₀) r hr).wt x T := by
  show (∏ _c ∈ T.map (inJ c₀), (1 : ℝ)) * Real.exp (_ * (netp dT (fun c : ↥J => plW c.1) x (T.map (inJ c₀)) : ℝ)) = (∏ _c ∈ T, (1 : ℝ)) * Real.exp (_ * (netp dT (fun c : ↥(J.erase c₀) => plW c.1) x T : ℝ))
  rw [Finset.prod_const_one, Finset.prod_const_one, netp_map]; rfl

theorem sum_lft {A B B' : Type} [Fintype A] [Fintype B] [Fintype B'] (e : B' ↪ B) (T : Finset (A ⊕ B')) : lft (T.map (Function.Embedding.sumMap (Function.Embedding.refl A) e)) = lft T ∧ rgt (T.map (Function.Embedding.sumMap (Function.Embedding.refl A) e)) = (rgt T).map e := by
  constructor
  · ext i
    rw [NeP.mem_lft, NeP.mem_lft]
    exact Finset.mem_map' (f := Function.Embedding.sumMap (Function.Embedding.refl A) e) (a := Sum.inl i)
  · ext i
    rw [NeP.mem_rgt, Finset.mem_map, Finset.mem_map]
    constructor
    · rintro ⟨a | b, h1, h2⟩
      · simp at h2
      · exact ⟨b, NeP.mem_rgt.2 h1, by simpa using h2⟩
    · rintro ⟨b, h1, rfl⟩
      exact ⟨Sum.inr b, NeP.mem_rgt.1 h1, rfl⟩

theorem sysJ_res (c₀ : Str g.p) (i : ℕ) (r : ℝ) (hr : 0 ≤ r) (x : Si (side M g.N)) (T : Finset (s.I ⊕ ↥(J.erase c₀))) :
    (sysJ i s J r hr).wt x (T.map (Function.Embedding.sumMap (Function.Embedding.refl s.I) (inJ c₀))) = (sysJ i s (J.erase c₀) r hr).wt x T := by
  show s.wt x (lft _) * (regW i J r hr).wt x (rgt _) = s.wt x (lft T) * (regW i (J.erase c₀) r hr).wt x (rgt T)
  exact congrArg₂ (· * ·) (congrArg (s.wt x) (sum_lft (inJ c₀) T).1) ((congrArg ((regW i J r hr).wt x) (sum_lft (inJ c₀) T).2).trans (regW_res c₀ i r hr x _))

/-- the data with a fixed state of one region. -/
theorem dat_res (D : Dat P A K cR Cc h K₁ J w s r hr Y) {c₀ : Str g.p} (hc : c₀ ∈ J) (b : Bool) : Dat P A K cR Cc h (onK c₀ b K₁) (J.erase c₀) w s r hr (fun ω k' => Y ω (exK c₀ b k')) where
  num := D.num
  cR0 := D.cR0
  γ0 := D.γ0
  γ1 := D.γ1
  adN := D.adN
  reg := D.reg
  fam := fam_sub D.fam (by
    intro c hc'
    rcases Finset.mem_union.1 hc' with h1 | h1
    · unfold onK at h1
      split_ifs at h1
      · rcases Finset.mem_insert.1 h1 with rfl | h1
        · exact Finset.mem_union_right _ hc
        · exact Finset.mem_union_left _ h1
      · exact Finset.mem_union_left _ h1
    · exact Finset.mem_union_right _ (Finset.mem_of_mem_erase h1))
  dis := by
    have h0 := Finset.disjoint_left.1 D.dis
    refine Finset.disjoint_left.2 fun c h1 h2 => ?_
    obtain ⟨h3, h4⟩ := Finset.mem_erase.1 h2
    unfold onK at h1
    split_ifs at h1
    · exact (Finset.mem_insert.1 h1).elim h3 fun h5 => h0 h5 h4
    · exact h0 h1 h4
  sys := ⟨D.sys.1, fun x x' T => by
    have h1 := D.sys.2 x x' (T.map (Function.Embedding.sumMap (Function.Embedding.refl s.I) (inJ c₀)))
    exact (le_of_eq (sysJ_res (s := s) (J := J) c₀ h r hr x T).symm).trans (h1.trans (le_of_eq (congrArg _ (sysJ_res (s := s) (J := J) c₀ h r hr x' T))))⟩
  adm := {
    A1 := fun ω k k' c hk x hx => D.adm.A1 ω (exK c₀ b k) (exK c₀ b k') ⟨c.1, Finset.mem_of_mem_erase c.2⟩ (fun c' hc' => by
      unfold exK
      split_ifs with e
      · rfl
      · exact hk _ fun e' => hc' (Subtype.ext (show c'.1 = c.1 from congrArg (fun z : ↥(J.erase c₀) => z.1) e'))) x hx
    A2 := fun ω ω' k x hx => D.adm.A2 ω ω' (exK c₀ b k) x (by rw [← stK_ex hc]; exact hx)
    A3 := fun k q hq => D.adm.A3 (exK c₀ b k) q (by rw [← stK_ex hc]; exact hq)
    A4 := fun ω k => by rw [stK_ex hc]; exact D.adm.A4 ω (exK c₀ b k) }

/-- the state of a region over the cube has norm 1. -/
theorem bit_one {c₀ : Str g.p} (hc : c₀ ∈ J) (hh : h < g.N) {q : Si (side M (h + 1))} (hq : q ∈ ovW (h + 1) c₀) {x : Si (side M g.N)} (hx : prj g.N (h + 1) x = q) (hr' : 0 ≤ A.γ / 80) (f : Bool → ℂ) (hf : ∀ b, ‖f b‖ ≤ 1) :
    (sysJ (h + 1) s J (A.γ / 80) hr').NB x (fun ω => f (kapO ω ⟨c₀, hc⟩)) 1 := by
  have h1 : (regW (h + 1) J (A.γ / 80) hr').swi.NB x (fun ω => f (ω ⟨c₀, hc⟩ : Bool)) 1 := by
    refine (Sys.NB.of_reads x ({(⟨c₀, hc⟩ : ↥J)} : Finset ↥J) zero_le_one (fun ω ω' e => ?_) fun ω => hf _).mono ?_
    · exact congrArg f (e _ (Finset.mem_singleton_self _))
    · show (∏ _c ∈ ({(⟨c₀, hc⟩ : ↥J)} : Finset ↥J), (1 : ℝ)) * Real.exp (_ * (netp dT (fun c : ↥J => plW c.1) x {(⟨c₀, hc⟩ : ↥J)} : ℝ)) * 1 ≤ 1
      have hxW : x ∈ ovW g.N c₀ := by
        rw [mem_ovW, up_prj g.N (h + 1) hh, hx]; exact mem_ovW.1 hq
      have h2 : x ∈ plW c₀ := by
        unfold plW; rw [ite_eq_left ⟨x, hxW⟩]; exact hxW
      have h3 : netp dT (fun c : ↥J => plW c.1) x {(⟨c₀, hc⟩ : ↥J)} = 0 :=
        Nat.sInf_eq_zero.mpr (Or.inl ⟨∅, Finset.sum_empty, fun i hi => ⟨x, by rw [Finset.mem_singleton.1 hi]; exact h2, Relation.ReflTransGen.refl⟩⟩)
      rw [h3]; simp
  exact NeP.snd_NB (s := s) h1

/-- the claim at every cube. -/
theorem core_all (hA : A.OK) (D : Dat P A K cR Cc h K₁ J w s r hr Y) (H : Sml P A K cR h lam) (hI : P.RegInd A K cR (h + 1)) (hT : TayP P A K cR) (hSh : ShP P A K cR) (hGr : GrP P A K cR) (ω₀ : s.Om) (hr' : 0 ≤ A.γ / 80) (q : Si (side M (h + 1))) :
    Core P A h K₁ J w s Y hr' q (fun n => 10 * lam ^ n) := by
  have hl := H.l0
  by_cases hq : ∀ c ∈ J, q ∉ ovW (h + 1) c
  · obtain ⟨h1, h2⟩ := core_q hA D H hI hT hSh hGr ω₀ hr' hq
    refine ⟨fun U hU η hη x hx => (h1 U hU η hη x hx).mono (mul_le_mul_of_nonneg_right ?_ (Eb_nn H U η)), h2⟩
    have : 0 ≤ lam ^ U.card := by positivity
    linarith
  · push Not at hq
    obtain ⟨c₀, hc, hqc⟩ := hq
    have hq' : ∀ c ∈ J.erase c₀, q ∉ ovW (h + 1) c := fun c hc' h1 => by
      obtain ⟨hne, hcJ⟩ := Finset.mem_erase.1 hc'
      have h2 := D.fam.2 c (Finset.mem_union_right _ hcJ) c₀ (Finset.mem_union_right _ hc) hne _ (mem_ovW.1 h1) _ (mem_ovW.1 hqc)
      have h3 := MiP.dT_self (up M (h + 1) q)
      omega
    have hC := fun b => core_q hA (dat_res D hc b) H hI hT hSh hGr ω₀ hr' hq'
    refine ⟨fun U hU η hη x hx => ?_, fun ω k hn => ?_⟩
    · let F : Bool → (sysJ (h + 1) s J (A.γ / 80) hr').Om → ℂ := fun b ω => Mix (cbh M h) U (fun η (ω : (sysJ (h + 1) s (J.erase c₀) (A.γ / 80) hr').Om) => ((Rq P h (stK (onK c₀ b K₁) (J.erase c₀) (kapO ω)) (Y (ordO ω) (exK c₀ b (kapO ω))) w q η : ℝ) : ℂ)) η (pairO (ordO ω) (reK c₀ (kapO ω)))
      have hF : ∀ b, (sysJ (h + 1) s J (A.γ / 80) hr').NB x (F b) (5 * lam ^ U.card * Eb P A h q U η) := fun b => by
        refine nb_emb (s := sysJ (h + 1) s J (A.γ / 80) hr') (s' := sysJ (h + 1) s (J.erase c₀) (A.γ / 80) hr') (Function.Embedding.sumMap (Function.Embedding.refl s.I) (inJ c₀)) (fun ω => pairO (ordO ω) (reK c₀ (kapO ω))) ?_ (fun T => (sysJ_res c₀ _ _ _ x T).le) ((hC b).1 U hU η hη x hx)
        rintro ω ω' (i | i) hi
        · exact hi
        · exact hi
      have hFe : ∀ ω, F (kapO ω ⟨c₀, hc⟩) ω = Mix (cbh M h) U (fun η ω => ((Rq P h (stK K₁ J (kapO ω)) (Y (ordO ω) (kapO ω)) w q η : ℝ) : ℂ)) η ω := fun ω => by
        refine Finset.sum_congr rfl fun S' _ => ?_
        have e1 : exK c₀ (kapO ω ⟨c₀, hc⟩) (reK c₀ (kapO ω)) = kapO ω := ex_re hc (kapO ω)
        have e2 : stK (onK c₀ (kapO ω ⟨c₀, hc⟩) K₁) (J.erase c₀) (reK c₀ (kapO ω)) = stK K₁ J (kapO ω) := (stK_ex hc _ _).trans (congrArg _ e1)
        have e3 : Y (ordO ω) (exK c₀ (kapO ω ⟨c₀, hc⟩) (reK c₀ (kapO ω))) = Y (ordO ω) (kapO ω) := congrArg _ e1
        exact congrArg (fun r : ℝ => (-1 : ℂ) ^ (U.card - S'.card) * (r : ℂ)) (congrArg₂ (fun σ y => Rq P h σ y w q (cut (cbh M h) S' η)) e2 e3)
      have h1 := ((bit_one (s := s) hc D.num.hh hqc hx hr' (fun b => if b = true then 1 else 0) (fun b => by cases b <;> simp)).mul (hF true)).add
        ((bit_one (s := s) hc D.num.hh hqc hx hr' (fun b => if b = true then 0 else 1) (fun b => by cases b <;> simp)).mul (hF false))
      refine (h1.congr fun ω => ?_).mono (le_of_eq (by ring))
      rw [← hFe]
      cases kapO ω ⟨c₀, hc⟩ <;> simp
    · have e1 := ex_re hc k
      have e2 := (stK_ex (K₁ := K₁) hc (k ⟨c₀, hc⟩) (reK c₀ k)).trans (congrArg _ e1)
      have h1 : nearQ P h (stK (onK c₀ (k ⟨c₀, hc⟩) K₁) (J.erase c₀) (reK c₀ k)) q → C2 (fq P h (stK (onK c₀ (k ⟨c₀, hc⟩) K₁) (J.erase c₀) (reK c₀ k)) (Y ω (exK c₀ (k ⟨c₀, hc⟩) (reK c₀ k))) w q) := (hC (k ⟨c₀, hc⟩)).2 ω (reK c₀ k)
      rw [e2, e1] at h1
      exact h1 hn

/-! ## measurability -/

theorem Rq_meas (hR : RegP P) (hh : h < g.N) (σ : Fam g) (y : Yy (side M h)) (w : Wd M) (q : Si (side M (h + 1))) {φ : (Lb (side M h) → ℝ) → (Lb (side M h) → ℝ)} (hφ : Measurable φ) : Measurable fun η => Rq P h σ y w q (φ η) := by
  obtain ⟨-, -, h1, h2⟩ := hR (h + 1) hh σ
  have hc : Measurable fun η => (P.cS h σ y w (φ η), w) := ((cS_meas P h σ y w).comp hφ).prodMk measurable_const
  unfold Rq
  refine (Measurable.add ?_ ?_).add (Measurable.add ?_ ?_)
  · unfold RW
    split_ifs
    · exact measurable_const
    · exact (h1 q).2.comp hc
  · unfold RM
    by_cases a : q ∈ RR σ (h + 1)
    · simp only [a, ite_true]; exact measurable_const
    · simp only [a, ite_false]
      refine ((h1 q).1.comp hc).sub ?_
      split_ifs
      · exact (T2_meas _).comp hφ
      · exact measurable_const
  · unfold RG
    refine Finset.measurable_sum _ fun u _ => ?_
    split_ifs
    · exact ((measurable_pi_apply u).comp hφ).const_mul _
    · exact measurable_const
  · unfold RT
    refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun q₁ _ => ?_
    split_ifs
    · exact (h2 i q₁).comp hc
    · exact measurable_const

end

end VeP

end

end PaperLean

namespace PaperLean

noncomputable section

namespace VeP

open NewLeanP5 (cd dT)

/-! ## several lemmas of the common form at once -/

theorem rlem_and [LamR] {C₁ C₂ : ∀ (_A : RBase) (_K _cR : ℝ) {M κ : ℕ} [NeZero M] {g : Geom M κ} (_P : RPar g), Prop} (H₁ : RLem C₁) (H₂ : RLem C₂) : RLem fun A K cR => fun {_ _} _ {_} P => C₁ A K cR P ∧ C₂ A K cR P := by
  intro δ Mc gM k h1 h2 h3 h4 h5 h6 h7
  obtain ⟨cH, CH, ν₀, a1, a2, a3, a4, γ₀, a5, H₁⟩ := H₁ δ Mc gM k h1 h2 h3 h4 h5 h6 h7
  obtain ⟨_, _, _, _, _, _, _, γ₀', a5', H₂⟩ := H₂ δ Mc gM k h1 h2 h3 h4 h5 h6 h7
  refine ⟨cH, CH, ν₀, a1, a2, a3, a4, min γ₀ γ₀', lt_min a5 a5', fun A b1 b2 b3 b4 b5 b6 κ₁ ε b7 b8 => ?_⟩
  obtain ⟨Cd, K₀, c1, c2, H₁⟩ := H₁ A b1 b2 b3 b4 b5 (b6.trans (min_le_left _ _)) κ₁ ε b7 b8
  obtain ⟨_, K₀', _, c2', H₂⟩ := H₂ A b1 b2 b3 b4 b5 (b6.trans (min_le_right _ _)) κ₁ ε b7 b8
  refine ⟨Cd, max K₀ K₀', c1, c2.trans (le_max_left _ _), fun K hK => ?_⟩
  obtain ⟨cR₀, d1, H₁⟩ := H₁ K ((le_max_left _ _).trans hK)
  obtain ⟨cR₀', d1', H₂⟩ := H₂ K ((le_max_right _ _).trans hK)
  refine ⟨min cR₀ cR₀', lt_min d1 d1', fun cR e1 e2 => ?_⟩
  obtain ⟨η₀, f1, H₁⟩ := H₁ cR e1 (e2.trans (min_le_left _ _))
  obtain ⟨η₀', f1', H₂⟩ := H₂ cR e1 (e2.trans (min_le_right _ _))
  exact ⟨min η₀ η₀', lt_min f1 f1', fun M κ _ g P hP => ⟨H₁ M κ g P (TyR.Good_mono (lt_min f1 f1') (min_le_left _ _) hP), H₂ M κ g P (TyR.Good_mono (lt_min f1 f1') (min_le_right _ _) hP)⟩⟩

theorem rpre_use [LamR] {C₀ : ∀ (_A : RBase) (_K _cR : ℝ) {M κ : ℕ} [NeZero M] {g : Geom M κ} (_P : RPar g), Prop} {C : ∀ (_cH _CH _ν₀ _κ₁ _ε _Cd : ℝ) (_A : RBase) (_K _cR : ℝ) {M κ : ℕ} [NeZero M] {g : Geom M κ} (_P : RPar g), Prop} (H₀ : RLem C₀)
    (H : ∀ A : RBase, A.OK → ∀ κ₁ ε : ℝ, 0 < κ₁ → 0 < ε → ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∀ K : ℝ, K₀ ≤ K → ∃ cR₀ : ℝ, 0 < cR₀ ∧ ∀ cR : ℝ, 0 < cR → cR ≤ cR₀ → ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ (M κ : ℕ) [NeZero M] (g : Geom M κ) (P : RPar g), P.Good A K cR η₀ → C₀ A K cR P →
      ∀ cH CH ν₀ Cd : ℝ, C cH CH ν₀ κ₁ ε Cd A K cR P) : RPre C := by
  intro δ Mc gM k h1 h2 h3 h4 h5 h6 h7
  obtain ⟨cH, CH, ν₀, a1, a2, a3, a4, γ₀, a5, H₀⟩ := H₀ δ Mc gM k h1 h2 h3 h4 h5 h6 h7
  refine ⟨cH, CH, ν₀, a1, a2, a3, a4, γ₀, a5, fun A b1 b2 b3 b4 b5 b6 κ₁ ε b7 b8 => ?_⟩
  obtain ⟨Cd, K₀, c1, c2, H₀⟩ := H₀ A b1 b2 b3 b4 b5 b6 κ₁ ε b7 b8
  obtain ⟨K₀', c2', H⟩ := H A b1 κ₁ ε b7 b8
  refine ⟨Cd, max K₀ K₀', c1, c2.trans (le_max_left _ _), fun K hK => ?_⟩
  obtain ⟨cR₀, d1, H₀⟩ := H₀ K ((le_max_left _ _).trans hK)
  obtain ⟨cR₀', d1', H⟩ := H K ((le_max_right _ _).trans hK)
  refine ⟨min cR₀ cR₀', lt_min d1 d1', fun cR e1 e2 => ?_⟩
  obtain ⟨η₀, f1, H₀⟩ := H₀ cR e1 (e2.trans (min_le_left _ _))
  obtain ⟨η₀', f1', H⟩ := H cR e1 (e2.trans (min_le_right _ _))
  exact ⟨min η₀ η₀', lt_min f1 f1', fun M κ _ g P hP => H M κ g P (TyR.Good_mono (lt_min f1 f1') (min_le_right _ _) hP) (H₀ M κ g P (TyR.Good_mono (lt_min f1 f1') (min_le_left _ _) hP)) cH CH ν₀ Cd⟩

/-- one small number for finitely many conditions. -/
theorem small_ex (l : List (ℝ × ℝ)) (h : ∀ p ∈ l, 0 < p.1 ∧ 0 < p.2) : ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ p ∈ l, p.1 * η ≤ p.2 := by
  induction l with
  | nil => exact ⟨1, one_pos, le_rfl, fun p hp => absurd hp List.not_mem_nil⟩
  | cons a l ih =>
    obtain ⟨η, h1, h2, h3⟩ := ih fun p hp => h p (List.mem_cons_of_mem _ hp)
    obtain ⟨a1, a2⟩ := h a List.mem_cons_self
    refine ⟨min η (a.2 / a.1), lt_min h1 (by positivity), (min_le_left _ _).trans h2, fun p hp => ?_⟩
    rcases List.mem_cons.1 hp with rfl | hp
    · calc p.1 * min η (p.2 / p.1) ≤ p.1 * (p.2 / p.1) := mul_le_mul_of_nonneg_left (min_le_right _ _) a1.le
        _ = p.2 := by field_simp
    · exact (mul_le_mul_of_nonneg_left (min_le_left _ _) (h p (List.mem_cons_of_mem _ hp)).1.le).trans (h3 p hp)

variable {M κ : ℕ} [NeZero M] {g : Geom M κ}

/-- the conditions on the last small number. -/
def conds [LamR] (A : RBase) (K cR lam : ℝ) : List (ℝ × ℝ) :=
  [(6 * K ^ 3 * C2k A, cR), (304 * K ^ 4 * C2k A / cR, lam), (144 * K ^ 3 / cR, lam), (K * (144 * K ^ 3 / cR) ^ 3, lam ^ 3), (9 / 4 * K ^ 2 * (K ^ 10 * cR⁻¹ ^ 3 + 1), lam), (12 * K, 1), (2000 * K ^ 2, 1), (1, A.k.c₂)]

theorem sml_of [LamR] {P : RPar g} {A : RBase} {K cR lam η : ℝ} {h : ℕ} (hA : A.OK) (hK : max 100 (300 / A.γ) ≤ K) (hcR : 0 < cR) (hcR2 : K * cR ≤ A.k.c₂) (hl0 : 0 < lam) (hl1 : lam ≤ 1) (hη0 : 0 < η) (hη1 : η ≤ 1) (hc : ∀ p ∈ conds A K cR lam, p.1 * η ≤ p.2)
    (hP : P.Good A K cR η) (hh : h < g.N) : TyR.Num P A K cR 0 h ∧ Sml P A K cR h lam := by
  have hγ := hA.γ_pos
  have hK100 : 100 ≤ K := (le_max_left _ _).trans hK
  have hKγ : 300 ≤ A.γ * K := by
    have := (le_max_right _ _).trans hK
    rw [div_le_iff₀ hγ] at this; linarith
  have hK0 : 0 < K := by linarith
  have hC2 := C2k_pos A
  simp only [conds, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hc
  obtain ⟨c1, c2, c3, c5, c6, c8, c9, c10⟩ := hc
  have hP1 := TyR.Good_mono hη0 hη1 hP
  have hL1 : 1 ≤ P.LL (h + 1) := GeP.LL_ge hP1 hh
  have heh : P.p.eh (h + 1) = P.p.ek h := rfl
  have he0 := hP.e_pos
  have hek : 0 < P.p.ek h := by unfold Par.ek; positivity
  have hrhl := hP.rh_low (h + 1) (by omega) hh
  have hpk1 : 1 ≤ P.pk (h + 1) := one_le_pow₀ hL1
  have hLe := fun m hm => TyR.L_small hη1 hη0 hP (i := h + 1) hh (m := m) hm
  rw [heh] at hLe
  have hepk : P.pk (h + 1) * P.p.ek h ≤ η := hLe 8 (by norm_num)
  have hepk3 : P.pk (h + 1) ^ 3 * P.p.ek h ≤ η := by
    have := hLe 24 (by norm_num)
    unfold RPar.pk; rw [← pow_mul]; exact this
  have hek1 : P.p.ek h ≤ η := by have := hLe 0 (by norm_num); simpa using this
  have hexp : P.p.ek h = Real.exp (-P.LL (h + 1)) := TyR.eh_exp hP1 (h + 1)
  have hNum : TyR.Num P A K cR 0 h :=
    { K1 := by linarith
      good := hP1
      hh := hh
      rh100 := by
        have h2 : (100 : ℝ) ≤ P.rh (h + 1) := by nlinarith
        exact_mod_cast h2
      c7 := by rw [hP.c₇_eq]; exact hcR2
      c7p := by rw [hP.c₇_eq]; positivity
      c7' := by rw [zero_mul]; norm_num
      xh := hP.x_le.trans (by linarith)
      ep := by nlinarith [sq_nonneg K] }
  have hPP : P.PP h = 9 / 8 * (K ^ 2 * P.pk (h + 1)) := TyR.PP_eq hNum
  have hPP0 : 0 < P.PP h := by rw [hPP]; positivity
  have hPe : P.PP h * P.p.ek h ≤ 9 / 8 * K ^ 2 * η := by
    rw [hPP]
    calc _ = 9 / 8 * K ^ 2 * (P.pk (h + 1) * P.p.ek h) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hepk (by positivity)
  have hcl : cl0 P A cR h = cR / (C2k A * P.p.ek h) := by unfold cl0; rw [div_div]
  have hth : K * P.p.ek h / cR * P.PP h ≤ 9 / 8 * K ^ 3 / cR * η := by
    calc _ = K / cR * (P.PP h * P.p.ek h) := by ring
      _ ≤ K / cR * (9 / 8 * K ^ 2 * η) := mul_le_mul_of_nonneg_left hPe (by positivity)
      _ = _ := by ring
  have hrh0 : (0 : ℝ) ≤ P.rh (h + 1) := Nat.cast_nonneg _
  have hrhg : 300 * P.LL (h + 1) ≤ A.γ * P.rh (h + 1) := by
    calc _ ≤ (A.γ * K) * P.LL (h + 1) := mul_le_mul_of_nonneg_right hKγ (by linarith)
      _ = A.γ * (K * P.LL (h + 1)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hrhl hγ.le
  refine ⟨hNum, ⟨hl0, hl1, hPP0, by linarith, ?_, ?_, ?_, ?_, ?_, ?_, by linarith, ?_⟩⟩
  · rw [hcl, le_div_iff₀ (by positivity)]
    calc _ = 5 * K * C2k A * (P.PP h * P.p.ek h) := by ring
      _ ≤ 5 * K * C2k A * (9 / 8 * K ^ 2 * η) := mul_le_mul_of_nonneg_left hPe (by positivity)
      _ = 45 / 8 * (K ^ 3 * C2k A * η) := by ring
      _ ≤ 6 * (K ^ 3 * C2k A * η) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = 6 * K ^ 3 * C2k A * η := by ring
      _ ≤ cR := c1
  · rw [hcl]
    calc _ = 270 * K ^ 2 * C2k A / cR * (P.PP h * P.p.ek h) := by field_simp; ring
      _ ≤ 270 * K ^ 2 * C2k A / cR * (9 / 8 * K ^ 2 * η) := mul_le_mul_of_nonneg_left hPe (by positivity)
      _ = 1215 / 4 * (K ^ 4 * C2k A / cR * η) := by ring
      _ ≤ 304 * (K ^ 4 * C2k A / cR * η) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = 304 * K ^ 4 * C2k A / cR * η := by ring
      _ ≤ lam := c2
  · have h1 : 8 * (9 / 8 * K ^ 3 / cR * η) = 1 / 16 * (144 * K ^ 3 / cR * η) := by ring
    linarith
  · have h1 : 128 * (9 / 8 * K ^ 3 / cR * η) = 144 * K ^ 3 / cR * η := by ring
    linarith
  · calc _ = K * (128 * K / cR * (9 / 8 * K ^ 2)) ^ 3 * (P.pk (h + 1) ^ 3 * P.p.ek h) := by rw [hPP]; field_simp
      _ ≤ K * (128 * K / cR * (9 / 8 * K ^ 2)) ^ 3 * η := mul_le_mul_of_nonneg_left hepk3 (by positivity)
      _ = K * (144 * K ^ 3 / cR) ^ 3 * η := by congr 3; ring
      _ ≤ _ := c5
  · have h1 : Real.exp (-(A.γ / 6) * P.rh (h + 1)) ≤ P.p.ek h := by
      rw [hexp]; exact Real.exp_le_exp.2 (by linarith)
    have h2 : P.p.ek h ≤ P.pk (h + 1) ^ 2 * P.p.ek h := le_mul_of_one_le_left hek.le (one_le_pow₀ hpk1)
    calc _ ≤ 2 * (P.PP h * (K ^ 10 * cR⁻¹ ^ 3 * P.pk (h + 1) ^ 2 * P.p.ek h + P.pk (h + 1) ^ 2 * P.p.ek h)) := by gcongr; exact h1.trans h2
      _ = 9 / 4 * K ^ 2 * (K ^ 10 * cR⁻¹ ^ 3 + 1) * (P.pk (h + 1) ^ 3 * P.p.ek h) := by rw [hPP]; ring
      _ ≤ 9 / 4 * K ^ 2 * (K ^ 10 * cR⁻¹ ^ 3 + 1) * η := mul_le_mul_of_nonneg_left hepk3 (by positivity)
      _ ≤ _ := c6
  · -- the sum over the heights
    have h1 : ∀ i ∈ Ioo h g.N, (125 : ℝ) ^ (i - h) * (3 * (2 * K * Real.exp (-(3 / 2) * A.γ * 5 ^ (i + 1 - (h + 1)) * P.rh (h + 1)))) ≤ 6 * K * P.p.ek h * (1 / 2) ^ (i - h) := fun i hi => by
      obtain ⟨hi1, hi2⟩ := Finset.mem_Ioo.1 hi
      rw [show i + 1 - (h + 1) = i - h by omega]
      set j := i - h with hj
      have h5 : (1 : ℝ) + j ≤ 5 ^ j := by
        have : 1 + j ≤ 5 ^ j := by have := Nat.lt_pow_self (n := j) (show 1 < 5 by norm_num); omega
        exact_mod_cast this
      have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
      have h6 : Real.exp (-(3 / 2) * A.γ * 5 ^ j * P.rh (h + 1)) ≤ P.p.ek h * Real.exp (-(10 : ℝ)) ^ j := by
        rw [hexp, ← Real.exp_nat_mul, ← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have h7 : 300 * P.LL (h + 1) * 5 ^ j ≤ A.γ * P.rh (h + 1) * 5 ^ j := mul_le_mul_of_nonneg_right hrhg (by positivity)
        have h8 : 300 * P.LL (h + 1) * (1 + j) ≤ 300 * P.LL (h + 1) * 5 ^ j := mul_le_mul_of_nonneg_left h5 (by linarith)
        nlinarith
      have h9 : (125 : ℝ) * Real.exp (-(10 : ℝ)) ≤ 1 / 2 := by
        have h10 : (250 : ℝ) ≤ Real.exp 10 := by
          have h11 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
          have h12 : Real.exp 10 = Real.exp 1 ^ 10 := by rw [← Real.exp_nat_mul]; norm_num
          rw [h12]
          exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h11 10)
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]; linarith
      calc _ ≤ (125 : ℝ) ^ j * (3 * (2 * K * (P.p.ek h * Real.exp (-(10 : ℝ)) ^ j))) := by gcongr
        _ = 6 * K * P.p.ek h * (125 * Real.exp (-(10 : ℝ))) ^ j := by rw [mul_pow]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h9 _) (by positivity)
    refine (Finset.sum_le_sum h1).trans ?_
    rw [← Finset.mul_sum]
    have h2 : ∑ i ∈ Ioo h g.N, (1 / 2 : ℝ) ^ (i - h) ≤ 2 := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg (t := Ico h g.N) (fun i hi => ?_) fun _ _ _ => by positivity).trans ?_
      · obtain ⟨hi1, hi2⟩ := Finset.mem_Ioo.1 hi
        exact Finset.mem_Ico.2 ⟨hi1.le, hi2⟩
      · rw [Finset.sum_Ico_eq_sum_range]
        simp only [add_tsub_cancel_left]
        exact MiP.half_sum _
    calc _ ≤ 6 * K * P.p.ek h * 2 := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 12 * K * P.p.ek h := by ring
      _ ≤ 12 * K * η := mul_le_mul_of_nonneg_left hek1 (by positivity)
      _ ≤ 1 := c8

/-- the hypotheses for given parameters. -/
def Hyps [LamR] (A : RBase) (K cR : ℝ) (P : RPar g) : Prop := AdN P A K cR ∧ RegP P ∧ TayP P A K cR ∧ ShP P A K cR ∧ GrP P A K cR

theorem hyps [LamR] (h1 : RegLaw) (h2 : ShiftBd) (h3 : GradBd) : RLem fun A K cR => fun {_ _} _ {_} P => Hyps A K cR P :=
  rlem_and admStepN (rlem_and h1 (rlem_and (tayReg admStepN) (rlem_and h2 h3)))

end VeP

open VeP in
/-- **L7.** The exponent of the step is the quadratic form at the parameters plus vertices with norms at every field, with networks, and with a small sum. -/
theorem vertBd [LamR] (hReg : RegLaw) (hSh : ShiftBd) (hGr : GradBd) : VertBd := by
  refine rpre_use (hyps hReg hSh hGr) fun A hA κ₁ ε hκ hε => ?_
  have hγ := hA.γ_pos
  obtain ⟨lam₀, hlam₀, hV⟩ := vert_mk (κ₁ := κ₁) (ε := ε) (σ := sigS A.γ) (β := 69 / 100 * A.γ) hκ hε (by unfold sigS; positivity) (by unfold sigS; linarith)
  set lam : ℝ := min 1 (lam₀ / 10) with hlam
  have hl0 : 0 < lam := lt_min one_pos (by positivity)
  have hl1 : lam ≤ 1 := min_le_left _ _
  have hl2 : 10 * lam ≤ lam₀ := by have : lam ≤ lam₀ / 10 := min_le_right _ _
                                   linarith
  refine ⟨max 100 (300 / A.γ), le_trans (by norm_num) (le_max_left _ _), fun K hK => ?_⟩
  have hK0 : 0 < K := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans hK)
  have hc2 := A.k.c₂_pos
  refine ⟨A.k.c₂ / K, by positivity, fun cR hcR hcR' => ?_⟩
  have hcR2 : K * cR ≤ A.k.c₂ := by rw [le_div_iff₀ hK0] at hcR'; linarith
  have hC2 := C2k_pos A
  obtain ⟨η₀, hη0, hη1, hc⟩ := small_ex (conds A K cR lam) (by
    simp only [conds, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨⟨by positivity, hcR⟩, ⟨by positivity, hl0⟩, ⟨by positivity, hl0⟩, ⟨by positivity, by positivity⟩, ⟨by positivity, hl0⟩, ⟨by positivity, one_pos⟩, ⟨by positivity, one_pos⟩, ⟨one_pos, hc2⟩⟩)
  refine ⟨η₀, hη0, fun M κ _ g P hP hH cH CH ν₀ Cd h hh hI K₁ J w s r hr Y hF hdis hs hY ω₀ hr' => ?_⟩
  obtain ⟨hAd, hR, hT, hSh', hGr'⟩ := hH
  obtain ⟨hNum, hSml⟩ := sml_of hA hK hcR hcR2 hl0 hl1 hη0 hη1 hc hP hh
  have D : Dat P A K cR 0 h K₁ J w s r hr Y := ⟨hNum, hcR, hγ, hA.γ_le.trans hA.gM_le, hAd, hR, hF, hdis, hs, hY⟩
  have hC := core_all hA D hSml hI hT hSh' hGr' ω₀ hr'
  have hSe : ∀ ω k, P.shf h (stK K₁ J k) (Y ω k) w = P.shf h (stK K₁ J k) (Y ω₀ k) w := fun ω k => funext fun u => (hSh' h hh K₁ J w s r hr Y hF hdis hs hY ω₀).1 ω k u
  obtain ⟨V, vb, len, v1, v2, v3, v4, v5, v6⟩ := hV (Si (side M g.N)) (Si (side M (h + 1))) (Lb (side M h)) NewLeanP5.dT (cbh M h) MiP.cubesT (sysJ (h + 1) s J (A.γ / 80) hr') (prj g.N (h + 1)) (fun q q' F B hB x hx => by
      obtain ⟨x', h1, h2⟩ := lift_dT (M := M) (N := g.N) _ (h + 1) rfl hh x q'
      have h3 := (hB x' h1).move (sysH1 hγ.le hh hs hr') x x' zero_le_one
      refine h3.mono ?_
      rw [one_mul]
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (hB x' h1).nonneg
      rw [hx] at h2
      have h4 : (NewLeanP5.dT x x' : ℝ) ≤ 5 ^ (g.N - (h + 1)) * NewLeanP5.dT q q' := by exact_mod_cast h2
      have h5 : 0 ≤ sigS A.γ := by unfold sigS; positivity
      calc _ ≤ sigS A.γ * (1 / 5 : ℝ) ^ (g.N - (h + 1)) * (5 ^ (g.N - (h + 1)) * NewLeanP5.dT q q') := mul_le_mul_of_nonneg_left h4 (by positivity)
        _ = sigS A.γ * ((1 / 5 : ℝ) ^ (g.N - (h + 1)) * 5 ^ (g.N - (h + 1))) * NewLeanP5.dT q q' := by ring
        _ = _ := by rw [TaP.pow_cancel, mul_one]) (P.PP h) (10 * lam) hSml.PP0 (by positivity) hl2
    (fun q η ω => ((Rq P h (stK K₁ J (kapO ω)) (Y (ordO ω) (kapO ω)) w q η : ℝ) : ℂ)) (fun q φ hφ _ ω => Complex.measurable_ofReal.comp (Rq_meas hR hh _ _ w q hφ)) (fun q U hU η hη x hx => by
      refine ((hC q).1 U hU η hη x hx).mono ?_
      have h1 : 10 * lam ^ U.card ≤ (10 * lam) ^ U.card := by
        rw [mul_pow]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        simpa using pow_le_pow_right₀ (show (1 : ℝ) ≤ 10 by norm_num) hU.card_pos
      refine (mul_le_mul_of_nonneg_right h1 (Eb_nn hSml U η)).trans (le_of_eq ?_)
      unfold Eb; ring)
  refine ⟨V, vb, len, v1, v2, v3, v4, fun B hB => ?_, fun η hη ω => ?_⟩
  · obtain ⟨q, hq, h1⟩ := v5 B hB
    exact ⟨q, hq, fun x hx η _ => h1 x hx η⟩
  · have h1 := Rq_sum (P := P) (h := h) (σ := stK K₁ J (kapO ω)) (y := Y (ordO ω) (kapO ω)) (w := w) (fun q hq => (hC q).2 (ordO ω) (kapO ω) hq) η
    rw [hSe] at h1
    refine (congrArg (fun r : ℝ => (r : ℂ)) h1).trans ?_
    rw [v6 η hη ω]
    push_cast
    rfl

end

end PaperLean

#print axioms PaperLean.vertBd
