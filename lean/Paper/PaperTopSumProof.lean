import PaperFactProof
import PaperCooProof

/-!
# The first step: proof of `TopSum` (module `PaperOnen`)

For held and live labels and integers `l` of the components, `TsP.mm = l - kk` is an integer field on the finest plaquettes whose curvature is the principal curvature plus `(2 pi / e0) l`; `kk` depends on the configuration only.
`TsP.plaq_small`, `TsP.plaq_win` : the principal angle of a plaquette of a step is at most `4 c7 + 24 tau` if the relative angles over the blocks of its corners are at most `tau` and the coarse links are regular there.
`TsP.arg_small`, `TsP.kk_closed`, `TsP.mm_closed` : where the factors are not 0 the principal angles without a free integer are at most 1, so the integer field is closed.
`TsP.ThZ_eq`, `TsP.weight`, `TsP.obs` : factor of the structure, weight, observables are the products over the components. `TsP.sums` : the bijection between closed integer fields and integers of the components, for the sum of any function of the terms.
-/

set_option autoImplicit false

/-! ## Part A: small angles of the plaquettes of a step -/

open Finset MeasureTheory
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

namespace TsP

open NewLeanP5 (dT)

section
variable {n : ℕ} [NeZero n]

theorem arg_mul_exp (c : Circle) (φ : ℝ) : |Complex.arg ((c * Circle.exp φ : Circle) : ℂ)| ≤ |Complex.arg (c : ℂ)| + |φ| := by
  have h : c * Circle.exp φ = Circle.exp (Complex.arg (c : ℂ) + φ) := by rw [Circle.exp_add, Circle.exp_arg]
  rw [h]
  exact (FsP.arg_exp_le _).trans (abs_add_le _ _)

theorem off_ev (x : Si (5 * n)) {μ ν : Fin 3} (h : ν ≠ μ) : off (x + ev (5 * n) μ) ν = off x ν := by
  have h1 : (x + ev (5 * n) μ) ν = x ν := by rw [Pi.add_apply, ev_apply, if_neg h, add_zero]
  unfold off
  simp only [h1]

/-- the part of the links that comes from the coarse links. -/
def cVv (v : Bo n → Circle) (b : Bo (5 * n)) : Circle := if (off b.1 b.2 : ℕ) = 4 then v (bl b.1, b.2) else 1

/-- the coarse links contribute the coarse plaquette, or nothing. -/
theorem plC_cVv (v : Bo n → Circle) (q : Pl (5 * n)) : CeP.plC (cVv v) q = 1 ∨ CeP.plC (cVv v) q = CeP.plC v (bl q.1, q.2) := by
  obtain ⟨x, ⟨⟨μ, ν⟩, hd⟩⟩ := q
  have hd' : μ < ν := hd
  have hn : ν ≠ μ := ne_of_gt hd'
  simp only [CeP.plC, cVv, off_ev x hn, off_ev x hn.symm]
  by_cases h1 : (off x μ : ℕ) = 4 <;> by_cases h2 : (off x ν : ℕ) = 4
  · right
    rw [if_pos h1, if_pos h2, if_pos h1, if_pos h2, AvP.bl_face x μ h1, AvP.bl_face x ν h2]
  · left
    rw [if_pos h1, if_neg h2, if_pos h1, if_neg h2, AvP.bl_in x ν h2]; simp
  · left
    rw [if_neg h1, if_pos h2, if_neg h1, if_pos h2, AvP.bl_in x μ h1]; simp
  · left
    rw [if_neg h1, if_neg h2, if_neg h1, if_neg h2]; simp

/-- the links of a step at small angles. -/
theorem fib_small (v : Bo n → Circle) (θ : frB n → ℝ) {τ : ℝ} (h0 : 0 ≤ τ) (hτ : τ ≤ 1 / 50) (hθ : ∀ b, |θ b| ≤ τ) (b : Bo (5 * n)) : ∃ φ : ℝ, |φ| ≤ 6 * τ ∧ fib v (lnk θ) b = cVv v b * Circle.exp φ := by
  by_cases h4 : (off b.1 b.2 : ℕ) = 4
  · have h1 := TaP.extB_NB (n := n) (s := SysPt Unit) (q := ()) h0 (fun _ b => (θ b : ℂ)) b fun b' _ => ((Sys.NB.const () ((θ b' : ℝ) : ℂ)).mono (by rw [Complex.norm_real]; exact hθ b'))
    have h2 := h1.norm_le fun i => i.elim
    refine ⟨(extB (fun b => (θ b : ℂ)) b).re, (Complex.abs_re_le_norm _).trans h2, ?_⟩
    apply Circle.coe_injective
    rw [CrP.fib_lnk v θ b h4 fun b' _ => (hθ b').trans hτ, Circle.coe_mul, Circle.coe_exp, CrP.extB_re, mul_comm (extB _ _) Complex.I]
    unfold cVv; rw [if_pos h4]
  · unfold cVv
    rw [AvP.fib_in v _ h4, CrP.setT_lnk, if_neg h4]
    by_cases hf : b ∉ treeB n ∧ b ∉ fcB n
    · exact ⟨θ ⟨b, hf⟩, (hθ _).trans (by linarith), by rw [one_mul]; exact CrP.lnk_free θ ⟨b, hf⟩⟩
    · exact ⟨0, by rw [abs_zero]; linarith, by rw [Circle.exp_zero, mul_one]; unfold lnk; exact dif_neg hf⟩

/-- **a plaquette of the links of a step** at small angles over its blocks: at most the coarse plaquette and 24 times the bound of the angles. -/
theorem plaq_small (v : Bo n → Circle) (θ : frB n → ℝ) (q : Pl (5 * n)) {τ ω : ℝ} (h0 : 0 ≤ τ) (hτ : τ ≤ 1 / 50)
    (hθ : ∀ b : frB n, (∃ z ∈ crn (Sum.inr (Sum.inr q) : EC (5 * n)), bl b.1.1 = bl z) → |TyR.rdA (θ b)| ≤ τ) (hv : |Complex.arg (plaqU (cl v) (bl q.1, q.2))| ≤ ω) :
    |Complex.arg (plaqU (cl (fib v (lnk θ))) q)| ≤ ω + 24 * τ := by
  let θ' : frB n → ℝ := fun b => if ∃ z ∈ crn (Sum.inr (Sum.inr q) : EC (5 * n)), bl b.1.1 = bl z then TyR.rdA (θ b) else 0
  have h1 : ∀ b, |θ' b| ≤ τ := fun b => by
    show |if _ then _ else _| ≤ τ
    split_ifs with h
    · exact hθ b h
    · rw [abs_zero]; exact h0
  have hc : ∀ b : Bo (5 * n), b.1 ∈ crn (Sum.inr (Sum.inr q) : EC (5 * n)) → b.1 + ev _ b.2 ∈ crn (Sum.inr (Sum.inr q) : EC (5 * n)) → fib v (lnk θ) b = fib v (lnk θ') b := by
    intro b b1 b2
    rw [← TyR.lnk_rd θ]
    refine AdS.fib_cg2 b (fun _ => rfl) fun b' hb' => ?_
    unfold lnk
    by_cases hf : b' ∉ treeB n ∧ b' ∉ fcB n
    · rw [dif_pos hf, dif_pos hf]
      refine congrArg Circle.exp (if_pos ?_).symm
      rcases hb' with e | e
      · exact ⟨_, b1, e⟩
      · exact ⟨_, b2, e⟩
    · rw [dif_neg hf, dif_neg hf]
  have c1 : q.1 ∈ crn (Sum.inr (Sum.inr q) : EC (5 * n)) := mem_insert_self _ _
  have c2 : q.1 + ev _ q.2.1.1 ∈ crn (Sum.inr (Sum.inr q) : EC (5 * n)) := mem_insert_of_mem (mem_insert_self _ _)
  have c3 : q.1 + ev _ q.2.1.2 ∈ crn (Sum.inr (Sum.inr q) : EC (5 * n)) := mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))
  have c4 : q.1 + ev _ q.2.1.1 + ev _ q.2.1.2 ∈ crn (Sum.inr (Sum.inr q) : EC (5 * n)) := mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
  have c5 : q.1 + ev _ q.2.1.2 + ev _ q.2.1.1 ∈ crn (Sum.inr (Sum.inr q) : EC (5 * n)) := by rw [add_right_comm]; exact c4
  obtain ⟨φ₁, a1, b1⟩ := fib_small v θ' h0 hτ h1 (q.1, q.2.1.1)
  obtain ⟨φ₂, a2, b2⟩ := fib_small v θ' h0 hτ h1 (q.1 + ev _ q.2.1.1, q.2.1.2)
  obtain ⟨φ₃, a3, b3⟩ := fib_small v θ' h0 hτ h1 (q.1 + ev _ q.2.1.2, q.2.1.1)
  obtain ⟨φ₄, a4, b4⟩ := fib_small v θ' h0 hτ h1 (q.1, q.2.1.2)
  have e1 : CeP.plC (fib v (lnk θ)) q = CeP.plC (cVv v) q * Circle.exp (φ₁ + φ₂ - φ₃ - φ₄) := by
    unfold CeP.plC
    rw [hc (q.1, q.2.1.1) c1 c2, hc (q.1 + ev _ q.2.1.1, q.2.1.2) c2 c4, hc (q.1 + ev _ q.2.1.2, q.2.1.1) c3 c5, hc (q.1, q.2.1.2) c1 c3, b1, b2, b3, b4, Circle.exp_sub, Circle.exp_sub, Circle.exp_add]
    simp only [mul_inv, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
  have e2 : |φ₁ + φ₂ - φ₃ - φ₄| ≤ 4 * (6 * τ) := FsP.four_le a1 a2 a3 a4
  have hω : 0 ≤ ω := (abs_nonneg _).trans hv
  rw [CeP.plC_coe, e1]
  refine (arg_mul_exp _ _).trans ?_
  rcases plC_cVv v q with h | h
  · rw [h, Circle.coe_one, Complex.arg_one, abs_zero]; linarith
  · rw [h]
    rw [CeP.plC_coe] at hv
    linarith

end

/-! ## regular coarse links -/

variable {M N : ℕ} [NeZero M] {h : ℕ}

/-- a coarse plaquette at a regular site is small. -/
theorem plaq_rgl (p : Par M N) {s : ℕ} {c₇ : ℝ} (hs : 2 ≤ s) (hn : 4 * s + 4 ≤ side M h) {y : Yy (side M h)} (q : Pl (side M h)) (H : p.Rgl h s c₇ y q.1) : |Complex.arg (plaqU (cl y.2) q)| ≤ 4 * c₇ := by
  have h1 : ∀ x : Si (side M h), ∀ μ, dT (x + ev _ μ) x ≤ 1 := fun x μ => by rw [MiP.dT_comm]; exact MiP.dT_ev1 x μ
  have h0 : ∀ x : Si (side M h), dT x x ≤ 0 := fun x => by rw [MiP.dT_self]
  have h2 : ∀ b : Bo (side M h), dT b.1 q.1 ≤ s → dT (b.1 + ev _ b.2) q.1 ≤ s → |Complex.arg ((guC (radG y.2 q.1) y.2 b : Circle) : ℂ)| ≤ c₇ := by
    intro b b1 b2
    have h3 := H.2 b
    unfold Par.fa at h3
    rw [Complex.norm_real, CeP.foldA_in hn q.1 _ b b1 b2, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity), mul_comm c₇] at h3
    exact le_of_mul_le_mul_left h3 (by positivity)
  have c0 : dT q.1 q.1 ≤ s := (h0 _).trans (Nat.zero_le _)
  have c1 : dT (q.1 + ev _ q.2.1.1) q.1 ≤ s := (h1 _ _).trans (by omega)
  have c2 : dT (q.1 + ev _ q.2.1.2) q.1 ≤ s := (h1 _ _).trans (by omega)
  have c3 : dT (q.1 + ev _ q.2.1.1 + ev _ q.2.1.2) q.1 ≤ s := (MiP.dT_tri _ (q.1 + ev _ q.2.1.1) _).trans ((add_le_add (h1 _ _) (h1 _ _)).trans hs)
  have c4 : dT (q.1 + ev _ q.2.1.2 + ev _ q.2.1.1) q.1 ≤ s := (MiP.dT_tri _ (q.1 + ev _ q.2.1.2) _).trans ((add_le_add (h1 _ _) (h1 _ _)).trans hs)
  have a1 := h2 (q.1, q.2.1.1) c0 c1
  have a2 := h2 (q.1 + ev _ q.2.1.1, q.2.1.2) c1 c3
  have a3 := h2 (q.1 + ev _ q.2.1.2, q.2.1.1) c2 c4
  have a4 := h2 (q.1, q.2.1.2) c0 c2
  rw [CeP.plC_coe, ← CeP.plC_gauge (radG y.2 q.1)]
  have e : CeP.plC (guC (radG y.2 q.1) y.2) q = Circle.exp (Complex.arg ((guC (radG y.2 q.1) y.2 (q.1, q.2.1.1) : Circle) : ℂ) + Complex.arg ((guC (radG y.2 q.1) y.2 (q.1 + ev _ q.2.1.1, q.2.1.2) : Circle) : ℂ) -
      Complex.arg ((guC (radG y.2 q.1) y.2 (q.1 + ev _ q.2.1.2, q.2.1.1) : Circle) : ℂ) - Complex.arg ((guC (radG y.2 q.1) y.2 (q.1, q.2.1.2) : Circle) : ℂ)) := by
    rw [Circle.exp_sub, Circle.exp_sub, Circle.exp_add, Circle.exp_arg, Circle.exp_arg, Circle.exp_arg, Circle.exp_arg, div_eq_mul_inv, div_eq_mul_inv]
    rfl
  rw [e]
  exact (FsP.arg_exp_le _).trans (FsP.four_le a1 a2 a3 a4)

/-! ## plaquettes with windows -/

variable {κ : ℕ} {g : Geom M κ} {P : RPar g}

/-- **a plaquette of the new configuration** is small if the windows hold over the blocks of its corners. -/
theorem plaq_win [LamR] {n : ℕ} (hs : 2 ≤ P.s n) (hn : 4 * P.s n + 4 ≤ side M n) (σ : Fam g) (w : Wd M) (y : Yy (side M n)) (l : Lb (side M n) → ℝ) (q : Pl (5 * side M n)) {T Ct : ℝ} (hC : ∀ b, |P.p.tc n (P.s n) P.c₇ y b| ≤ Ct)
    (h0 : 0 ≤ Ct + P.p.eh (n + 1) * T) (hτ : Ct + P.p.eh (n + 1) * T ≤ 1 / 50)
    (hw : ∀ x : Si (side M (n + 1)), (∃ z ∈ crn (Sum.inr (Sum.inr q) : EC (5 * side M n)), bl (n := side M n) x = bl z) → P.winL n T (P.cn n σ y w l) y x ≠ 0) :
    |Complex.arg (plaqU (cl (m := 5 * side M n) (P.cn n σ y w l).2) q)| ≤ 4 * P.c₇ + 24 * (Ct + P.p.eh (n + 1) * T) := by
  have hw' : ∀ x : Si (side M (n + 1)), (∃ z ∈ crn (Sum.inr (Sum.inr q) : EC (5 * side M n)), bl (n := side M n) x = bl z) → P.p.Rgl n (P.s n) P.c₇ y (bl (n := side M n) x) ∧ P.p.labLe n (P.s n) P.c₇ T (P.cn n σ y w l) y x := by
    intro x hx
    by_contra hc
    exact hw x hx (if_neg hc)
  refine plaq_small (n := side M n) y.2 (TyR.raw P n σ y w l) q h0 hτ (fun b hb => ?_) ?_
  · obtain ⟨_, h2⟩ := (hw' b.1.1 hb).2
    have h3 := h2 b rfl
    have e1 : (axY (n := side M n) (P.cn n σ y w l)).2 = fib y.2 (lnk (TyR.raw P n σ y w l)) := TyR.axY_fib (n := side M n) _ _ _
    rw [e1, TyR.rel_fib] at h3
    have h4 := hC b
    have h5 := abs_sub_abs_le_abs_sub (TyR.rdA (TyR.raw P n σ y w l b)) (P.p.tc n (P.s n) P.c₇ y b)
    linarith
  · refine plaq_rgl P.p hs hn (bl q.1, q.2) ?_
    exact (hw' q.1 ⟨q.1, mem_insert_self _ _, rfl⟩).1

end TsP

end

end PaperLean

/-! ## Part B: closed integer fields, principal and true curvature -/

open Finset MeasureTheory
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

namespace TsP

open NewLeanP5 (dT)

section
variable {m : ℕ} [NeZero m]

/-- the integer between the curvature with the integer field 0 and the principal curvature. -/
def kk (e : ℝ) (u : Bo m → Circle) (q : Pl m) : ℤ := round ((e * curvC e u (fun _ => 0) q - Complex.arg (plaqU (cl u) q)) / (2 * Real.pi))

theorem kk_spec {e : ℝ} (he : 0 < e) (u : Bo m → Circle) (q : Pl m) : e * curvC e u (fun _ => 0) q = Complex.arg (plaqU (cl u) q) + kk e u q * (2 * Real.pi) := by
  obtain ⟨k, hk⟩ := ScP.curvC_arg he u (fun _ => 0) q
  have h1 : (e * curvC e u (fun _ => 0) q - Complex.arg (plaqU (cl u) q)) / (2 * Real.pi) = (k : ℝ) := by
    rw [hk, add_sub_cancel_left, mul_div_cancel_right₀ _ (by positivity)]
  have h2 : kk e u q = k := by unfold kk; rw [h1, round_intCast]
  rw [h2]; exact hk

omit [NeZero m] in
theorem curvC_zero (e : ℝ) (u : Bo m → Circle) (k : Pl m → ℤ) (q : Pl m) : curvC e u k q = curvC e u (fun _ => 0) q + 2 * Real.pi / e * (k q : ℝ) := by
  unfold curvC HiggsIF.curv
  rw [Int.cast_zero, mul_zero, add_zero]

/-- the curvature with the integer field `l - kk`: the principal curvature and the integers `l`. -/
theorem curvC_kk {e : ℝ} (he : 0 < e) (u : Bo m → Circle) (l : Pl m → ℤ) (q : Pl m) : curvC e u (fun q => l q - kk e u q) q = Complex.arg (plaqU (cl u) q) / e + 2 * Real.pi / e * (l q : ℝ) := by
  have h1 := kk_spec he u q
  have h2 : curvC e u (fun _ => 0) q = (Complex.arg (plaqU (cl u) q) + kk e u q * (2 * Real.pi)) / e := by rw [← h1]; field_simp
  rw [curvC_zero, h2]; push_cast; ring

/-- the six faces of the 3-cube at `x`. -/
def Face (x : Si m) (q : Pl m) : Prop := q = (x + ev m 0, HiggsIF.d12) ∨ q = (x, HiggsIF.d12) ∨ q = (x + ev m 1, HiggsIF.d02) ∨ q = (x, HiggsIF.d02) ∨ q = (x + ev m 2, HiggsIF.d01) ∨ q = (x, HiggsIF.d01)

theorem Face.hasF {S : Finset (Pl m)} {x : Si m} {q : Pl m} (h : Face x q) (hq : q ∈ S) : hasF S x := by
  refine ⟨q, hq, ?_⟩
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inr ⟨0, (by decide : (0 : Fin 3) ≠ 1), (by decide : (0 : Fin 3) ≠ 2), rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨1, (by decide : (1 : Fin 3) ≠ 0), (by decide : (1 : Fin 3) ≠ 2), rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨2, (by decide : (2 : Fin 3) ≠ 0), (by decide : (2 : Fin 3) ≠ 1), rfl⟩
  · exact Or.inl rfl

theorem dPl_congr {k k' : Pl m → ℤ} {x : Si m} (h : ∀ q, Face x q → k q = k' q) : HiggsIF.dPlaq k x = HiggsIF.dPlaq k' x := by
  unfold HiggsIF.dPlaq
  rw [h (x + HiggsIF.unitVec (ZMod m) 0, HiggsIF.d12) (Or.inl rfl), h (x, HiggsIF.d12) (Or.inr (Or.inl rfl)), h (x + HiggsIF.unitVec (ZMod m) 1, HiggsIF.d02) (Or.inr (Or.inr (Or.inl rfl))),
    h (x, HiggsIF.d02) (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), h (x + HiggsIF.unitVec (ZMod m) 2, HiggsIF.d01) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), h (x, HiggsIF.d01) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))]

/-- the exterior derivative of the curvature without integers vanishes. -/
theorem dB_closed (e : ℝ) (u : Bo m → Circle) (x : Si m) :
    curvC e u (fun _ => 0) (x + ev m 0, HiggsIF.d12) - curvC e u (fun _ => 0) (x, HiggsIF.d12) - (curvC e u (fun _ => 0) (x + ev m 1, HiggsIF.d02) - curvC e u (fun _ => 0) (x, HiggsIF.d02)) +
      (curvC e u (fun _ => 0) (x + ev m 2, HiggsIF.d01) - curvC e u (fun _ => 0) (x, HiggsIF.d01)) = 0 := by
  simp only [curvC, HiggsIF.curv, HiggsIF.dBond, HiggsIF.d01, HiggsIF.d02, HiggsIF.d12]
  rw [add_right_comm x (HiggsIF.unitVec (ZMod m) 1) (HiggsIF.unitVec (ZMod m) 0),
    add_right_comm x (HiggsIF.unitVec (ZMod m) 2) (HiggsIF.unitVec (ZMod m) 0),
    add_right_comm x (HiggsIF.unitVec (ZMod m) 2) (HiggsIF.unitVec (ZMod m) 1)]
  ring

/-- **at a 3-cube with small principal angles** the integers `kk` are closed. -/
theorem kk_closed {e : ℝ} (he : 0 < e) (u : Bo m → Circle) (x : Si m) (hs : ∀ q, Face x q → |Complex.arg (plaqU (cl u) q)| ≤ 1) : HiggsIF.dPlaq (kk e u) x = 0 := by
  have h0 := dB_closed e u x
  have a1 := hs (x + ev m 0, HiggsIF.d12) (Or.inl rfl)
  have a2 := hs (x, HiggsIF.d12) (Or.inr (Or.inl rfl))
  have a3 := hs (x + ev m 1, HiggsIF.d02) (Or.inr (Or.inr (Or.inl rfl)))
  have a4 := hs (x, HiggsIF.d02) (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have a5 := hs (x + ev m 2, HiggsIF.d01) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  have a6 := hs (x, HiggsIF.d01) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
  have b1 := kk_spec he u (x + ev m 0, HiggsIF.d12)
  have b2 := kk_spec he u (x, HiggsIF.d12)
  have b3 := kk_spec he u (x + ev m 1, HiggsIF.d02)
  have b4 := kk_spec he u (x, HiggsIF.d02)
  have b5 := kk_spec he u (x + ev m 2, HiggsIF.d01)
  have b6 := kk_spec he u (x, HiggsIF.d01)
  have hd : ((HiggsIF.dPlaq (kk e u) x : ℤ) : ℝ) = (kk e u (x + ev m 0, HiggsIF.d12) : ℝ) - kk e u (x, HiggsIF.d12) - ((kk e u (x + ev m 1, HiggsIF.d02) : ℝ) - kk e u (x, HiggsIF.d02)) + ((kk e u (x + ev m 2, HiggsIF.d01) : ℝ) - kk e u (x, HiggsIF.d01)) := by
    unfold HiggsIF.dPlaq; push_cast; rfl
  have h1 : ((HiggsIF.dPlaq (kk e u) x : ℤ) : ℝ) * (2 * Real.pi) = -(Complex.arg (plaqU (cl u) (x + ev m 0, HiggsIF.d12)) - Complex.arg (plaqU (cl u) (x, HiggsIF.d12)) - (Complex.arg (plaqU (cl u) (x + ev m 1, HiggsIF.d02)) - Complex.arg (plaqU (cl u) (x, HiggsIF.d02))) +
      (Complex.arg (plaqU (cl u) (x + ev m 2, HiggsIF.d01)) - Complex.arg (plaqU (cl u) (x, HiggsIF.d01)))) := by
    rw [hd]; linear_combination e * h0 - b1 + b2 + b3 - b4 - b5 + b6
  have h2 : |((HiggsIF.dPlaq (kk e u) x : ℤ) : ℝ) * (2 * Real.pi)| ≤ 6 := by
    rw [h1, abs_le]
    rw [abs_le] at a1 a2 a3 a4 a5 a6
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2, a5.1, a5.2, a6.1, a6.2]
  by_contra h3
  have h4 := ScP.abs_int_ge h3
  rw [abs_mul, abs_of_pos (show (0 : ℝ) < 2 * Real.pi by positivity)] at h2
  nlinarith [Real.pi_gt_three]

theorem curvC_agd {S : Finset (Si m)} {Y Y' : Yy m} (H : FsP.Agd S Y Y') {q : Pl m} (h1 : q.1 ∈ S) (h2 : q.1 + ev m q.2.1.1 ∈ S) (h3 : q.1 + ev m q.2.1.2 ∈ S) (h4 : q.1 + ev m q.2.1.1 + ev m q.2.1.2 ∈ S) (e : ℝ) (k : Pl m → ℤ) :
    curvC e Y.2 k q = curvC e Y'.2 k q := by
  have h5 : q.1 + ev m q.2.1.2 + ev m q.2.1.1 ∈ S := by rw [add_right_comm]; exact h4
  unfold curvC HiggsIF.curv HiggsIF.dBond
  simp only [H.2 (q.1, q.2.1.1) h1 h2, H.2 (q.1, q.2.1.2) h1 h3, H.2 (q.1 + ev m q.2.1.1, q.2.1.2) h2 h4, H.2 (q.1 + ev m q.2.1.2, q.2.1.1) h3 h5]

/-! ## the corners of a 3-cube -/

/-- a corner of the 3-cube at `x`. -/
def cb (x z : Si m) : Prop := ∀ i, z i = x i ∨ z i = x i + 1

omit [NeZero m] in
theorem cb_self (x : Si m) : cb x x := fun _ => Or.inl rfl

omit [NeZero m] in
theorem cb_ev {x z : Si m} (h : cb x z) {ν : Fin 3} (hν : z ν = x ν) : cb x (z + ev m ν) := fun i => by
  rw [Pi.add_apply, ev_apply]
  by_cases hi : i = ν
  · subst hi; right; rw [if_pos rfl, hν]
  · rw [if_neg hi, add_zero]; exact h i

omit [NeZero m] in
theorem ev_off (z : Si m) {μ ν : Fin 3} (h : ν ≠ μ) : (z + ev m μ) ν = z ν := by rw [Pi.add_apply, ev_apply, if_neg h, add_zero]

theorem cb_dT {x z z' : Si m} (h : cb x z) (h' : cb x z') : dT z z' ≤ 1 := dT_le_one _ _ fun i => by
  rcases h i with a | a <;> rcases h' i with b | b <;> rw [a, b] <;> simp

theorem cb_pl {x z : Si m} (h : cb x z) (d : HiggsIF.Dir2) (h1 : z d.1.1 = x d.1.1) (h2 : z d.1.2 = x d.1.2) : ∀ z' ∈ crn (Sum.inr (Sum.inr (z, d)) : EC m), cb x z' := by
  have hn : d.1.2 ≠ d.1.1 := ne_of_gt d.2
  intro z' hz
  rcases mem_insert.1 hz with rfl | hz
  · exact h
  rcases mem_insert.1 hz with rfl | hz
  · exact cb_ev h h1
  rcases mem_insert.1 hz with rfl | hz
  · exact cb_ev h h2
  · rw [mem_singleton.1 hz]
    exact cb_ev (cb_ev h h1) ((ev_off z hn).trans h2)

theorem Face.crn {x : Si m} {q : Pl m} (h : Face x q) : ∀ z ∈ crn (Sum.inr (Sum.inr q) : EC m), cb x z := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact cb_pl (cb_ev (cb_self x) rfl) _ (ev_off x (by decide)) (ev_off x (by decide))
  · exact cb_pl (cb_self x) _ rfl rfl
  · exact cb_pl (cb_ev (cb_self x) rfl) _ (ev_off x (by decide)) (ev_off x (by decide))
  · exact cb_pl (cb_self x) _ rfl rfl
  · exact cb_pl (cb_ev (cb_self x) rfl) _ (ev_off x (by decide)) (ev_off x (by decide))
  · exact cb_pl (cb_self x) _ rfl rfl

end

/-! ## the plaquettes of a component -/

variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {n h : ℕ} {σ : Fam g}

/-- the sites near an element that is violated or has a corner in the older removed set are held. -/
theorem elt_held (hh : h < g.N) (c : Str g.p) (e : EC (side M (h + 1))) (he : ¬ Disjoint (crn e) (RR (g := g) {c} (h + 1)) ∨ toE (n := side M h) e ∈ (c.t h).1) {x : Si (side M (h + 1))} (hx : x ∈ crn e) {z : Si (side M (h + 1))} (hz : dT z x ≤ 1) : z ∈ HO {c} h := by
  have hx' : (g.p h).pav x ∈ ((g.p h).geo (RR {c} (h + 1))).tch (toE (n := side M h) e) := mem_image_of_mem _ (by rw [FsP.ste_toE]; exact hx)
  have h1 : (g.p h).pav x ∈ ((g.p h).geo (RR {c} (h + 1))).dil 1 (((g.p h).geo (RR {c} (h + 1))).AA (c.t h).1) := by
    rcases he with he | he
    · obtain ⟨z, h1, h2⟩ := not_disjoint_iff.1 he
      have hz : (g.p h).pav z ∈ ((g.p h).geo (RR {c} (h + 1))).tch (toE (n := side M h) e) := mem_image_of_mem _ (by rw [FsP.ste_toE]; exact h1)
      have hz0 : (g.p h).pav z ∈ ((g.p h).geo (RR {c} (h + 1))).dil 0 (((g.p h).geo (RR {c} (h + 1))).AA (c.t h).1) := mem_union_left _ (mem_image_of_mem _ h2)
      rcases ((g.p h).geo (RR {c} (h + 1))).tch_nb _ _ hz _ hx' with e1 | e1
      · rw [← e1]; exact ThP.dil_succ_sub _ 0 _ hz0
      · exact ThP.nb_mem_dil _ hz0 e1
    · exact ThP.dil_succ_sub _ 0 _ (ThP.tch_sub_AA _ _ he hx')
  refine (FsP.mem_HO1 c h z).2 (ThP.dil11_sub_rem _ _ _ _ (ThP.dil_le _ (show 2 ≤ 11 by norm_num) _ ?_))
  rcases (g.p h).near z x hz with e1 | e1
  · rw [e1]; exact ThP.dil_succ_sub _ 1 _ h1
  · exact ThP.nb_mem_dil _ h1 ((g.p h).nb_symm _ _ e1)

/-- a plaquette as an element. -/
abbrev plE (q : Pl (5 * side M n)) : EC (side M (n + 1)) := Sum.inr (Sum.inr q)

theorem pfc_iff (c : Str g.p) (q : Pl (5 * side M n)) : q ∈ Pfc n c ↔ ¬ Disjoint (crn (plE q)) (RR (g := g) {c} (n + 1)) ∨ toE (n := side M n) (plE q) ∈ (c.t n).1 :=
  ScP.mem_flt.trans ⟨fun h => h.2.symm, fun h => ⟨mem_univ _, h.symm⟩⟩

theorem pfc_held (hh : n < g.N) (c : Str g.p) {q : Pl (5 * side M n)} (hq : q ∈ Pfc n c) : crn (plE q) ⊆ HO {c} n := fun x hx => elt_held hh c _ ((pfc_iff c q).1 hq) hx (by rw [MiP.dT_self]; exact Nat.zero_le _)

/-- a plaquette whose corners are held by `c` belongs to `c` only. -/
theorem pfc_one (hσ : IsFam g σ) (hh : n < g.N) {c c' : ↥σ} {q : Pl (5 * side M n)} (hq : crn (plE q) ⊆ HO {c.1} n) (hq' : q ∈ Pfc n c'.1) : c = c' := by
  by_contra hn
  have h1 : (q.1 : Si (side M (n + 1))) ∈ crn (plE q) := mem_insert_self _ _
  exact FsP.HO_disj hσ hh c.2 c'.2 (fun e => hn (Subtype.ext e)) (hq h1) (pfc_held hh c'.1 hq' h1)

/-- the integers of a component, and of a family, as integers of all plaquettes. -/
def lC (c : Str g.p) (w : HV n c) (q : Pl (5 * side M n)) : ℤ := if h : q ∈ Pfc n c then w.2 ⟨q, h⟩ else 0
def lE (w : ∀ c : ↥σ, HV n c.1) (q : Pl (5 * side M n)) : ℤ := ∑ c : ↥σ, lC c.1 (w c) q

variable {w : ∀ c : ↥σ, HV n c.1} {y : Yy (side M 0)} {v : ∀ i, Lb (side M i) → ℝ}

theorem lE_held (hσ : IsFam g σ) (hh : n < g.N) (c : ↥σ) {q : Pl (5 * side M n)} (hq : crn (plE q) ⊆ HO {c.1} n) : lE w q = lC c.1 (w c) q :=
  Finset.sum_eq_single c (fun _ _ hn => dif_neg fun h' => hn (pfc_one hσ hh hq h').symm) fun h => absurd (mem_univ _) h

theorem lE_off {q : Pl (5 * side M n)} (hq : ∀ c : ↥σ, q ∉ Pfc n c.1) : lE w q = 0 := sum_eq_zero fun c _ => dif_neg (hq c)

variable (P y v) in
/-- the configuration of the finest level; the integer field that belongs to the integers of the components. -/
def Yt [LamR] (w : ∀ c : ↥σ, HV n c.1) : Yy (5 * side M n) := P.fldV σ (glu n σ w) y v (n + 1)
variable (P y v) in
def mm [LamR] (w : ∀ c : ↥σ, HV n c.1) (q : Pl (5 * side M n)) : ℤ := lE w q - kk P.p.e₀ (Yt P y v w).2 q
variable (P y v) in
/-- its curvature. -/
def Fm [LamR] (w : ∀ c : ↥σ, HV n c.1) : Pl (5 * side M n) → ℝ := curvC P.p.e₀ (Yt P y v w).2 (mm P y v w)
variable (P y v) in
/-- the principal curvature. -/
def fp [LamR] (w : ∀ c : ↥σ, HV n c.1) (q : Pl (5 * side M n)) : ℝ := Complex.arg (plaqU (cl (Yt P y v w).2) q) / P.p.e₀

theorem Fm_eq [LamR] (he : 0 < P.p.e₀) (q : Pl (5 * side M n)) : Fm P y v w q = fp P y v w q + 2 * Real.pi / P.p.e₀ * (lE w q : ℝ) := curvC_kk he _ (lE w) q

/-- the principal curvature at a held plaquette is that of the component. -/
theorem fp_held [LamR] (hσ : IsFam g σ) (hh : n < g.N) (c : ↥σ) {q : Pl (5 * side M n)} (hq : crn (plE q) ⊆ HO {c.1} n) : fp P y v w q = P.fpr n c.1 y (w c) q := by
  have H := FsP.fld_HO (P := P) (n := n) (w := w) (y := y) (v := v) hσ hh c
  have h1 : (q.1 : Si (side M (n + 1))) ∈ HO {c.1} n := hq (mem_insert_self _ _)
  have h2 := hq (mem_insert_of_mem (mem_insert_self _ _))
  have h3 := hq (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))
  have h4 := hq (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))))
  have h5 : plaqU (cl (m := side M (n + 1)) (P.fldV σ (glu n σ w) y v (n + 1)).2) q = plaqU (cl (m := side M (n + 1)) (P.fldC n c.1 y (w c) (n + 1)).2) q := FsP.plaqU_agd H (q := q) h1 h2 h3 h4
  exact congrArg (fun z : ℂ => Complex.arg z / P.p.e₀) h5

/-- the true curvature at a held plaquette is that of the component. -/
theorem Fm_held [LamR] (hσ : IsFam g σ) (hh : n < g.N) (he : 0 < P.p.e₀) (c : ↥σ) {q : Pl (5 * side M n)} (hq : crn (plE q) ⊆ HO {c.1} n) : Fm P y v w q = P.ftr n c.1 y (w c) q := by
  rw [Fm_eq he, fp_held hσ hh c hq, lE_held hσ hh c hq]
  unfold RPar.ftr lC
  congr 2
  split_ifs
  · rfl
  · exact Int.cast_zero

/-- the integer field at a held plaquette is that of the component. -/
theorem mm_held [LamR] (hσ : IsFam g σ) (hh : n < g.N) (he : 0 < P.p.e₀) (c : ↥σ) {q : Pl (5 * side M n)} (hq : crn (plE q) ⊆ HO {c.1} n) : P.mfd n c.1 y (w c) q = mm P y v w q := by
  have H := FsP.fld_HO (P := P) (n := n) (w := w) (y := y) (v := v) hσ hh c
  have h1 : (q.1 : Si (side M (n + 1))) ∈ HO {c.1} n := hq (mem_insert_self _ _)
  have h2 := hq (mem_insert_of_mem (mem_insert_self _ _))
  have h3 := hq (mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _)))
  have h4 := hq (mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))))
  have h6 : curvC (n := 5 * side M n) P.p.e₀ (P.fldC n c.1 y (w c) (n + 1)).2 (fun _ => 0) q = curvC P.p.e₀ (Yt P y v w).2 (fun _ => 0) q := (curvC_agd (m := side M (n + 1)) H (q := q) h1 h2 h3 h4 _ _).symm
  unfold RPar.mfd
  rw [← Fm_held (v := v) hσ hh he c hq, h6]
  have h7 : (Fm P y v w q - curvC P.p.e₀ (Yt P y v w).2 (fun _ => 0) q) * P.p.e₀ / (2 * Real.pi) = (mm P y v w q : ℝ) := by
    unfold Fm
    rw [curvC_zero]
    have := Real.pi_pos
    field_simp
    ring
  rw [h7, round_intCast]

/-- **the integer field is closed at a 3-cube with a face in the plaquettes of `c`** if and only if that of the component is. -/
theorem dPl_held [LamR] (hσ : IsFam g σ) (hh : n < g.N) (he : 0 < P.p.e₀) (c : ↥σ) {x : Si (5 * side M n)} (hx : hasF (Pfc n c.1) x) : HiggsIF.dPlaq (P.mfd n c.1 y (w c)) x = HiggsIF.dPlaq (mm P y v w) x := by
  obtain ⟨q, hq, h1⟩ := hx
  have h2 : cb x q.1 := by
    rcases h1 with h1 | ⟨ν, _, _, h1⟩
    · rw [h1]; exact cb_self x
    · rw [h1]; exact cb_ev (cb_self x) rfl
  refine dPl_congr fun q' hq' => mm_held hσ hh he c fun z hz => ?_
  exact elt_held hh c.1 (plE q) ((pfc_iff c.1 q).1 hq) (mem_insert_self _ _) (cb_dT (hq'.crn z hz) h2)

end TsP

end

end PaperLean

/-! ## Part C: the factor of the structure of the first step; the integer field is closed -/

open Finset MeasureTheory
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

namespace TsP

open NewLeanP5 (dT)

/-! ## what a factor that is not 0 implies -/

section
variable {E Q : Type} [Fintype E] [LinearOrder E] [Fintype Q]

theorem Theta_ne (G : Geo E Q) (x : Geo.Num E Q) (t : Finset E × Finset E × Finset Q) (h0 : G.Theta x t ≠ 0) (hw : ∀ V q, 0 ≤ x.s V q ∧ x.s V q ≤ x.w V q) :
    (∀ e ∈ G.EE \ (t.1 ∪ G.Far t.1), x.chi e ≠ 0) ∧ ∀ q, q ∉ G.dil 2 (G.AA t.1) → x.w t.1 q ≠ 0 := by
  unfold Geo.Theta at h0
  have a1 := left_ne_zero_of_mul h0
  have a7 := right_ne_zero_of_mul a1
  have a2 := left_ne_zero_of_mul a1
  have a6 := right_ne_zero_of_mul a2
  have a3 := left_ne_zero_of_mul a2
  have a5 := right_ne_zero_of_mul a3
  have a4 := left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul a3))
  have a8 := right_ne_zero_of_mul a4
  refine ⟨fun e he => prod_ne_zero_iff.1 a8 e he, fun q hq hz => ?_⟩
  have hs : x.s t.1 q = 0 := le_antisymm ((hw t.1 q).2.trans hz.le) (hw t.1 q).1
  by_cases h1 : q ∈ G.tst t.1 t.2.1 t.2.2
  · by_cases h2 : q ∈ t.2.2
    · exact prod_ne_zero_iff.1 a7 q h2 (by rw [hz, hs, sub_zero])
    · exact prod_ne_zero_iff.1 a6 q (mem_sdiff.2 ⟨h1, h2⟩) hs
  · exact prod_ne_zero_iff.1 a5 q (mem_sdiff.2 ⟨mem_sdiff.2 ⟨mem_univ _, hq⟩, h1⟩) hz

end

variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {n : ℕ} {σ : Fam g}

/-! ## the parts of the factor of a component -/

section parts
variable (P n) (c : Str g.p) (y : Yy (side M 0)) (w : HV n c)

/-- the energies of a component. -/
def e2 [LamR] : ℝ := let Y := P.fldC n c y w (n + 1)
  let R := RR (g := g) {c}
  Real.exp (-∑ q ∈ R (n + 1), (1 / 2 * ∑ μ : Fin 3, ‖covD (cl (m := side M (n + 1)) Y.2) Y.1 (q, μ)‖ ^ 2 + lamR * P.p.e₀ ^ 2 * (‖Y.1 q‖ ^ 2 - (P.p.x₀ / P.p.e₀) ^ 2) ^ 2 +
        1 / 2 * ∑ r ∈ univ.filter (fun r : Pl (5 * side M n) => r.1 = q), P.ftr n c y w r ^ 2 + P.μ₀ * (P.p.e₀ ^ 2 * ‖Y.1 q‖ ^ 2 - P.p.x₀ ^ 2))
      - 1 / 2 * ∑ q ∈ (Pfc n c).filter (fun q => (q.1 : Si (side M (n + 1))) ∉ R (n + 1)), (P.ftr n c y w q ^ 2 - P.fpr n c y w q ^ 2))
/-- closedness. -/
def k3 [LamR] : ℝ := if ∀ x : Si (5 * side M n), hasF (Pfc n c) x → HiggsIF.dPlaq (P.mfd n c y w) x = 0 then 1 else 0
def chC [LamR] : El (side M n) → ℝ := fun e => match e with
        | Sum.inr (Sum.inr (Sum.inr q)) => if |P.ftr n c y w q| ≤ P.pk (n + 1) then 1 else 0
        | e => P.chiS n (P.fldC n c y w (n + 1)) (P.fldC n c y w n).1 e
def wC [LamR] : Finset (El (side M n)) → ℝ := fun V => if ∀ q ∈ Pfc n c, (Sum.inr (Sum.inr (Sum.inr q)) : El (side M n)) ∈ ((g.p n).geo (RR (g := g) {c} (n + 1))).EE → (Sum.inr (Sum.inr (Sum.inr q)) : El (side M n)) ∉ V → P.ftr n c y w q = P.fpr n c y w q then 1 else 0
/-- the factor of the structure. -/
def thC [LamR] (K : ℝ) : ℝ := ((g.p n).geo (RR (g := g) {c} (n + 1))).Theta (P.numC n c y w K n (chC P n c y w) (wC P n c y w)) (c.t n)

theorem zC_eq [LamR] (K : ℝ) (X : Fin 2 → (Pl (5 * side M n) → ℝ) → ℂ) : P.zC n c y w K X = (∏ i ∈ c.mks, X i (P.ftr n c y w)) * ((e2 P n c y w * k3 P n c y w * thC P n c y w K : ℝ) : ℂ) := by
  unfold RPar.zC e2 k3 thC
  dsimp only
  congr 3
  congr 1
  split_ifs <;> simp

end parts


variable {w : ∀ c : ↥σ, HV n c.1} {y : Yy (side M 0)} {v : ∀ i, Lb (side M i) → ℝ}

/-- the element of a plaquette. -/
abbrev plL (q : Pl (5 * side M n)) : El (side M n) := Sum.inr (Sum.inr (Sum.inr q))

/-- a plaquette outside the older removed set that is not violated has no free integer. -/
theorem pfc_not (hσ : IsFam g σ) (hh : n < g.N) {q : Pl (5 * side M n)} (h1 : plL q ∈ ((g.p n).geo (RR σ (n + 1))).EE) (h2 : plL q ∉ ((Str.joinF σ).t n).1) (c : ↥σ) : q ∉ Pfc n c.1 := by
  intro hq
  rcases (pfc_iff c.1 q).1 hq with h3 | h3
  · obtain ⟨x, a1, a2⟩ := not_disjoint_iff.1 h3
    refine disjoint_left.1 ((ScP.mem_EE _ _).1 h1) a1 ?_
    rw [GeP.RR_union hσ (Nat.succ_le_of_lt hh)]; exact mem_biUnion.2 ⟨c.1, c.2, a2⟩
  · exact h2 (mem_biUnion.2 ⟨c.1, c.2, h3⟩)

variable (P y v) in
/-- the cutoffs and the last factor of the first step for the integer field `mm`. -/
def wZ [LamR] (w : ∀ c : ↥σ, HV n c.1) : Finset (El (side M n)) → ℝ :=
  fun V => if ∀ q : Pl (5 * side M n), (Sum.inr (Sum.inr (Sum.inr q)) : El (side M n)) ∈ ((g.p n).geo (RR σ (n + 1))).EE → (Sum.inr (Sum.inr (Sum.inr q)) : El (side M n)) ∉ V → P.lz n (Yt P y v w) (mm P y v w) q then 1 else 0

variable (P y v) in
/-- the factor of the joint structure of the first step for the integer field `mm`. -/
def ThZ [LamR] (K : ℝ) (w : ∀ c : ↥σ, HV n c.1) : ℝ :=
  ((g.p n).geo (RR σ (n + 1))).Theta (P.numS K n (P.chiZ n (P.fldV σ (glu n σ w) y v (n + 1)) (mm P y v w) (P.fldV σ (glu n σ w) y v n).1) (P.fldV σ (glu n σ w) y v (n + 1)) (P.fldV σ (glu n σ w) y v n) (wZ P y v w)) ((Str.joinF σ).t n)

/-- **the factor of the joint structure of the first step.** -/
theorem ThZ_eq [LamR] (hσ : IsFam g σ) (hh : n < g.N) (he : 0 < P.p.e₀) (hR : FsP.Rd P n) (hp : ∀ h, h < g.N → PavM (g.p h) (P.rh (h + 1))) (hs : ∀ i, i + 1 < g.N → P.s (i + 1) ≤ P.rh (i + 1)) (K : ℝ) :
    ThZ P y v K w = (∏ c : ↥σ, thC P n c.1 y (w c) K) * P.wnS K n (HO σ n) (P.fldV σ (glu n σ w) y v (n + 1)) (P.fldV σ (glu n σ w) y v n) := by
  refine FsP.Theta_step (P := P) (n := n) (w := w) (y := y) (v := v) hσ hh hR hp hs K (chic := fun c => chC P n c.1 y (w c)) (Wc := fun c => wC P n c.1 y (w c)) (fun c e h1 => ?_) ?_
  · have h2 : P.chiS n (P.fldV σ (glu n σ w) y v (n + 1)) (P.fldV σ (glu n σ w) y v n).1 e = P.chiS n (P.fldC n c.1 y (w c) (n + 1)) (P.fldC n c.1 y (w c) n).1 e :=
      FsP.chiS_agd (FsP.fld_HO hσ hh c) (by rw [← UnR.RR_lt _ hh]; exact FsP.fld_RR hσ c n hh.le) h1
    rcases e with x | y₁ | b | q
    · exact h2
    · exact h2
    · exact h2
    · have h3 : Fm P y v w q = P.ftr n c.1 y (w c) q := Fm_held hσ hh he c h1
      show (if |Fm P y v w q| ≤ P.pk (n + 1) then (1 : ℝ) else 0) = if |P.ftr n c.1 y (w c) q| ≤ P.pk (n + 1) then 1 else 0
      rw [h3]
  · have a1 : wZ P y v w ((Str.joinF σ).t n).1 = 1 := by
      refine if_pos fun q h1 h2 => ?_
      have h3 : Fm P y v w q = fp P y v w q := by rw [Fm_eq he, lE_off (pfc_not hσ hh h1 h2), Int.cast_zero, mul_zero, add_zero]
      exact h3
    refine a1.trans (Eq.symm (prod_eq_one fun c _ => if_pos fun q hq h1 h2 => ?_))
    exfalso
    rcases (pfc_iff c.1 q).1 hq with h3 | h3
    · exact h3 ((ScP.mem_EE _ _).1 h1)
    · exact h2 h3

/-- the numbers for the small angles of the first step. -/
structure Sml [LamR] (P : RPar g) (n : ℕ) (K Ct : ℝ) : Prop where
  K1 : 1 ≤ K
  pk0 : 0 ≤ P.pk (n + 1)
  he : 0 < P.p.e₀
  hee : P.p.eh (n + 1) = P.p.e₀
  s2 : 2 ≤ P.s n
  sd : 4 * P.s n + 4 ≤ side M n
  tc : ∀ (y : Yy (side M n)) b, |P.p.tc n (P.s n) P.c₇ y b| ≤ Ct
  C0 : 0 ≤ Ct
  t1 : Ct + P.p.eh (n + 1) * (K ^ 2 * P.pk (n + 1)) ≤ 1 / 50
  t2 : 4 * P.c₇ + 24 * (Ct + P.p.eh (n + 1) * (K ^ 2 * P.pk (n + 1))) ≤ 1
  t3 : P.p.e₀ * P.pk (n + 1) ≤ 1

/-- **small principal angles**: where the factor of the joint structure is not 0 the principal angle of every plaquette without a free integer is at most 1. -/
theorem arg_small [LamR] (hσ : IsFam g σ) (hh : n < g.N) {K Ct : ℝ} (S : Sml P n K Ct) (h0 : ThZ P y v K w ≠ 0) (q : Pl (5 * side M n)) (hq : ∀ c : ↥σ, q ∉ Pfc n c.1) : |Complex.arg (plaqU (cl (Yt P y v w).2) q)| ≤ 1 := by
  have he0 : 0 ≤ P.p.eh (n + 1) := by rw [S.hee]; exact S.he.le
  obtain ⟨t1, t2⟩ := Theta_ne _ _ _ h0 fun V q' => ⟨(ScP.num_ws S.K1 S.pk0 he0 _ _ _ _ V q').1, (ScP.num_ws S.K1 S.pk0 he0 _ _ _ _ V q').2.1⟩
  have hE : plL q ∈ ((g.p n).geo (RR σ (n + 1))).EE := by
    refine (ScP.mem_EE _ _).2 (disjoint_left.2 fun x a1 a2 => ?_)
    rw [GeP.RR_union hσ (Nat.succ_le_of_lt hh)] at a2
    obtain ⟨c, hc, a3⟩ := mem_biUnion.1 a2
    exact hq ⟨c, hc⟩ ((pfc_iff c q).2 (Or.inl (not_disjoint_iff.2 ⟨x, a1, a3⟩)))
  have hV : plL q ∉ ((Str.joinF σ).t n).1 := fun h1 => by
    obtain ⟨c, hc, a3⟩ := mem_biUnion.1 h1
    exact hq ⟨c, hc⟩ ((pfc_iff c q).2 (Or.inr a3))
  by_cases hF : plL q ∈ ((g.p n).geo (RR σ (n + 1))).Far ((Str.joinF σ).t n).1
  · have h1 := ((ThP.mem_far _ _ _).1 hF).2
    refine le_trans ?_ S.t2
    refine plaq_win (P := P) (n := n) S.s2 S.sd σ (glu n σ w) (P.fldV σ (glu n σ w) y v n) (v n) q (T := K ^ 2 * P.pk (n + 1)) (S.tc _) (add_nonneg S.C0 (mul_nonneg he0 (mul_nonneg (sq_nonneg _) S.pk0))) S.t1 fun x hx => ?_
    obtain ⟨z, hz, hxz⟩ := hx
    have h2 : (g.p n).pav x ∈ ((g.p n).geo (RR σ (n + 1))).tch (plL q) := by rw [(g.p n).blk x z hxz]; exact mem_image_of_mem _ hz
    have h3 := t2 ((g.p n).pav x) fun h4 => disjoint_left.1 h1 h2 (ThP.dil_le _ (by norm_num) _ h4)
    exact prod_ne_zero_iff.1 h3 x (ScP.mem_flt.2 ⟨mem_univ _, rfl⟩)
  · have h1 := t1 (plL q) (mem_sdiff.2 ⟨hE, by rw [mem_union, not_or]; exact ⟨hV, hF⟩⟩)
    have h2 : |curvC P.p.e₀ (Yt P y v w).2 (mm P y v w) q| ≤ P.pk (n + 1) := by
      by_contra h3; exact h1 (if_neg h3)
    have h3 := (ScP.prin_le S.he (Yt P y v w).2 (mm P y v w) q).trans h2
    rw [div_le_iff₀ S.he, mul_comm (P.pk (n + 1)) P.p.e₀] at h3
    exact h3.trans S.t3

/-- **the integer field is closed** if the integers of the components are closed at their 3-cubes and the factors are not 0. -/
theorem mm_closed [LamR] (hσ : IsFam g σ) (hh : n < g.N) {K Ct : ℝ} (S : Sml P n K Ct) (h0 : ThZ P y v K w ≠ 0) (hk : ∀ c : ↥σ, k3 P n c.1 y (w c) ≠ 0) : HiggsIF.IsClosedForm (mm P y v w) := by
  intro x
  by_cases h1 : ∃ c : ↥σ, hasF (Pfc n c.1) x
  · obtain ⟨c, hc⟩ := h1
    rw [← dPl_held hσ hh S.he c hc]
    by_contra h2
    exact hk c (if_neg fun h3 => h2 (h3 x hc))
  · have h2 : ∀ q, Face x q → ∀ c : ↥σ, q ∉ Pfc n c.1 := fun q hq c hc => h1 ⟨c, hq.hasF hc⟩
    have h3 := kk_closed S.he (Yt P y v w).2 x fun q hq => arg_small hσ hh S h0 q (h2 q hq)
    have h4 : HiggsIF.dPlaq (mm P y v w) x = HiggsIF.dPlaq (-kk P.p.e₀ (Yt P y v w).2) x := dPl_congr fun q hq => by
      show lE w q - _ = -_
      rw [lE_off (h2 q hq), zero_sub]
    rw [h4]
    unfold HiggsIF.dPlaq at h3 ⊢
    simp only [Pi.neg_apply]
    linear_combination -h3

/-- if the integer field is closed the integers of the components are. -/
theorem k3_one [LamR] (hσ : IsFam g σ) (hh : n < g.N) (he : 0 < P.p.e₀) (h : HiggsIF.IsClosedForm (mm P y v w)) (c : ↥σ) : k3 P n c.1 y (w c) = 1 :=
  if_pos fun x hx => (dPl_held hσ hh he c hx).trans (h x)

end TsP

end

end PaperLean

/-! ## Part D: the weight and the observables -/

open Finset MeasureTheory
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

namespace TsP

open NewLeanP5 (dT)

/-- a sum over a set that is the disjoint union of a finite family. -/
theorem sum_fam {α ι : Type} (S : Finset ι) {A : Finset α} {a : ι → Finset α} (h : ∀ e, e ∈ A ↔ ∃ c ∈ S, e ∈ a c) (hd : ∀ c ∈ S, ∀ c' ∈ S, c ≠ c' → ∀ e ∈ a c, e ∉ a c')
    {f : α → ℝ} {fc : ι → α → ℝ} (hf : ∀ c ∈ S, ∀ e ∈ a c, f e = fc c e) : ∑ e ∈ A, f e = ∑ c ∈ S, ∑ e ∈ a c, fc c e := by
  have e1 : A = S.biUnion a := by ext e; rw [h, mem_biUnion]
  rw [e1, sum_biUnion fun c hc c' hc' hn => disjoint_left.2 (hd c hc c' hc' hn)]
  exact sum_congr rfl fun c hc => sum_congr rfl fun e he => hf c hc e he

/-- a filter does not depend on the choice of the decision procedure. -/
theorem flt_ext {α : Type} {s : Finset α} {p : α → Prop} {i j : DecidablePred p} : @Finset.filter α p i s = @Finset.filter α p j s := Finset.ext fun _ => ScP.mem_flt.trans ScP.mem_flt.symm

section
variable {m : ℕ} [NeZero m]

/-- the energy at a site, with the curvature `F` and the counterterm: `e = e₀`, `r = x₀/e₀`. -/
def Sx [LamR] (e x₀ μ₀ : ℝ) (Y : Yy m) (F : Pl m → ℝ) (x : Si m) : ℝ :=
  1 / 2 * ∑ μ : Fin 3, ‖covD (cl Y.2) Y.1 (x, μ)‖ ^ 2 + lamR * e ^ 2 * (‖Y.1 x‖ ^ 2 - (x₀ / e) ^ 2) ^ 2 + 1 / 2 * ∑ r ∈ univ.filter (fun r : Pl m => r.1 = x), F r ^ 2 + μ₀ * (e ^ 2 * ‖Y.1 x‖ ^ 2 - x₀ ^ 2)

/-- the weight of the model is a constant times the exponential of minus the energies of the sites. -/
theorem wgt_sum [LamR] (e x₀ μ₀ : ℝ) (Y : Yy m) (F : Pl m → ℝ) : wgt0 (lamR * e ^ 2) (x₀ / e) (2 * μ₀ * e ^ 2) Y F = Real.exp (-μ₀ * x₀ ^ 2 * Fintype.card (Si m)) * Real.exp (-∑ x, Sx e x₀ μ₀ Y F x) := by
  rw [← Real.exp_add]
  unfold wgt0 act0 Sx
  congr 1
  have h1 : ∑ b : Bo m, ‖covD (cl Y.2) Y.1 b‖ ^ 2 = ∑ x : Si m, ∑ μ : Fin 3, ‖covD (cl Y.2) Y.1 (x, μ)‖ ^ 2 := Fintype.sum_prod_type _
  have h2 : ∑ p : Pl m, F p ^ 2 = ∑ x : Si m, ∑ r ∈ univ.filter (fun r : Pl m => r.1 = x), F r ^ 2 := (sum_fiberwise univ (fun r : Pl m => r.1) fun r => F r ^ 2).symm
  rw [h1, h2]
  simp only [sum_add_distrib, ← mul_sum, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
  ring

end

variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {n : ℕ} {σ : Fam g}
variable {w : ∀ c : ↥σ, HV n c.1} {y : Yy (side M 0)} {v : ∀ i, Lb (side M i) → ℝ}

/-- the removed finest sites, as sites of the lattice `5 * side M n`. -/
def RT (n : ℕ) (σ : Fam g) : Finset (Si (5 * side M n)) := RR σ (n + 1)

theorem Sx_top [LamR] (x : Si (side M (n + 1))) : Sx P.p.e₀ P.p.x₀ P.μ₀ (Yt P y v w) (fp P y v w) x =
    (P.topF (n + 1)).mS σ (P.fldV σ (glu n σ w) y v (n + 1)) (glu n σ w) x + (P.topF (n + 1)).WS σ (P.fldV σ (glu n σ w) y v (n + 1)) (glu n σ w) x := by
  unfold Sx
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl (congrArg _ (sum_congr flt_ext fun r _ => rfl))) rfl

/-- the plaquettes of a component with base outside its boxes. -/
def PB (n : ℕ) (c : Str g.p) : Finset (Pl (5 * side M n)) := (Pfc n c).filter fun q => (q.1 : Si (side M (n + 1))) ∉ RR (g := g) {c} (n + 1)
theorem mem_PB {c : Str g.p} {q : Pl (5 * side M n)} : q ∈ PB n c ↔ q ∈ Pfc n c ∧ (q.1 : Si (side M (n + 1))) ∉ RR (g := g) {c} (n + 1) := ScP.mem_flt

theorem e2_eq [LamR] (c : Str g.p) (w : HV n c) : e2 P n c y w = Real.exp (-∑ x ∈ RR {c} (n + 1), Sx (m := 5 * side M n) P.p.e₀ P.p.x₀ P.μ₀ (P.fldC n c y w (n + 1)) (P.ftr n c y w) x -
    1 / 2 * ∑ q ∈ PB n c, (P.ftr n c y w q ^ 2 - P.fpr n c y w q ^ 2)) := by
  unfold e2 Sx
  refine congrArg Real.exp (congrArg₂ (· - ·) (congrArg Neg.neg (sum_congr rfl fun q _ => ?_)) (congrArg _ (sum_congr flt_ext fun r _ => rfl)))
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl (congrArg _ (sum_congr flt_ext fun r _ => rfl))) rfl

/-- a plaquette with a corner in the box of `c` is a plaquette of `c`. -/
theorem pfc_box (c : Str g.p) {q : Pl (5 * side M n)} {x : Si (side M (n + 1))} (hx : x ∈ RR {c} (n + 1)) (h : x ∈ crn (plE q)) : q ∈ Pfc n c := (pfc_iff c q).2 (Or.inl (not_disjoint_iff.2 ⟨x, h, hx⟩))

/-- the energy at a removed finest site is that of the component. -/
theorem Sx_held [LamR] (hσ : IsFam g σ) (hh : n < g.N) (he : 0 < P.p.e₀) (c : ↥σ) {x : Si (side M (n + 1))} (hx : x ∈ RR {c.1} (n + 1)) :
    Sx P.p.e₀ P.p.x₀ P.μ₀ (Yt P y v w) (Fm P y v w) x = Sx (m := 5 * side M n) P.p.e₀ P.p.x₀ P.μ₀ (P.fldC n c.1 y (w c) (n + 1)) (P.ftr n c.1 y (w c)) x := by
  have H := FsP.fld_HO (P := P) (n := n) (w := w) (y := y) (v := v) hσ hh c
  have h1 : x ∈ HO {c.1} n := UnR.RR_sub_HO _ n hx
  have h2 : ∀ μ, (x + ev _ μ : Si (side M (n + 1))) ∈ HO {c.1} n := fun μ =>
    elt_held hh c.1 (Sum.inl x) (Or.inl (not_disjoint_iff.2 ⟨x, mem_singleton_self x, hx⟩)) (mem_singleton_self x) (by rw [MiP.dT_comm]; exact MiP.dT_ev1 x μ)
  have e1 : (Yt P y v w).1 x = (P.fldC n c.1 y (w c) (n + 1)).1 x := H.1 x h1
  have e2 : ∀ μ, covD (cl (Yt P y v w).2) (Yt P y v w).1 (x, μ) = covD (cl (m := side M (n + 1)) (P.fldC n c.1 y (w c) (n + 1)).2) (P.fldC n c.1 y (w c) (n + 1)).1 (x, μ) := fun μ => by
    have a1 : (Yt P y v w).1 (x + ev _ μ) = (P.fldC n c.1 y (w c) (n + 1)).1 (x + ev _ μ) := H.1 _ (h2 μ)
    have a2 : (Yt P y v w).2 (x, μ) = (P.fldC n c.1 y (w c) (n + 1)).2 (x, μ) := H.2 (x, μ) h1 (h2 μ)
    unfold covD cl
    exact congrArg₂ (· - ·) (congrArg₂ (· * ·) (congrArg (fun z : Circle => (z : ℂ)) a2) a1) e1
  have e3 : ∀ r : Pl (5 * side M n), r.1 = x → Fm P y v w r ^ 2 = P.ftr n c.1 y (w c) r ^ 2 := fun r hr' => by
    have h3 : (x : Si (side M (n + 1))) ∈ crn (plE r) := by rw [← hr']; exact mem_insert_self _ _
    rw [Fm_held hσ hh he c (pfc_held hh c.1 (pfc_box c.1 hx h3))]
  unfold Sx
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg _ (sum_congr rfl fun μ _ => by rw [e2 μ]; rfl)) (by rw [e1])) (congrArg _ (sum_congr flt_ext fun r hr => e3 r (ScP.mem_flt.1 hr).2))) (by rw [e1])

/-- the base of a plaquette of `c` lies in the boxes of the family if and only if it lies in those of `c`. -/
theorem base_iff (hσ : IsFam g σ) (hh : n < g.N) (c : ↥σ) {q : Pl (5 * side M n)} (hq : q ∈ Pfc n c.1) : (q.1 : Si (side M (n + 1))) ∈ RR σ (n + 1) ↔ (q.1 : Si (side M (n + 1))) ∈ RR (g := g) {c.1} (n + 1) := by
  rw [GeP.RR_union hσ (Nat.succ_le_of_lt hh)]
  constructor
  · intro h
    obtain ⟨c', hc', h1⟩ := mem_biUnion.1 h
    have h2 : c = ⟨c', hc'⟩ := pfc_one hσ hh (pfc_held hh c.1 hq) (pfc_box c' h1 (mem_insert_self _ _))
    rw [h2]; exact h1
  · intro h; exact mem_biUnion.2 ⟨c.1, c.2, h⟩

/-- **the energies**: those of the live part with the principal curvature, and those of the components. -/
theorem energy [LamR] (hσ : IsFam g σ) (hh : n < g.N) (he : 0 < P.p.e₀) :
    ∑ x, Sx P.p.e₀ P.p.x₀ P.μ₀ (Yt P y v w) (Fm P y v w) x = ∑ x ∈ univ \ RT n σ, Sx (m := 5 * side M n) P.p.e₀ P.p.x₀ P.μ₀ (Yt P y v w) (fp P y v w) x +
      ∑ c : ↥σ, (∑ x ∈ RR {c.1} (n + 1), Sx (m := 5 * side M n) P.p.e₀ P.p.x₀ P.μ₀ (P.fldC n c.1 y (w c) (n + 1)) (P.ftr n c.1 y (w c)) x +
        1 / 2 * ∑ q ∈ PB n c.1, (P.ftr n c.1 y (w c) q ^ 2 - P.fpr n c.1 y (w c) q ^ 2)) := by
  have h1 : ∑ x, Sx P.p.e₀ P.p.x₀ P.μ₀ (Yt P y v w) (Fm P y v w) x = ∑ x ∈ univ \ RT n σ, Sx P.p.e₀ P.p.x₀ P.μ₀ (Yt P y v w) (Fm P y v w) x + ∑ x ∈ RT n σ, Sx P.p.e₀ P.p.x₀ P.μ₀ (Yt P y v w) (Fm P y v w) x :=
    (sum_sdiff (subset_univ (RT n σ))).symm
  have h2 : ∑ x ∈ RT n σ, Sx P.p.e₀ P.p.x₀ P.μ₀ (Yt P y v w) (Fm P y v w) x = ∑ c : ↥σ, ∑ x ∈ RR {c.1} (n + 1), Sx (m := 5 * side M n) P.p.e₀ P.p.x₀ P.μ₀ (P.fldC n c.1 y (w c) (n + 1)) (P.ftr n c.1 y (w c)) x := by
    refine sum_fam (univ : Finset ↥σ) (fun x => ?_) (fun c _ c' _ hn x a1 a2 => ?_) fun c _ x hx => Sx_held hσ hh he c hx
    · show x ∈ RR σ (n + 1) ↔ _
      rw [GeP.RR_union hσ (Nat.succ_le_of_lt hh)]; exact FsP.sub_fam
    · exact FsP.HO_disj hσ hh c.2 c'.2 (fun e => hn (Subtype.ext e)) (UnR.RR_sub_HO _ n a1) (UnR.RR_sub_HO _ n a2)
  have h3 : ∀ x : Si (5 * side M n), Sx P.p.e₀ P.p.x₀ P.μ₀ (Yt P y v w) (Fm P y v w) x = Sx P.p.e₀ P.p.x₀ P.μ₀ (Yt P y v w) (fp P y v w) x + 1 / 2 * ∑ r ∈ univ.filter (fun r : Pl (5 * side M n) => r.1 = x), (Fm P y v w r ^ 2 - fp P y v w r ^ 2) := fun x => by
    unfold Sx; rw [sum_sub_distrib]; ring
  have h4 : ∑ x ∈ univ \ RT n σ, ∑ r ∈ univ.filter (fun r : Pl (5 * side M n) => r.1 = x), (Fm P y v w r ^ 2 - fp P y v w r ^ 2) =
      ∑ c : ↥σ, ∑ q ∈ PB n c.1, (P.ftr n c.1 y (w c) q ^ 2 - P.fpr n c.1 y (w c) q ^ 2) := by
    let D : Finset (Pl (5 * side M n)) := univ.filter fun r => r.1 ∉ RT n σ
    have b1 : ∑ x ∈ univ \ RT n σ, ∑ r ∈ univ.filter (fun r : Pl (5 * side M n) => r.1 = x), (Fm P y v w r ^ 2 - fp P y v w r ^ 2) = ∑ r ∈ D, (Fm P y v w r ^ 2 - fp P y v w r ^ 2) := by
      rw [← sum_fiberwise_of_maps_to (g := fun r : Pl (5 * side M n) => r.1) (t := univ \ RT n σ) (s := D) (fun r hr => mem_sdiff.2 ⟨mem_univ _, (ScP.mem_flt.1 hr).2⟩)]
      refine sum_congr rfl fun x hx => sum_congr ?_ fun _ _ => rfl
      ext r
      refine ScP.mem_flt.trans (Iff.trans ?_ ScP.mem_flt.symm)
      exact ⟨fun a => ⟨ScP.mem_flt.2 ⟨mem_univ _, by rw [a.2]; exact (mem_sdiff.1 hx).2⟩, a.2⟩, fun a => ⟨mem_univ _, a.2⟩⟩
    have b2 : ∑ r ∈ D, (Fm P y v w r ^ 2 - fp P y v w r ^ 2) = ∑ r ∈ D.filter (fun r => ∃ c : ↥σ, r ∈ Pfc n c.1), (Fm P y v w r ^ 2 - fp P y v w r ^ 2) := by
      refine (sum_subset (filter_subset _ _) fun r a1 a2 => ?_).symm
      have a3 : ∀ c : ↥σ, r ∉ Pfc n c.1 := fun c hc => a2 (ScP.mem_flt.2 ⟨a1, c, hc⟩)
      rw [Fm_eq he, lE_off a3, Int.cast_zero, mul_zero, add_zero, sub_self]
    rw [b1, b2]
    have c1 : ∀ r, r ∈ D.filter (fun r => ∃ c : ↥σ, r ∈ Pfc n c.1) ↔ ∃ c ∈ (univ : Finset ↥σ), r ∈ PB n c.1 := fun r => by
      constructor
      · intro a1
        obtain ⟨a2, c, a3⟩ := ScP.mem_flt.1 a1
        exact ⟨c, mem_univ _, mem_PB.2 ⟨a3, fun a4 => (ScP.mem_flt.1 a2).2 ((base_iff hσ hh c a3).2 a4)⟩⟩
      · rintro ⟨c, _, a1⟩
        obtain ⟨a2, a3⟩ := mem_PB.1 a1
        exact ScP.mem_flt.2 ⟨ScP.mem_flt.2 ⟨mem_univ _, fun a4 => a3 ((base_iff hσ hh c a2).1 a4)⟩, c, a2⟩
    have c2 : ∀ c ∈ (univ : Finset ↥σ), ∀ c' ∈ (univ : Finset ↥σ), c ≠ c' → ∀ r ∈ PB n c.1, r ∉ PB n c'.1 := fun c _ c' _ hn r a1 a2 => hn (pfc_one hσ hh (pfc_held hh c.1 (mem_PB.1 a1).1) (mem_PB.1 a2).1)
    have c3 : ∀ c ∈ (univ : Finset ↥σ), ∀ r ∈ PB n c.1, Fm P y v w r ^ 2 - fp P y v w r ^ 2 = P.ftr n c.1 y (w c) r ^ 2 - P.fpr n c.1 y (w c) r ^ 2 := fun c _ r hr => by
      have a1 := pfc_held hh c.1 (mem_PB.1 hr).1
      rw [Fm_held hσ hh he c a1, fp_held hσ hh c a1]
    exact sum_fam (univ : Finset ↥σ) (a := fun c => PB n c.1) (f := fun r => Fm P y v w r ^ 2 - fp P y v w r ^ 2) (fc := fun c r => P.ftr n c.1 y (w c) r ^ 2 - P.fpr n c.1 y (w c) r ^ 2) c1 c2 c3
  have h5 : ∑ x ∈ univ \ RT n σ, Sx P.p.e₀ P.p.x₀ P.μ₀ (Yt P y v w) (Fm P y v w) x = ∑ x ∈ univ \ RT n σ, Sx P.p.e₀ P.p.x₀ P.μ₀ (Yt P y v w) (fp P y v w) x +
      1 / 2 * ∑ c : ↥σ, ∑ q ∈ PB n c.1, (P.ftr n c.1 y (w c) q ^ 2 - P.fpr n c.1 y (w c) q ^ 2) := by
    rw [sum_congr rfl fun x _ => h3 x, sum_add_distrib, ← mul_sum, h4]
  rw [h1, h5, h2, sum_add_distrib, ← mul_sum, add_assoc, add_comm (1 / 2 * _)]

/-- **the weight of the first step.** -/
theorem weight [LamR] (hσ : IsFam g σ) (hh : n < g.N) (he : 0 < P.p.e₀) :
    wgt0 (lamR * P.p.e₀ ^ 2) (P.p.x₀ / P.p.e₀) (2 * P.μ₀ * P.p.e₀ ^ 2) (Yt P y v w) (Fm P y v w) = Real.exp (-P.μ₀ * P.p.x₀ ^ 2 * Fintype.card (Si (5 * side M n))) *
      Real.exp (-∑ q ∈ univ \ RR σ (n + 1), ((P.topF (n + 1)).mS σ (P.fldV σ (glu n σ w) y v (n + 1)) (glu n σ w) q + (P.topF (n + 1)).WS σ (P.fldV σ (glu n σ w) y v (n + 1)) (glu n σ w) q)) * ∏ c : ↥σ, e2 P n c.1 y (w c) := by
  rw [wgt_sum, energy hσ hh he, neg_add, Real.exp_add, ← mul_assoc]
  refine congrArg₂ (· * ·) (congrArg _ ?_) ?_
  · exact congrArg Real.exp (congrArg Neg.neg (sum_congr (Finset.ext fun _ => mem_sdiff.trans mem_sdiff.symm) fun q _ => Sx_top q))
  · rw [← sum_neg_distrib, Real.exp_sum]
    refine prod_congr rfl fun c _ => ?_
    rw [neg_add, ← sub_eq_add_neg]
    exact (e2_eq c.1 (w c)).symm

/-! ## observables -/

theorem R_top' (c : Str g.p) {h : ℕ} (hh : h = g.N) : RR {c} h = c.mks.biUnion fun i => g.bx i h := by
  rw [GeP.RR_single]; subst hh; exact SbP.R_top c g.N g.bx

/-- **the observables** read the curvature in the boxes of their components. -/
theorem obs [LamR] (hσ : IsFam g σ) (hN : g.N = n + 1) (he : 0 < P.p.e₀) (X : Fin 2 → (Pl (5 * side M n) → ℝ) → ℂ)
    (hX : ∀ i F F', (∀ q : Pl (5 * side M n), (∀ z ∈ crn (Sum.inr (Sum.inr q) : EC (5 * side M n)), z ∈ g.bx i (n + 1)) → F q = F' q) → X i F = X i F') :
    ∏ i ∈ (Str.joinF σ).mks, X i (Fm P y v w) = ∏ c : ↥σ, ∏ i ∈ c.1.mks, X i (P.ftr n c.1 y (w c)) := by
  have hh : n < g.N := by omega
  have e1 : (Str.joinF σ).mks = (univ : Finset ↥σ).biUnion fun c => c.1.mks := by
    ext i
    exact FsP.sub_fam.trans mem_biUnion.symm
  rw [e1, prod_biUnion]
  · refine prod_congr rfl fun c _ => prod_congr rfl fun i hi => hX i _ _ fun q hq => ?_
    have h1 : (q.1 : Si (side M (n + 1))) ∈ RR {c.1} (n + 1) := by
      rw [R_top' c.1 hN.symm]; exact mem_biUnion.2 ⟨i, hi, hq _ (mem_insert_self _ _)⟩
    exact Fm_held hσ hh he c (pfc_held hh c.1 (pfc_box c.1 h1 (mem_insert_self _ _)))
  · intro c _ c' _ hn
    refine disjoint_left.2 fun i h1 h2 => ?_
    obtain ⟨x, hx⟩ := g.bx_ne i
    have h3 := hσ.2 c.1 c.2 c'.1 c'.2 (fun e => hn (Subtype.ext e)) _ (SbP.mks_WW c.1 h1 hx) _ (SbP.mks_WW c'.1 h2 hx)
    rw [MiP.dT_self] at h3
    exact Nat.not_lt_zero _ h3

end TsP

end

end PaperLean

/-! ## Part E: the two sums, `TopSum` -/

open Finset MeasureTheory
open scoped BigOperators Classical ENNReal

namespace PaperLean

noncomputable section

namespace TsP

open NewLeanP5 (dT)

variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {n : ℕ} {σ : Fam g}
variable {w : ∀ c : ↥σ, HV n c.1} {y : Yy (side M 0)} {v : ∀ i, Lb (side M i) → ℝ}

/-! ## the terms of the two sums -/

section terms
variable (P y v) (K : ℝ) (X : Fin 2 → (Pl (5 * side M n) → ℝ) → ℂ) (w : ∀ c : ↥σ, HV n c.1)

/-- the constant. -/
def Ccc [LamR] : ℝ := Real.exp (-P.μ₀ * P.p.x₀ ^ 2 * Fintype.card (Si (5 * side M n))) * Real.exp (-∑ q ∈ univ \ RR σ (n + 1), ((P.topF (n + 1)).mS σ (P.fldV σ (glu n σ w) y v (n + 1)) (glu n σ w) q + (P.topF (n + 1)).WS σ (P.fldV σ (glu n σ w) y v (n + 1)) (glu n σ w) q)) *
        P.wnS K n (HO σ n) (P.fldV σ (glu n σ w) y v (n + 1)) (P.fldV σ (glu n σ w) y v n)
/-- the term of a closed integer field. -/
def Amm [LamR] (m : Cl (5 * side M n)) : ℂ := (wgt0 (lamR * P.p.e₀ ^ 2) (P.p.x₀ / P.p.e₀) (2 * P.μ₀ * P.p.e₀ ^ 2) (P.fldV σ (glu n σ w) y v (n + 1)) (curvC (n := 5 * side M n) P.p.e₀ (P.fldV σ (glu n σ w) y v (n + 1)).2 m.1) : ℂ) *
  (∏ i ∈ (Str.joinF σ).mks, X i (curvC (n := 5 * side M n) P.p.e₀ (P.fldV σ (glu n σ w) y v (n + 1)).2 m.1)) * ((P.thZ K n (RRs (Str.joinF σ) (n + 1)) ((Str.joinF σ).t n) (P.fldV σ (glu n σ w) y v (n + 1)) m (P.fldV σ (glu n σ w) y v n) : ℝ) : ℂ)
/-- the term of the integers of the components. -/
def Bmm [LamR] : ℂ := ∏ c : ↥σ, P.zC n c.1 y (w c) K X

end terms

/-- the hypotheses at the first step. -/
structure Hy [LamR] (P : RPar g) (n : ℕ) (σ : Fam g) (K Ct : ℝ) : Prop where
  fam : IsFam g σ
  hN : g.N = n + 1
  sm : Sml P n K Ct
  rd : FsP.Rd P n
  pav : ∀ h, h < g.N → PavM (g.p h) (P.rh (h + 1))
  srh : ∀ i, i + 1 < g.N → P.s (i + 1) ≤ P.rh (i + 1)

variable {K Ct : ℝ} {X : Fin 2 → (Pl (5 * side M n) → ℝ) → ℂ}

/-- **the terms agree** at a closed integer field that belongs to integers of the components. -/
theorem A_eq [LamR] (H : Hy P n σ K Ct) (hX : ∀ i F F', (∀ q : Pl (5 * side M n), (∀ z ∈ crn (Sum.inr (Sum.inr q) : EC (5 * side M n)), z ∈ g.bx i (n + 1)) → F q = F' q) → X i F = X i F')
    (h : HiggsIF.IsClosedForm (mm P y v w)) : Amm P y v K X w ⟨mm P y v w, h⟩ = (Ccc P y v K w : ℂ) * Bmm P y K X w := by
  have hh : n < g.N := by have := H.hN; omega
  have he := H.sm.he
  have h1 : P.thZ K n (RRs (Str.joinF σ) (n + 1)) ((Str.joinF σ).t n) (P.fldV σ (glu n σ w) y v (n + 1)) ⟨mm P y v w, h⟩ (P.fldV σ (glu n σ w) y v n) =
      (∏ c : ↥σ, thC P n c.1 y (w c) K) * P.wnS K n (HO σ n) (P.fldV σ (glu n σ w) y v (n + 1)) (P.fldV σ (glu n σ w) y v n) := by
    unfold RPar.thZ
    refine (if_pos (FsP.fam1 H.fam hh).str).trans ?_
    exact ThZ_eq (y := y) (v := v) (w := w) H.fam hh he H.rd H.pav H.srh K
  have h2 := weight (P := P) (w := w) (y := y) (v := v) H.fam hh he
  have h3 := obs (P := P) (w := w) (y := y) (v := v) H.fam H.hN he X hX
  have h4 : Bmm P y K X w = (∏ c : ↥σ, ∏ i ∈ c.1.mks, X i (P.ftr n c.1 y (w c))) * (((∏ c : ↥σ, e2 P n c.1 y (w c)) * ∏ c : ↥σ, thC P n c.1 y (w c) K : ℝ) : ℂ) := by
    unfold Bmm
    rw [← prod_mul_distrib, Complex.ofReal_prod, ← prod_mul_distrib]
    refine prod_congr rfl fun c _ => ?_
    rw [zC_eq, k3_one H.fam hh he h c, mul_one]
  unfold Amm
  rw [h1, h4]
  have h2' : wgt0 (lamR * P.p.e₀ ^ 2) (P.p.x₀ / P.p.e₀) (2 * P.μ₀ * P.p.e₀ ^ 2) (P.fldV σ (glu n σ w) y v (n + 1)) (curvC (n := 5 * side M n) P.p.e₀ (P.fldV σ (glu n σ w) y v (n + 1)).2 (mm P y v w)) = _ := h2
  have h3' : ∏ i ∈ (Str.joinF σ).mks, X i (curvC (n := 5 * side M n) P.p.e₀ (P.fldV σ (glu n σ w) y v (n + 1)).2 (mm P y v w)) = _ := h3
  refine (congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg Complex.ofReal h2') h3') rfl).trans ?_
  unfold Ccc
  push_cast
  ring

/-- where the term of the components is not 0 the integer field is closed. -/
theorem B_supp [LamR] (H : Hy P n σ K Ct) (h : (Ccc P y v K w : ℂ) * Bmm P y K X w ≠ 0) : HiggsIF.IsClosedForm (mm P y v w) := by
  have hh : n < g.N := by have := H.hN; omega
  have h1 : Ccc P y v K w ≠ 0 := fun e => h (by rw [e]; simp)
  have h2 : ∀ c : ↥σ, P.zC n c.1 y (w c) K X ≠ 0 := fun c => prod_ne_zero_iff.1 (right_ne_zero_of_mul h) c (mem_univ _)
  have h3 : ∀ c : ↥σ, e2 P n c.1 y (w c) * k3 P n c.1 y (w c) * thC P n c.1 y (w c) K ≠ 0 := fun c e => h2 c (by rw [zC_eq, e]; simp)
  refine mm_closed H.fam hh H.sm ?_ fun c => right_ne_zero_of_mul (left_ne_zero_of_mul (h3 c))
  rw [ThZ_eq (y := y) (v := v) (w := w) H.fam hh H.sm.he H.rd H.pav H.srh K]
  exact mul_ne_zero (prod_ne_zero_iff.2 fun c _ => right_ne_zero_of_mul (h3 c)) (right_ne_zero_of_mul h1)

/-- the held variables with the integers `l`. -/
def wl (w : ∀ c : ↥σ, HV n c.1) (l : ∀ c : ↥σ, {q : Pl (5 * side M n) // q ∈ Pfc n c.1} → ℤ) : ∀ c : ↥σ, HV n c.1 := fun c => seI (w c) (l c)

/-- a closed integer field with a term that is not 0 belongs to integers of the components. -/
theorem A_supp [LamR] (H : Hy P n σ K Ct) {m : Cl (5 * side M n)} (h : Amm P y v K X w m ≠ 0) : ∃ l, mm P y v (wl w l) = m.1 := by
  have hh : n < g.N := by have := H.hN; omega
  have he := H.sm.he
  let l : ∀ c : ↥σ, {q : Pl (5 * side M n) // q ∈ Pfc n c.1} → ℤ := fun c q => m.1 q.1 + kk P.p.e₀ (Yt P y v w).2 q.1
  have h1 : P.thZ K n (RRs (Str.joinF σ) (n + 1)) ((Str.joinF σ).t n) (P.fldV σ (glu n σ w) y v (n + 1)) m (P.fldV σ (glu n σ w) y v n) ≠ 0 := fun e => right_ne_zero_of_mul h (by rw [e]; simp)
  unfold RPar.thZ at h1
  rw [if_pos (show ((g.p n).geo (RRs (Str.joinF σ) (n + 1))).IsStr ((Str.joinF σ).t n) from (FsP.fam1 H.fam hh).str)] at h1
  unfold Geo.Theta at h1
  have h2 := right_ne_zero_of_mul h1
  have h3 : ∀ q : Pl (5 * side M n), plL q ∈ ((g.p n).geo (RR σ (n + 1))).EE → plL q ∉ ((Str.joinF σ).t n).1 → curvC P.p.e₀ (Yt P y v w).2 m.1 q = Complex.arg (plaqU (cl (Yt P y v w).2) q) / P.p.e₀ := by
    by_contra h4; exact h2 (if_neg h4)
  refine ⟨l, funext fun q => ?_⟩
  have h5 : lE (wl w l) q = m.1 q + kk P.p.e₀ (Yt P y v w).2 q := by
    by_cases h6 : ∃ c : ↥σ, q ∈ Pfc n c.1
    · obtain ⟨c, hc⟩ := h6
      rw [lE_held H.fam hh c (pfc_held hh c.1 hc)]
      exact dif_pos hc
    · have h7 : ∀ c : ↥σ, q ∉ Pfc n c.1 := fun c hc => h6 ⟨c, hc⟩
      rw [lE_off h7]
      have hE : plL q ∈ ((g.p n).geo (RR σ (n + 1))).EE := by
        refine (ScP.mem_EE _ _).2 (disjoint_left.2 fun x a1 a2 => ?_)
        rw [GeP.RR_union H.fam (Nat.succ_le_of_lt hh)] at a2
        obtain ⟨c, hc, a3⟩ := mem_biUnion.1 a2
        exact h7 ⟨c, hc⟩ (pfc_box c a3 a1)
      have hV : plL q ∉ ((Str.joinF σ).t n).1 := fun a1 => by
        obtain ⟨c, hc, a3⟩ := mem_biUnion.1 a1
        exact h7 ⟨c, hc⟩ ((pfc_iff c q).2 (Or.inr a3))
      have h8 := h3 q hE hV
      have h9 := curvC_kk he (Yt P y v w).2 (fun q => m.1 q + kk P.p.e₀ (Yt P y v w).2 q) q
      have h10 : (fun q => m.1 q + kk P.p.e₀ (Yt P y v w).2 q - kk P.p.e₀ (Yt P y v w).2 q) = m.1 := funext fun q => add_sub_cancel_right _ _
      rw [h10, h8] at h9
      have h11 : 2 * Real.pi / P.p.e₀ * ((m.1 q + kk P.p.e₀ (Yt P y v w).2 q : ℤ) : ℝ) = 0 := by linarith
      have h12 : 2 * Real.pi / P.p.e₀ ≠ 0 := by have := Real.pi_pos; positivity
      have h13 := (mul_eq_zero.1 h11).resolve_left h12
      exact_mod_cast h13.symm
  show lE (wl w l) q - kk P.p.e₀ (Yt P y v w).2 q = m.1 q
  rw [h5, add_sub_cancel_right]

/-- the integers of the components are determined by the integer field. -/
theorem mm_inj [LamR] (H : Hy P n σ K Ct) {l l' : ∀ c : ↥σ, {q : Pl (5 * side M n) // q ∈ Pfc n c.1} → ℤ} (h : mm P y v (wl w l) = mm P y v (wl w l')) : l = l' := by
  have hh : n < g.N := by have := H.hN; omega
  funext c q
  have h1 : lE (wl w l) q.1 - kk P.p.e₀ (Yt P y v w).2 q.1 = lE (wl w l') q.1 - kk P.p.e₀ (Yt P y v w).2 q.1 := congrFun h q.1
  have h2 := sub_left_inj.1 h1
  rw [lE_held H.fam hh c (pfc_held hh c.1 q.2), lE_held H.fam hh c (pfc_held hh c.1 q.2)] at h2
  have h3 : ∀ l₁ : ∀ c : ↥σ, {q : Pl (5 * side M n) // q ∈ Pfc n c.1} → ℤ, lC c.1 (wl w l₁ c) q.1 = l₁ c q := fun l₁ => dif_pos q.2
  rwa [h3, h3] at h2

/-- **the two sums agree**, also after a map `φ` with `φ 0 = 0`. -/
theorem sums [LamR] (H : Hy P n σ K Ct) (hX : ∀ i F F', (∀ q : Pl (5 * side M n), (∀ z ∈ crn (Sum.inr (Sum.inr q) : EC (5 * side M n)), z ∈ g.bx i (n + 1)) → F q = F' q) → X i F = X i F')
    {β : Type} [AddCommMonoid β] [TopologicalSpace β] (φ : ℂ → β) (h0 : φ 0 = 0) :
    ∑' m, φ (Amm P y v K X w m) = ∑' l, φ ((Ccc P y v K w : ℂ) * Bmm P y K X (wl w l)) := by
  let S : Set (∀ c : ↥σ, {q : Pl (5 * side M n) // q ∈ Pfc n c.1} → ℤ) := {l | HiggsIF.IsClosedForm (mm P y v (wl w l))}
  let ι : S → Cl (5 * side M n) := fun l => ⟨mm P y v (wl w l.1), l.2⟩
  have hi : Function.Injective ι := fun l l' h => Subtype.ext (mm_inj H (congrArg Subtype.val h))
  have h1 : ∑' l : S, φ (Amm P y v K X w (ι l)) = ∑' m, φ (Amm P y v K X w m) := by
    refine hi.tsum_eq (f := fun m => φ (Amm P y v K X w m)) fun m hm => ?_
    have h2 : Amm P y v K X w m ≠ 0 := fun e => hm (by show φ _ = 0; rw [e, h0])
    obtain ⟨l, hl⟩ := A_supp H h2
    exact ⟨⟨l, by show HiggsIF.IsClosedForm _; rw [hl]; exact m.2⟩, Subtype.ext hl⟩
  have h3 : ∑' l : S, φ ((Ccc P y v K w : ℂ) * Bmm P y K X (wl w l.1)) = ∑' l, φ ((Ccc P y v K w : ℂ) * Bmm P y K X (wl w l)) := by
    refine tsum_subtype_eq_of_support_subset (f := fun l => φ ((Ccc P y v K w : ℂ) * Bmm P y K X (wl w l))) fun l hl => ?_
    have h2 : (Ccc P y v K w : ℂ) * Bmm P y K X (wl w l) ≠ 0 := fun e => hl (by show φ _ = 0; rw [e, h0])
    exact B_supp (w := wl w l) H h2
  rw [← h1, ← h3]
  refine tsum_congr fun l => congrArg φ ?_
  exact A_eq (w := wl w l.1) H hX l.2

theorem Ccc_nn [LamR] (w : ∀ c : ↥σ, HV n c.1) : 0 ≤ Ccc P y v K w := by
  unfold Ccc
  refine mul_nonneg (by positivity) ?_
  exact prod_nonneg fun x _ => (ScP.winL_01 _ _ _ _).1

end TsP

/-- **the first step.** -/
theorem topSum [LamR] : TopSum := by
  intro δ Mc gM k hδ hMc h0 h1 F1 F3 hol
  obtain ⟨Cc, hCc, HC⟩ := cenLaw δ Mc gM k hδ hMc h0 h1 F1 hol
  refine ⟨1, 1, 1, one_pos, le_rfl, le_rfl, one_pos, 1, one_pos, fun A hA e1 e2 _ e4 _ κ₁ ε _ _ => ⟨1, 100, le_rfl, by norm_num, fun K hK => ?_⟩⟩
  have hK0 : 0 < K := by linarith
  have hk2 : 0 < A.k.c₂ := A.k.c₂_pos
  refine ⟨min (A.k.c₂ / K) (1 / (200 * Cc * K)), by positivity, fun cR hcR hcR' => ⟨min (min (min 1 A.k.c₂) (1 * cR)) (1 / (200 * K ^ 2)), by positivity, fun M κ _ g P hG => ?_⟩⟩
  set η := min (min (min 1 A.k.c₂) (1 * cR)) (1 / (200 * K ^ 2)) with hη
  have hη0 : 0 < η := by positivity
  have hη2 : η ≤ min (min 1 A.k.c₂) (1 * cR) := min_le_left _ _
  have hη1 : η ≤ 1 := hη2.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hη3 : η ≤ 1 / (200 * K ^ 2) := min_le_right _ _
  have hKc : K * cR ≤ A.k.c₂ := by have := hcR'.trans (min_le_left _ _); rw [le_div_iff₀ hK0] at this; linarith
  have hKc' : Cc * (K * cR) ≤ 1 / 200 := by
    have := hcR'.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have hG1 : P.Good A K cR 1 := TyR.Good_mono hη0 hη1 hG
  have hst := fun h (hh : h < g.N) => ScP.step_ok hG hη0 hη1 hK hcR hKc (hη2.trans ((min_le_left _ _).trans (min_le_right _ _))) one_pos (hη2.trans (min_le_right _ _)) hh
  intro n hN X hX σ hσ y w v
  have hh : n < g.N := by omega
  have hcen := (hst n hh).1
  have hcen' := hcen
  rw [e1, e2, e4] at hcen'
  obtain ⟨_, a2, _, _, _, a6⟩ := HC M g.N n (P.s n) hh P.p P.c₇ hcen'
  have hL := ScP.LL_one hG hη0 hη1 (show n + 1 ≤ g.N by omega)
  have hee : P.p.eh (n + 1) = P.p.e₀ := by unfold Par.eh; rw [show g.N - (n + 1) = 0 by omega, pow_zero, mul_one]
  have hpe : P.pk (n + 1) * P.p.eh (n + 1) ≤ η := ScP.e_small hG hη0 hη1 (show n + 1 ≤ g.N by omega) (show 8 ≤ 100 by norm_num)
  have hc7 : P.c₇ = K * cR := hG.c₇_eq
  have hτ : P.p.eh (n + 1) * (K ^ 2 * P.pk (n + 1)) ≤ 1 / 200 := by
    calc P.p.eh (n + 1) * (K ^ 2 * P.pk (n + 1)) = K ^ 2 * (P.pk (n + 1) * P.p.eh (n + 1)) := by ring
      _ ≤ K ^ 2 * (1 / (200 * K ^ 2)) := mul_le_mul_of_nonneg_left (hpe.trans hη3) (by positivity)
      _ = 1 / 200 := by field_simp
  have hc7' : P.c₇ ≤ 1 / 200 := by
    rw [hc7]
    have : 0 < K * cR := by positivity
    nlinarith
  have hH : TsP.Hy P n σ K (Cc * P.c₇) :=
    { fam := hσ
      hN := hN
      sm :=
        { K1 := by linarith
          pk0 := zero_le_one.trans (hst n hh).2.1
          he := hG.e_pos
          hee := hee
          s2 := by
            have b1 := hG.rh_low (n + 1) (by omega) (by omega)
            have b2 : (100 : ℝ) ≤ P.rh (n + 1) := le_trans (by nlinarith) b1
            have b3 : 100 ≤ P.rh (n + 1) := by exact_mod_cast b2
            rw [hG.s_eq]; omega
          sd := hcen.s_le
          tc := a6
          C0 := by rw [hc7]; positivity
          t1 := by rw [hc7]; linarith
          t2 := by rw [hc7] at hc7' ⊢; linarith
          t3 := by rw [mul_comm, ← hee]; exact hpe.trans hη1 }
      rd := a2
      pav := hG.pav
      srh := FsP.s_le_rh (by linarith) hG1 }
  have key1 := TsP.sums (P := P) (w := w) (y := y) (v := v) (X := X) hH hX (fun z : ℂ => z) rfl
  have key2 := TsP.sums (P := P) (w := w) (y := y) (v := v) (X := X) hH hX (fun z : ℂ => ‖z‖ₑ) enorm_zero
  refine ⟨key1.trans tsum_mul_left, key2.trans ?_⟩
  have h5 : ∀ l, ‖(TsP.Ccc P y v K w : ℂ) * TsP.Bmm P y K X (TsP.wl w l)‖ₑ = ENNReal.ofReal (TsP.Ccc P y v K w) * ‖TsP.Bmm P y K X (TsP.wl w l)‖ₑ := fun l => by
    rw [enorm_mul]
    congr 1
    rw [← ofReal_norm_eq_enorm, Complex.norm_real, Real.norm_of_nonneg (TsP.Ccc_nn w)]
  rw [tsum_congr h5, ENNReal.tsum_mul_left]
  rfl

end

end PaperLean

#print axioms PaperLean.topSum

