import HxB

/-! # HExOf, part C: the algebra of the minimisers -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

open Finset
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

namespace LitG

/-! ## linear maps between functions -/

section Lin
variable {ι κ τ : Type}

/-- additive and homogeneous. -/
structure Ln (F : (ι → ℝ) → κ → ℝ) : Prop where
  add : ∀ f g, F (fun x => f x + g x) = fun y => F f y + F g y
  mul : ∀ (c : ℝ) f, F (fun x => c * f x) = fun y => c * F f y

theorem Ln.zero {F : (ι → ℝ) → κ → ℝ} (h : Ln F) : F (fun _ => 0) = fun _ => 0 := by
  have := h.mul 0 (fun _ => 0); simpa using this

theorem Ln.sum {F : (ι → ℝ) → κ → ℝ} (h : Ln F) (s : Finset τ) (a : τ → ℝ) (G : τ → ι → ℝ) : F (fun x => ∑ k ∈ s, a k * G k x) = fun y => ∑ k ∈ s, a k * F (G k) y := by
  induction s using Finset.induction_on with
  | empty => simpa using h.zero
  | insert k s hk ih =>
    simp only [sum_insert hk]
    rw [h.add (fun x => a k * G k x) (fun x => ∑ k ∈ s, a k * G k x), h.mul, ih]

theorem Ln.sub {F : (ι → ℝ) → κ → ℝ} (h : Ln F) (f g : ι → ℝ) : F (fun x => f x - g x) = fun y => F f y - F g y := by
  have h1 := h.add f (fun x => (-1) * g x)
  rw [h.mul] at h1
  have h2 : (fun x => f x - g x) = fun x => f x + (-1) * g x := funext fun x => by ring
  rw [h2, h1]; funext y; ring

/-- an injective linear map of the functions on a finite set has a linear inverse. -/
theorem solv [Fintype ι] {F : (ι → ℝ) → ι → ℝ} (h : Ln F) (h0 : ∀ f, (∀ x, F f x = 0) → ∀ x, f x = 0) : ∃ G : (ι → ℝ) → ι → ℝ, Ln G ∧ ∀ u, F (G u) = u := by
  let L : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) := { toFun := F, map_add' := fun f g => h.add f g, map_smul' := fun c f => h.mul c f }
  have hL : Function.Injective L := (injective_iff_map_eq_zero L).2 fun f hf => funext fun x => h0 f (fun x => congrFun hf x) x
  let E := LinearEquiv.ofInjectiveEndo L hL
  refine ⟨fun u => E.symm u, ⟨fun f g => ?_, fun c f => ?_⟩, fun u => ?_⟩
  · exact map_add E.symm f g
  · exact map_smul E.symm c f
  · exact E.apply_symm_apply u

end Lin

section Alg
variable {M N : ℕ} [NeZero M] {h : ℕ}

theorem lnDn (ν : Fin 3) : Ln (Dn (M := M) (N := N) h ν) := ⟨fun f g => funext fun x => by unfold Dn; ring, fun c f => funext fun x => by unfold Dn; ring⟩
theorem lnGr : Ln (gr1 (M := M) (N := N) h) := ⟨fun f g => funext fun x => by unfold gr1 Dn; ring, fun c f => funext fun x => by unfold gr1 Dn; ring⟩
theorem lnLap : Ln (lapS (M := M) (N := N) h) :=
  ⟨fun f g => funext fun x => by unfold lapS; simp only [Fin.sum_univ_three]; ring, fun c f => funext fun x => by unfold lapS; simp only [Fin.sum_univ_three]; ring⟩
theorem lnDiv : Ln (divr (M := M) (N := N) h) :=
  ⟨fun f g => funext fun x => by unfold divr; simp only [Fin.sum_univ_three]; ring, fun c f => funext fun x => by unfold divr; simp only [Fin.sum_univ_three]; ring⟩
theorem lnCur : Ln (curr (M := M) (N := N) h) := ⟨fun f g => funext fun x => by unfold curr; ring, fun c f => funext fun x => by unfold curr; ring⟩
theorem lnMn : Ln (mnS (M := M) (N := N) h) :=
  ⟨fun f g => funext fun x => by unfold mnS; rw [sum_add_distrib, mul_add], fun c f => funext fun x => by unfold mnS; rw [← mul_sum]; ring⟩

/-- the average, as printed in `QbF`. -/
theorem Qr_eq (q : QbF) (hh : h ≤ N) (A : Bo (side M N) → ℝ) (e : Bo (side M h)) : Qr h A e = wt N h * ∑ x, tent h e.2 e.1 x * A (x, e.2) := (q M N h hh).1 A e.1 e.2
theorem lnQr (q : QbF) (hh : h ≤ N) : Ln (Qr (M := M) (N := N) h) :=
  ⟨fun f g => funext fun e => by simp only [Qr_eq q hh, mul_add, sum_add_distrib], fun c f => funext fun e => by
    simp only [Qr_eq q hh]; rw [mul_left_comm, mul_sum univ _ c]; congr 1; exact sum_congr rfl fun x _ => mul_left_comm _ _ _⟩

/-- the adjoint of the average. -/
def Qs (h : ℕ) (J : Bo (side M h) → ℝ) (b : Bo (side M N)) : ℝ := ∑ y, tent h b.2 y b.1 * J (y, b.2)
theorem lnQs : Ln (Qs (M := M) (N := N) h) :=
  ⟨fun f g => funext fun x => by unfold Qs; simp only [mul_add, sum_add_distrib], fun c f => funext fun x => by unfold Qs; rw [mul_sum]; exact sum_congr rfl fun y _ => by ring⟩

theorem Qs_adj (q : QbF) (hh : h ≤ N) (J : Bo (side M h) → ℝ) (β : Bo (side M N) → ℝ) : wt N h * ∑ b, Qs h J b * β b = ∑ e, J e * Qr h β e := by
  rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right, mul_sum]
  refine sum_congr rfl fun μ _ => ?_
  simp only [Qr_eq q hh]
  unfold Qs
  simp only [sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by ring

/-- `Δ f` against `g`. -/
theorem lap_wk (f g : Si (side M N) → ℝ) : ∑ x, lapS h f x * g x = ∑ x, ∑ ν, Dn h ν f x * Dn h ν g x := by
  rw [← divr_gr f, adj, Fintype.sum_prod_type]; rfl

/-- the two operators of the proof: `-Δ + a Q'*Q'` on functions, `-Δ + Q*Q` on bond fields. -/
def opF (h : ℕ) (f : Si (side M N) → ℝ) (x : Si (side M N)) : ℝ := lapS h f x + pin (N - h) * mnS h f (prj N h x)
def opB (h : ℕ) (A : Bo (side M N) → ℝ) (b : Bo (side M N)) : ℝ := lapS h (fun x => A (x, b.2)) b.1 + Qs h (Qr h A) b

theorem lnF : Ln (opF (M := M) (N := N) h) :=
  ⟨fun f g => funext fun x => by unfold opF; rw [lnLap.add, lnMn.add]; ring, fun c f => funext fun x => by unfold opF; rw [lnLap.mul, lnMn.mul]; ring⟩
theorem lnB (q : QbF) (hh : h ≤ N) : Ln (opB (M := M) (N := N) h) :=
  ⟨fun f g => funext fun x => by unfold opB; rw [lnLap.add (fun y => f (y, x.2)), (lnQr q hh).add, lnQs.add]; ring, fun c f => funext fun x => by
    unfold opB; rw [lnLap.mul c (fun y => f (y, x.2)), (lnQr q hh).mul, lnQs.mul]; ring⟩

theorem opF_wk (f g : Si (side M N) → ℝ) : wt N h * ∑ x, opF h f x * g x = wt N h * ∑ x, ∑ ν, Dn h ν f x * Dn h ν g x + pin (N - h) * ∑ y : Si (side M h), mnS h f y * mnS h g y := by
  have h1 : wt N h * ∑ x, pin (N - h) * mnS h f (prj N h x) * g x = pin (N - h) * ∑ y : Si (side M h), mnS h f y * mnS h g y := by
    have := mn_adj (N := N) (h := h) g (fun y => pin (N - h) * mnS h f y)
    rw [this, mul_sum]; exact sum_congr rfl fun y _ => by ring
  rw [← lap_wk, ← h1, ← mul_add, ← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun x _ => by unfold opF; ring

theorem opF_symm (f g : Si (side M N) → ℝ) : wt N h * ∑ x, opF h f x * g x = wt N h * ∑ x, f x * opF h g x := by
  have h1 := opF_wk (h := h) f g
  have h2 := opF_wk (h := h) g f
  rw [h1]
  calc _ = wt N h * ∑ x, opF h g x * f x := by
        rw [h2]; congr 1
        · congr 1; exact sum_congr rfl fun x _ => sum_congr rfl fun ν _ => mul_comm _ _
        · congr 1; exact sum_congr rfl fun x _ => mul_comm _ _
    _ = _ := by congr 1; exact sum_congr rfl fun x _ => mul_comm _ _

/-- the form of `opB`. -/
def fB (h : ℕ) (A β : Bo (side M N) → ℝ) : ℝ := wt N h * ∑ b, ∑ ν, DnB h ν A b * DnB h ν β b + ∑ e : Bo (side M h), Qr h A e * Qr h β e

theorem opB_wk (q : QbF) (hh : h ≤ N) (A β : Bo (side M N) → ℝ) : wt N h * ∑ b, opB h A b * β b = fB h A β := by
  unfold fB
  rw [← Qs_adj q hh, ← mul_add]
  congr 1
  have h1 : ∑ b : Bo (side M N), ∑ ν, DnB h ν A b * DnB h ν β b = ∑ b : Bo (side M N), lapS h (fun x => A (x, b.2)) b.1 * β b := by
    rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
    exact sum_congr rfl fun μ _ => (lap_wk (h := h) (fun x => A (x, μ)) (fun x => β (x, μ))).symm
  rw [h1, ← sum_add_distrib]
  exact sum_congr rfl fun b _ => by unfold opB; ring

theorem wt_pos (N h : ℕ) : 0 < wt N h := by unfold wt; positivity

/-- the weak form decides the field. -/
theorem of_wk {u v : Bo (side M N) → ℝ} (H : ∀ β : Bo (side M N) → ℝ, wt N h * ∑ b, u b * β b = wt N h * ∑ b, v b * β b) : u = v := by
  funext b
  have := mul_left_cancel₀ (wt_pos N h).ne' (H (Pi.single b 1))
  simpa [Pi.single_apply] using this

/-- a function without differences is constant. -/
theorem const_of (f : Si (side M N) → ℝ) (H : ∀ x ν, Dn h ν f x = 0) (x y : Si (side M N)) : f x = f y := by
  have h1 : ∀ x ν, f (x + ev _ ν) = f x := fun x ν => by
    have := H x ν; unfold Dn at this
    have h5 : (5 : ℝ) ^ (N - h) ≠ 0 := by positivity
    have := (mul_eq_zero.1 this).resolve_left h5
    linarith
  have h2 : ∀ (k : ℕ) x ν, f (x + k • ev _ ν) = f x := fun k => by
    induction k with
    | zero => intro x ν; simp
    | succ k ih => intro x ν; rw [succ_nsmul, ← add_assoc, h1, ih]
  have h3 : ∀ z : Si (side M N), z = (z 0).val • ev _ 0 + (z 1).val • ev _ 1 + (z 2).val • ev _ 2 := fun z => by
    have e : ∀ a : ZMod (side M N), ((a.val : ℕ) : ZMod (side M N)) = a := fun a => ZMod.natCast_zmod_val a
    funext i
    show z i = (z 0).val • (ev (side M N) 0 i) + (z 1).val • (ev (side M N) 1 i) + (z 2).val • (ev (side M N) 2 i)
    fin_cases i <;> simp [ev, HiggsIF.unitVec, nsmul_eq_mul, e]
  have h4 : ∀ z, f z = f 0 := fun z => by
    have e := h3 z
    rw [e, h2, h2, ← zero_add ((z 0).val • ev _ 0), h2]
  rw [h4 x, h4 y]

/-! ## injectivity -/

theorem pin_pos (hh : h < N) : 1 ≤ pin (N - h) ∧ pin (N - h) ≤ 2 := by
  obtain ⟨p1, p2⟩ := MiP.pin_bd (κ := N - h) (by omega)
  exact ⟨by linarith, p2⟩

/-- the mean of a function that is constant on the blocks. -/
theorem mn_pb (hh : h ≤ N) (om : Si (side M h) → ℝ) : mnS (M := M) (N := N) h (fun x => om (prj N h x)) = om := funext fun y => by
  have hc : ((univ.filter fun x : Si (side M N) => prj N h x = y).card : ℝ) = 125 ^ (N - h) := by exact_mod_cast MiP.card_fib hh y
  unfold mnS
  have h1 : ∑ x ∈ univ.filter (fun x : Si (side M N) => prj N h x = y), om (prj N h x) = ∑ x ∈ univ.filter (fun x : Si (side M N) => prj N h x = y), om y :=
    sum_congr rfl fun x hx => congrArg om (mem_filter.1 hx).2
  rw [h1, sum_const, nsmul_eq_mul, hc, ← mul_assoc, ← mul_pow]
  norm_num

theorem opF_inj (hh : h < N) (f : Si (side M N) → ℝ) (H : ∀ x, opF h f x = 0) : ∀ x, f x = 0 := by
  have h1 := opF_wk (h := h) f f
  simp only [H, zero_mul, sum_const_zero, mul_zero] at h1
  obtain ⟨p1, _⟩ := pin_pos (h := h) hh
  have a1 : 0 ≤ wt N h * ∑ x, ∑ ν, Dn h ν f x * Dn h ν f x := mul_nonneg (wt_pos _ _).le (sum_nonneg fun x _ => sum_nonneg fun ν _ => mul_self_nonneg _)
  have a2 : 0 ≤ ∑ y : Si (side M h), mnS h f y * mnS h f y := sum_nonneg fun y _ => mul_self_nonneg _
  have a3 : ∑ y : Si (side M h), mnS h f y * mnS h f y = 0 := by nlinarith
  have a4 : ∑ x, ∑ ν, Dn h ν f x * Dn h ν f x = 0 := by
    rw [a3, mul_zero, add_zero] at h1
    exact (mul_eq_zero.1 h1.symm).resolve_left (wt_pos _ _).ne'
  have a5 : ∀ x ν, Dn h ν f x = 0 := fun x ν => by
    have b1 := (sum_eq_zero_iff_of_nonneg fun x _ => sum_nonneg fun ν _ => mul_self_nonneg (Dn h ν f x)).1 a4 x (mem_univ x)
    exact mul_self_eq_zero.1 ((sum_eq_zero_iff_of_nonneg fun ν _ => mul_self_nonneg (Dn h ν f x)).1 b1 ν (mem_univ ν))
  intro x
  have b2 : mnS h f = fun _ => f x := by
    have : f = fun x' => (fun _ : Si (side M h) => f x) (prj N h x') := funext fun x' => const_of f a5 x' x
    exact (congrArg (mnS h) this).trans (mn_pb hh.le (fun _ => f x))
  have b3 := (sum_eq_zero_iff_of_nonneg fun y _ => mul_self_nonneg (mnS h f y)).1 a3 (prj N h x) (mem_univ _)
  rw [b2] at b3
  exact mul_self_eq_zero.1 b3

/-- the coercivity at one height. -/
def CoAt (c₀ : ℝ) (M N h : ℕ) [NeZero M] : Prop := ∀ (A : Bo (side M N) → ℝ) (lam0 : Si (side M N) → ℝ), mnS h lam0 = 0 →
  (∀ lam : Si (side M N) → ℝ, mnS h lam = 0 → ∑ x, (divr h A x - lapS h lam0 x) * lapS h lam x = 0) →
    ∑ ν, nS N h (DnB h ν A) + nS N h A ≤ c₀ * (nS N h (curr h A) + nS N h (lapS h lam0) + ∑ e, Qr h A e ^ 2)

theorem nS0 {ι : Type} [Fintype ι] (f : ι → ℝ) : 0 ≤ nS N h f := mul_nonneg (wt_pos _ _).le (sum_nonneg fun _ _ => sq_nonneg _)

/-- `fB A A` as norms; the identity (I). -/
theorem fB_self (A : Bo (side M N) → ℝ) : fB h A A = ∑ ν, nS N h (DnB h ν A) + ∑ e : Bo (side M h), Qr h A e ^ 2 := by
  unfold fB nS
  rw [← mul_sum, sum_comm]
  simp only [sq]
theorem fB_id (A β : Bo (side M N) → ℝ) : fB h A β = wt N h * ∑ p, curr h A p * curr h β p + wt N h * ∑ x, divr h A x * divr h β x + ∑ e : Bo (side M h), Qr h A e * Qr h β e := by
  unfold fB; rw [ident, mul_add]

theorem opB_inj (q : QbF) (hh : h < N) {c₀ : ℝ} (hc : 0 < c₀) (C : CoAt c₀ M N h) (A : Bo (side M N) → ℝ) (H : ∀ b, opB h A b = 0) : ∀ b, A b = 0 := by
  have h1 := opB_wk q hh.le A A
  simp only [H, zero_mul, sum_const_zero, mul_zero] at h1
  rw [fB_id] at h1
  have a1 : 0 ≤ wt N h * ∑ p, curr h A p * curr h A p := mul_nonneg (wt_pos _ _).le (sum_nonneg fun x _ => mul_self_nonneg _)
  have a2 : 0 ≤ wt N h * ∑ p, divr h A p * divr h A p := mul_nonneg (wt_pos _ _).le (sum_nonneg fun x _ => mul_self_nonneg _)
  have a3 : 0 ≤ ∑ e : Bo (side M h), Qr h A e * Qr h A e := sum_nonneg fun x _ => mul_self_nonneg _
  have b2 : wt N h * ∑ p, divr h A p * divr h A p = 0 := by linarith
  have b2' := (sum_eq_zero_iff_of_nonneg fun x _ => mul_self_nonneg (divr h A x)).1 ((mul_eq_zero.1 b2).resolve_left (wt_pos _ _).ne')
  have c1 := C A (fun _ => 0) lnMn.zero fun lam _ => sum_eq_zero fun x hx => by
    rw [mul_self_eq_zero.1 (b2' x hx), lnLap.zero]; simp
  have c2 : nS N h (curr h A) = 0 := by unfold nS; simp only [sq]; linarith
  have c3 : nS N h (lapS (M := M) (N := N) h fun _ => 0) = 0 := by rw [lnLap.zero]; simp [nS]
  have c4 : ∑ e : Bo (side M h), Qr h A e ^ 2 = 0 := by simp only [sq]; linarith
  rw [c2, c3, c4] at c1
  have c5 : nS N h A = 0 := le_antisymm (by have := sum_nonneg fun (ν : Fin 3) (_ : ν ∈ univ) => nS0 (N := N) (h := h) (DnB h ν A); linarith) (nS0 _)
  intro b
  exact pow_eq_zero_iff two_ne_zero |>.1 ((sum_eq_zero_iff_of_nonneg fun x _ => sq_nonneg (A x)).1 ((mul_eq_zero.1 c5).resolve_left (wt_pos _ _).ne') b (mem_univ b))

end Alg

end LitG

end

end PaperLean

#print axioms PaperLean.LitG.opF_inj
#print axioms PaperLean.LitG.opB_inj
#print axioms PaperLean.LitG.solv
