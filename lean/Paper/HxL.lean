import HxS

/-! # HExOf, part L: the clauses of `IsLan` for the minimisers

`lan : Lan`. The field `A = S.AJ (S.Jb b')` is real; the test fields of `IsLan` are complex.

* `avg`: `Sol.Qr_Hb` gives the real part of the average of `A`; the imaginary part vanishes (`AlP.Qb_im`).
* `mini`: a complex `β` with average 0 has real and imaginary parts with average 0 (`Qr_re`, `Qr_im`, from `AlP.Qb_conj` and the linearity of `Qb`). The Euler equation `Sol.p3` at these two real fields gives the clause.
* `gauge`: `Sol.p2` writes the divergence of `A` as `Y ω`; `Sol.Y_lap` says that `Y ω` is orthogonal to `Δλ` for the real and for the imaginary part of `λ`.

`cur`, `dvg`, `lapA 0` differ from `curr h`, `divr h`, `lapS h` by powers of the spacing (`cur_of`, `dvg_of`, `lapA_of`). -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

open Finset Matrix
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

namespace LitG

namespace LanP

variable {M N : ℕ} [NeZero M] {h : ℕ}

/-! ## real fields: the differences in the two normalisations -/

theorem pow5 (k : ℕ) : (1 / 5 : ℂ) ^ k * (5 : ℂ) ^ k = 1 := by rw [← mul_pow]; norm_num
theorem pow25 (k : ℕ) : (1 / 25 : ℂ) ^ k * (25 : ℂ) ^ k = 1 := by rw [← mul_pow]; norm_num

theorem cur_of (A : Bo (side M N) → ℝ) (p : Pl (side M N)) : cur (fun b => (A b : ℂ)) p = (1 / 5 : ℂ) ^ (N - h) * ((curr h A p : ℝ) : ℂ) := by
  unfold cur curr
  push_cast
  rw [← mul_assoc, pow5, one_mul]

theorem dvg_of (A : Bo (side M N) → ℝ) (x : Si (side M N)) : dvg (fun b => (A b : ℂ)) x = (1 / 5 : ℂ) ^ (N - h) * ((divr h A x : ℝ) : ℂ) := by
  unfold dvg divr
  push_cast
  rw [← mul_assoc, pow5, one_mul]

theorem lapA_of (f : Si (side M N) → ℝ) (x : Si (side M N)) : lapA 0 (fun x => (f x : ℂ)) x = (1 / 25 : ℂ) ^ (N - h) * ((lapS h f x : ℝ) : ℂ) := by
  unfold lapA lapS
  push_cast
  rw [← mul_assoc, pow25, one_mul]
  simp only [Pi.zero_apply, mul_zero, Complex.exp_zero, one_mul]

/-- a complex sum of products of real functions with factors, from the scalar product `ip`. -/
theorem sum_of_ip {ι : Type} [Fintype ι] (f g : ι → ℝ) (a b : ℂ) (H : ip N h f g = 0) : ∑ x, (a * ((f x : ℝ) : ℂ)) * (b * ((g x : ℝ) : ℂ)) = 0 := by
  have h1 : ∑ x, f x * g x = 0 := (mul_eq_zero.1 H).resolve_left (wt_pos N h).ne'
  have h2 : ((∑ x, f x * g x : ℝ) : ℂ) = 0 := by rw [h1]; simp
  push_cast at h2
  calc _ = a * b * ∑ x, ((f x : ℝ) : ℂ) * ((g x : ℝ) : ℂ) := by rw [mul_sum]; exact sum_congr rfl fun x _ => by ring
    _ = 0 := by rw [h2, mul_zero]

/-! ## real and imaginary parts -/

theorem re_im (z : ℂ) : z = (z.re : ℂ) + Complex.I * (z.im : ℂ) := by rw [mul_comm]; exact (Complex.re_add_im z).symm

theorem cur_split {n : ℕ} (β : Bo n → ℂ) (p : Pl n) : cur β p = cur (fun b => ((β b).re : ℂ)) p + Complex.I * cur (fun b => ((β b).im : ℂ)) p := by
  unfold cur
  linear_combination re_im (β (p.1, p.2.1.1)) + re_im (β (p.1 + ev n p.2.1.1, p.2.1.2)) - re_im (β (p.1 + ev n p.2.1.2, p.2.1.1)) - re_im (β (p.1, p.2.1.2))

theorem lapA_split {n : ℕ} (l : Si n → ℂ) (x : Si n) : lapA 0 l x = lapA 0 (fun x => ((l x).re : ℂ)) x + Complex.I * lapA 0 (fun x => ((l x).im : ℂ)) x := by
  unfold lapA
  simp only [Pi.zero_apply, mul_zero, Complex.exp_zero, one_mul]
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun μ _ => ?_
  have e1 := re_im (l x)
  have e2 := re_im (l (x + ev n μ))
  have e3 := re_im (l (x - ev n μ))
  linear_combination 2 * e1 - e2 - e3

/-- the average of the real part. -/
theorem Qr_re (hh : h ≤ N) {β : Bf M N} (hβ : Qb N h β = 0) : Qr h (fun b => (β b).re) = 0 := by
  have h1 : (fun b => (((β b).re : ℝ) : ℂ)) = (1 / 2 : ℂ) • (β + fun b => (starRingEnd ℂ) (β b)) := funext fun b => by
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Complex.add_conj]; push_cast; ring
  have h2 : Qb N h (fun b => (starRingEnd ℂ) (β b)) = 0 := by rw [AlP.Qb_conj β h hh, hβ]; funext b; simp
  funext e
  unfold Qr
  rw [h1, ← AlP.QbL_apply hh, map_smul, map_add, AlP.QbL_apply hh, AlP.QbL_apply hh, hβ, h2]
  simp

/-- the average of the imaginary part. -/
theorem Qr_im (hh : h ≤ N) {β : Bf M N} (hβ : Qb N h β = 0) : Qr h (fun b => (β b).im) = 0 := by
  have h1 : Qb N h ((-Complex.I) • β) = 0 := by rw [← AlP.QbL_apply hh, map_smul, AlP.QbL_apply hh, hβ, smul_zero]
  have h2 := Qr_re hh h1
  have h3 : (fun b => (((-Complex.I) • β) b).re) = fun b => (β b).im := funext fun b => by simp
  rwa [h3] at h2

/-- the block means of the two parts. -/
theorem mnS_re {l : Sc M N} (hl : ∀ y : Si (side M h), ∑ x ∈ univ.filter (fun x : Si (side M N) => prj N h x = y), l x = 0) : mnS h (fun x => (l x).re) = 0 := funext fun y => by
  unfold mnS
  rw [← Complex.re_sum, hl y]; simp
theorem mnS_im {l : Sc M N} (hl : ∀ y : Si (side M h), ∑ x ∈ univ.filter (fun x : Si (side M N) => prj N h x = y), l x = 0) : mnS h (fun x => (l x).im) = 0 := funext fun y => by
  unfold mnS
  rw [← Complex.im_sum, hl y]; simp

/-! ## the three clauses -/

section Sol
variable (S : Sol M N h)

theorem cl_avg (q : QbF) (hh : h ≤ N) (hK : IsUnit S.Km.det) (b' : Bo (side M h)) : Qb N h (fun b => (S.AJ (S.Jb b') b : ℂ)) = Pi.single b' 1 := funext fun e => by
  have h1 : (Qb N h (fun b => (S.AJ (S.Jb b') b : ℂ)) e).re = (Pi.single b' 1 : Bo (side M h) → ℝ) e := congrFun (S.Qr_Hb q hh hK b') e
  have h2 := AlP.Qb_im (fun b => (S.AJ (S.Jb b') b : ℂ)) (fun b => Complex.ofReal_im _) h hh e
  apply Complex.ext
  · rw [h1]; by_cases he : e = b'
    · subst he; simp
    · simp [Pi.single_eq_of_ne he]
  · rw [h2]; by_cases he : e = b'
    · subst he; simp
    · simp [Pi.single_eq_of_ne he]

/-- the Euler equation for a real test field with average 0. -/
theorem mini_real (q : QbF) (hh : h < N) (hT : IsUnit S.Tm.det) (J : Bo (side M h) → ℝ) {β : Bo (side M N) → ℝ} (hβ : Qr h β = 0) :
    ∑ p, cur (fun b => (S.AJ J b : ℂ)) p * cur (fun b => (β b : ℂ)) p = 0 := by
  have h1 := S.p3 q hh hT J β
  rw [hβ] at h1
  simp only [Pi.zero_apply, mul_zero, sum_const_zero, add_zero] at h1
  simp only [cur_of (h := h)]
  exact sum_of_ip _ _ _ _ h1

theorem cl_mini (q : QbF) (hh : h < N) (hT : IsUnit S.Tm.det) (J : Bo (side M h) → ℝ) (β : Bf M N) (hβ : Qb N h β = 0) :
    ∑ p, cur (fun b => (S.AJ J b : ℂ)) p * cur β p = 0 := by
  have h1 := mini_real S q hh hT J (Qr_re hh.le hβ)
  have h2 := mini_real S q hh hT J (Qr_im hh.le hβ)
  calc _ = ∑ p, cur (fun b => (S.AJ J b : ℂ)) p * cur (fun b => ((β b).re : ℂ)) p + Complex.I * ∑ p, cur (fun b => (S.AJ J b : ℂ)) p * cur (fun b => ((β b).im : ℂ)) p := by
        rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun p _ => by rw [cur_split β p]; ring
    _ = 0 := by rw [h1, h2]; simp

/-- the gauge condition for a real test function with block means 0. -/
theorem gauge_real (q : QbF) (hh : h < N) (hT : IsUnit S.Tm.det) (J : Bo (side M h) → ℝ) {l : Si (side M N) → ℝ} (hl : mnS h l = 0) :
    ∑ x, dvg (fun b => (S.AJ J b : ℂ)) x * lapA 0 (fun x => (l x : ℂ)) x = 0 := by
  have h1 := S.Y_lap hh.le (S.omJ J) hl
  rw [← S.p2 q hh hT J] at h1
  simp only [dvg_of (h := h), lapA_of (h := h)]
  exact sum_of_ip _ _ _ _ h1

theorem cl_gauge (q : QbF) (hh : h < N) (hT : IsUnit S.Tm.det) (J : Bo (side M h) → ℝ) (l : Sc M N)
    (hl : ∀ y : Si (side M h), ∑ x ∈ univ.filter (fun x : Si (side M N) => prj N h x = y), l x = 0) :
    ∑ x, dvg (fun b => (S.AJ J b : ℂ)) x * lapA 0 l x = 0 := by
  have h1 := gauge_real S q hh hT J (mnS_re hl)
  have h2 := gauge_real S q hh hT J (mnS_im hl)
  calc _ = ∑ x, dvg (fun b => (S.AJ J b : ℂ)) x * lapA 0 (fun x => ((l x).re : ℂ)) x + Complex.I * ∑ x, dvg (fun b => (S.AJ J b : ℂ)) x * lapA 0 (fun x => ((l x).im : ℂ)) x := by
        rw [mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun x _ => by rw [lapA_split l x]; ring
    _ = 0 := by rw [h1, h2]; simp

end Sol

end LanP

/-- **the algebraic clauses** of `IsLan` for the kernels `A = S.AJ (S.Jb b')`. -/
theorem lan : Lan := fun q M N h _ hh S hT hK b' =>
  ⟨LanP.cl_avg S q hh.le hK b', LanP.cl_mini S q hh hT (S.Jb b'), LanP.cl_gauge S q hh hT (S.Jb b')⟩

end LitG

end

end PaperLean

#print axioms PaperLean.LitG.lan
