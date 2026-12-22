import PaperAlgProof
import PaperEngProof
import PaperMinProof

/-!
# `EngLoc`: the energy of a critical configuration is a local function

The energy is used in the closed form `enC` (`EngCube`): one sum over the fine sites under the cube and one residual term at the cube.
Part 1: the bound `5000000 cD² 5^(-κ)` (the residual is bounded by the data and the composed mean, `MiP.dat_NB`, `MiP.mea_NB`). Part 2: the closed form is a differentiable function of the fields.
Part 3: gauge invariance. The Landau minimiser with the averages `5^(-κ) d lam` has curvature 0, so it is `d l` for a real function `l` of the finest lattice with the block means `lam`; the transform of `F` by `l` is critical with the data of `F'`,
it lies in the ball of uniqueness, so it is `F'`; and the closed form is invariant. Part 4: charge conjugation. Part 5: translations. Part 6: reality.
The core of part 3 is exported as `gaugeSol`: the fine gauge function is a linear function `Lam lam` of `lam`, and the two configurations differ by it.
-/

set_option autoImplicit false

open Finset
open scoped BigOperators Classical

namespace PaperLean

namespace ElP

noncomputable section

open MiP

variable {M N h : ℕ} [NeZero M] {s : Sys (Si (side M N))} {g δ Mc x₀ : ℝ} {K : GKer M N δ Mc}

/-! ## the closed form of the energy at a critical configuration -/

/-- critical for its own data. -/
def Cr [LamR] (K : GKer M N δ Mc) (h : ℕ) (x₀ : ℝ) (F : FF M N) : Prop := Crit K h x₀ F (F.dat h x₀) (F.dat' h x₀) (Qb N h F.α)

theorem mE_eq [LamR] (hh : h ≤ N) {F : FF M N} (hF : Cr K h x₀ F) (q : Si (side M h)) : mE h x₀ F q = enC h x₀ F (F.dat h x₀) (F.dat' h x₀) q :=
  engCube δ Mc M N h hh K x₀ F _ _ _ hF q

/-! ## part 1: the bound -/

theorem card_dir : Fintype.card HiggsIF.Dir2 = 3 := by decide

theorem sum_plaq {n : ℕ} [NeZero n] {E : Type} [AddCommMonoid E] (x : Si n) (f : Pl n → E) : ∑ p ∈ univ.filter (fun p : Pl n => p.1 = x), f p = ∑ d : HiggsIF.Dir2, f (x, d) := by
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  simp only
  rw [Finset.sum_eq_single x]
  · simp
  · intro b _ hb; simp [hb]
  · intro hx; exact absurd (mem_univ x) hx

theorem enD_NB [LamR] {F : s.Om → FF M N} {c : ℝ} (hc : 0 ≤ c) (hcL : lamHi * c ≤ 1) (hF : FBd N h s F c) (hx0 : 0 ≤ x₀) (hx : x₀ ≤ c * lu N h) (x : Si (side M N)) :
    s.NB x (fun ω => enD x₀ (F ω) x) (8 * c ^ 2 * lu N h ^ 4) := by
  have h0 := lu_pos (N := N) (h := h)
  have e1 : (1 / 5 : ℝ) ^ (N - h) = lu N h := rfl
  have e2 : (1 / 25 : ℝ) ^ (N - h) = lu N h ^ 2 := lu_sq
  have k1 : s.NB x (fun ω => 1 / 2 * ∑ μ : Fin 3, dif (F ω).α (F ω).ψ (x, μ) * dif (-(F ω).α) (F ω).ψ' (x, μ)) (3 / 2 * (c * lu N h ^ 2) ^ 2) := by
    have := (Sys.NB.sum univ (B := fun _ : Fin 3 => (c * lu N h ^ 2) * (c * lu N h ^ 2)) fun μ _ => (hF.dψ_le (x, μ)).mul (hF.dψ'_le (x, μ)) |>.mono (by rw [e2])).const_mul (1 / 2)
    refine this.mono (le_of_eq ?_)
    rw [Finset.sum_const, card_univ, Fintype.card_fin]
    have : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [this]; simp only [nsmul_eq_mul]; push_cast; ring
  have k2 : s.NB x (fun ω => lamR * ((F ω).ψ' x * (F ω).ψ x - (x₀ : ℂ) ^ 2) ^ 2) (1 / 2 * (c ^ 2 * lu N h ^ 4)) := by
    have b1 : s.NB x (fun _ => (x₀ : ℂ) ^ 2) ((c * lu N h) ^ 2) := (Sys.NB.const x ((x₀ : ℂ) ^ 2)).mono (by
      rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hx0]; gcongr)
    have := ((((hF.ψ'_le x).mul (hF.ψ_le x)).sub b1).pow 2).const_mul (lamR : ℂ)
    refine this.mono ?_
    rw [Complex.norm_real, Real.norm_of_nonneg lamR_pos.le, e1]
    have a1 : 8 * lamR ≤ lamHi ^ 2 := le_lamHi.trans (by nlinarith [one_le_lamHi])
    have a2 : (lamHi * c) ^ 2 ≤ 1 := pow_le_one₀ (mul_nonneg lamHi_pos.le hc) hcL
    have a3 : 0 ≤ c ^ 2 * lu N h ^ 4 := by positivity
    have a4 : 8 * lamR * c ^ 2 ≤ 1 := by
      have := mul_le_mul_of_nonneg_right a1 (sq_nonneg c)
      rw [mul_pow] at a2; linarith
    have a5 := mul_le_mul_of_nonneg_right a4 a3
    linarith
  have k3 : s.NB x (fun ω => 1 / 2 * ∑ p ∈ univ.filter (fun p : Pl (side M N) => p.1 = x), cur (F ω).α p ^ 2) (6 * (c * lu N h ^ 2) ^ 2) := by
    have h1 : ∀ d : HiggsIF.Dir2, s.NB x (fun ω => cur (F ω).α (x, d)) (2 * (c * lu N h ^ 2)) := fun d => by
      have := (hF.dα_le (x, d.1.2) d.1.1).sub (hF.dα_le (x, d.1.1) d.1.2)
      rw [e2] at this
      refine (this.congr fun ω => ?_).mono (le_of_eq (by ring))
      simp only [cur]; ring
    have := (Sys.NB.sum univ (B := fun _ : HiggsIF.Dir2 => (2 * (c * lu N h ^ 2)) ^ 2) fun d _ => (h1 d).pow 2).const_mul (1 / 2)
    refine (this.congr fun ω => by rw [sum_plaq]).mono (le_of_eq ?_)
    rw [Finset.sum_const, card_univ, card_dir]
    have : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [this]; simp only [nsmul_eq_mul]; push_cast; ring
  refine ((k1.add k2).add k3).mono ?_
  exact le_of_eq (by ring)

theorem pin_half (κ : ℕ) : 0 ≤ pin κ / 2 ∧ pin κ / 2 ≤ 1 := by
  rcases Nat.eq_zero_or_pos κ with rfl | hκ
  · rw [EnG.pin_zero]; norm_num
  · have := pin_bd hκ; constructor <;> linarith

theorem enC_NB [LamR] (hs : SysH N h g s) (hg : 0 ≤ g) (hg1 : g ≤ 1) (hh : h ≤ N) {F : s.Om → FF M N} {c : ℝ} (hc : 0 ≤ c) (hcL : 70000 * (lamHi * c) ≤ 1) (hE : ∀ ω, Cr K h x₀ (F ω)) (hF : FBd N h s F c)
    (hx0 : 0 ≤ x₀) (hx : x₀ * 5 ^ (N - h) ≤ c) (x : Si (side M N)) :
    s.NB x (fun ω => enC h x₀ (F ω) ((F ω).dat h x₀) ((F ω).dat' h x₀) (prj N h x)) (5000000 * c ^ 2 * lu N h) := by
  have hcl0 := mul_nonneg lamHi_pos.le hc
  have hcl1 := le_mul_of_one_le_left hc one_le_lamHi
  have hc1 : 70000 * c ≤ 1 := by linarith
  have h0 := lu_pos (N := N) (h := h)
  have hL := lu_mul (N := N) (h := h)
  have hx' : x₀ ≤ c * lu N h := by
    calc x₀ = x₀ * 5 ^ (N - h) * lu N h := by rw [mul_assoc, mul_comm (5 ^ (N - h) : ℝ), hL, mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_right hx h0.le
  have hv := of_fbd hs hg hg1 hh hc (by linarith) hF
  obtain ⟨hψ, hψ', hα⟩ := nV_iff.1 hv
  obtain ⟨hζ, hζ', -⟩ := nD_iff.1 (dat_NB hs hg hg1 hh K (d := fun ω => ((F ω).dat h x₀, (F ω).dat' h x₀, Qb N h (F ω).α)) (by positivity) (by linarith) hx0 (hx.trans (by linarith)) hv hE)
  have m1 := mea_NB hs hg hg1 hh (by positivity) (by linarith) hα hψ.f x
  have m2 := mea_NB hs hg hg1 hh (by positivity) (by linarith) hα.neg hψ'.f x
  have r1 := (hζ x).sub m1
  have r2 := (hζ' x).sub m2
  have t1 : s.NB x (fun ω => ∑ x' ∈ MiP.fib N h (prj N h x), enD x₀ (F ω) x') (24 * c ^ 2 * lu N h) := by
    have := Sys.NB.sum (MiP.fib N h (prj N h x)) (B := fun _ => 3 * (8 * c ^ 2 * lu N h ^ 4)) fun x' hy => mvb hs hg hg1 hh (mem_fib.1 hy) (enD_NB hc (by linarith) hF hx0 hx' x')
    refine this.mono (le_of_eq ?_)
    rw [Finset.sum_const, card_fib hh, nsmul_eq_mul]
    have e5 : (125 : ℝ) ^ (N - h) = (5 ^ (N - h)) ^ 3 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    push_cast
    rw [e5]
    calc _ = 24 * c ^ 2 * lu N h * (lu N h * 5 ^ (N - h)) ^ 3 := by ring
      _ = _ := by rw [hL]; ring
  have t2 := (r1.mul r2).const_mul ((pin (N - h) / 2 * 5 ^ (N - h) : ℝ) : ℂ)
  refine (t1.add t2).mono ?_
  have hp := pin_half (N - h)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hp.1 (by positivity))]
  have e6 : pin (N - h) / 2 * 5 ^ (N - h) * ((300 * (7 * c) * lu N h + 9 * (7 * c) * lu N h) * (300 * (7 * c) * lu N h + 9 * (7 * c) * lu N h)) = pin (N - h) / 2 * (4678569 * c ^ 2 * lu N h) := by
    calc _ = pin (N - h) / 2 * (4678569 * c ^ 2 * lu N h) * (lu N h * 5 ^ (N - h)) := by ring
      _ = _ := by rw [hL, mul_one]
  rw [e6]
  have h7 : 0 ≤ c ^ 2 * lu N h := by positivity
  nlinarith [mul_le_mul_of_nonneg_right hp.2 (by positivity : (0 : ℝ) ≤ 4678569 * c ^ 2 * lu N h)]

/-! ## part 2: the energy is a holomorphic function of the fields -/

theorem dat_diff [LamR] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (x₀ : ℝ) {α : E → Bf M N} (hα : Differentiable ℂ α) {ψ ψ' : E → Sc M N} (hψ : Differentiable ℂ ψ) (hψ' : Differentiable ℂ ψ')
    (y : Si (side M h)) : Differentiable ℂ fun p => PaperLean.dat N h x₀ (α p) (ψ p) (ψ' p) y := by
  refine mea_diff hα (ψ := fun p x => ψ p x + ((25 : ℝ) ^ (N - h) / pin (N - h) : ℝ) * (lapA (α p) (ψ p) x + 4 * lamR * (ψ' p x * ψ p x - (x₀ : ℂ) ^ 2) * ψ p x)) (differentiable_pi.2 fun x => ?_) y
  unfold lapA; fun_prop

theorem enD_diff [LamR] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (x₀ : ℝ) {α : E → Bf M N} (hα : Differentiable ℂ α) {ψ ψ' : E → Sc M N} (hψ : Differentiable ℂ ψ) (hψ' : Differentiable ℂ ψ')
    (x : Si (side M N)) : Differentiable ℂ fun p => enD x₀ ⟨ψ p, ψ' p, α p⟩ x := by
  have h1 : Differentiable ℂ fun p => ∑ μ : Fin 3, dif (α p) (ψ p) (x, μ) * dif (-(α p)) (ψ' p) (x, μ) := by
    simp only [dif, Pi.neg_apply]; fun_prop
  have h2 : Differentiable ℂ fun p => ∑ q ∈ univ.filter (fun q : Pl (side M N) => q.1 = x), cur (α p) q ^ 2 := by
    simp only [cur]; fun_prop
  have h3 : Differentiable ℂ fun p => (ψ' p x * ψ p x - (x₀ : ℂ) ^ 2) ^ 2 := by fun_prop
  exact ((h1.const_mul _).add (h3.const_mul _)).add (h2.const_mul _)

theorem enC_diff [LamR] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (x₀ : ℝ) {α : E → Bf M N} (hα : Differentiable ℂ α) {ψ ψ' : E → Sc M N} (hψ : Differentiable ℂ ψ) (hψ' : Differentiable ℂ ψ')
    (q : Si (side M h)) : Differentiable ℂ fun p => enC h x₀ ⟨ψ p, ψ' p, α p⟩ (PaperLean.dat N h x₀ (α p) (ψ p) (ψ' p)) (PaperLean.dat N h x₀ (-(α p)) (ψ' p) (ψ p)) q := by
  have hα' : Differentiable ℂ fun p => -(α p) := by fun_prop
  have d1 := dat_diff (h := h) x₀ hα hψ hψ' q
  have d2 := dat_diff (h := h) x₀ hα' hψ' hψ q
  have m1 := mea_diff (h := h) hα hψ q
  have m2 := mea_diff (h := h) hα' hψ' q
  exact Differentiable.add (Differentiable.fun_sum fun x _ => enD_diff x₀ hα hψ hψ' x) (((d1.sub m1).mul (d2.sub m2)).const_mul _)

theorem mE_hol [LamR] (hh : h ≤ N) {n : ℕ} {U : Set (Fin n → ℂ)} {F : (Fin n → ℂ) → FF M N} (hE : ∀ z ∈ U, Cr K h x₀ (F z))
    (h1 : ∀ x, DifferentiableOn ℂ (fun z => (F z).ψ x) U ∧ DifferentiableOn ℂ (fun z => (F z).ψ' x) U) (h2 : ∀ b, DifferentiableOn ℂ (fun z => (F z).α b) U) (q : Si (side M h)) :
    DifferentiableOn ℂ (fun z => mE h x₀ (F z) q) U := by
  have hv : DifferentiableOn ℂ (fun z => ofF (F z)) U :=
    (differentiableOn_pi.2 fun x => (h1 x).1).prodMk ((differentiableOn_pi.2 fun x => (h1 x).2).prodMk (differentiableOn_pi.2 h2))
  have hα : Differentiable ℂ fun v : Vc M N => v.2.2 := by fun_prop
  have hψ : Differentiable ℂ fun v : Vc M N => v.1 := by fun_prop
  have hψ' : Differentiable ℂ fun v : Vc M N => v.2.1 := by fun_prop
  refine ((enC_diff (h := h) x₀ hα hψ hψ' q).comp_differentiableOn hv).congr fun z hz => ?_
  rw [mE_eq hh (hE z hz)]; rfl

/-! ## part 4: charge conjugation -/

theorem dat_conj [LamR] (F : FF M N) (i : ℕ) (x₀ : ℝ) : F.conj.dat i x₀ = F.dat' i x₀ := rfl
theorem dat'_conj [LamR] (F : FF M N) (i : ℕ) (x₀ : ℝ) : F.conj.dat' i x₀ = F.dat i x₀ := by
  show PaperLean.dat N i x₀ (- -F.α) F.ψ F.ψ' = PaperLean.dat N i x₀ F.α F.ψ F.ψ'
  rw [neg_neg]

theorem cur_neg {n : ℕ} (α : Bo n → ℂ) (p : Pl n) : cur (-α) p = -cur α p := by simp only [cur, Pi.neg_apply]; ring

theorem enD_conj [LamR] (x₀ : ℝ) (F : FF M N) (x : Si (side M N)) : enD x₀ F.conj x = enD x₀ F x := by
  show 1 / 2 * ∑ μ : Fin 3, dif (-F.α) F.ψ' (x, μ) * dif (- -F.α) F.ψ (x, μ) + lamR * (F.ψ x * F.ψ' x - (x₀ : ℂ) ^ 2) ^ 2 + 1 / 2 * ∑ p ∈ univ.filter (fun p : Pl (side M N) => p.1 = x), cur (-F.α) p ^ 2 = _
  simp only [neg_neg, cur_neg, neg_sq]
  unfold enD
  rw [mul_comm (F.ψ x)]
  simp only [mul_comm (dif (-F.α) F.ψ' _)]

theorem mE_conj [LamR] (x₀ : ℝ) (F : FF M N) (q : Si (side M h)) : mE h x₀ F.conj q = mE h x₀ F q := by
  unfold mE
  simp only [enD_conj, dat_conj, dat'_conj]
  refine congrArg (HAdd.hAdd _) ?_
  refine sum_congr rfl fun i _ => sum_congr rfl fun y _ => ?_
  show (5 : ℂ) ^ (N - i) * (rsd N i (-F.α) _ _ y * rsd N i (- -F.α) _ _ y) = (5 : ℂ) ^ (N - i) * (rsd N i F.α _ _ y * rsd N i (-F.α) _ _ y)
  rw [neg_neg, mul_comm (rsd N i (-F.α) _ _ y)]

/-! ## part 6: real configurations -/

theorem dat_cj [LamR] (x₀ : ℝ) (α : Bf M N) (ψ ψ' : Sc M N) (y : Si (side M h)) : (starRingEnd ℂ) (PaperLean.dat N h x₀ α ψ ψ' y) = PaperLean.dat N h x₀ (-cj α) (cj ψ) (cj ψ') y := by
  unfold PaperLean.dat
  rw [mea_cj]
  congr 1
  funext x
  simp only [cj_apply, map_add, map_mul, map_sub, map_pow, lapA_cj, Complex.conj_ofReal, map_div₀, map_one, cj_ofNat]

theorem dif_cj {n : ℕ} (α : Bo n → ℂ) (ψ : Si n → ℂ) (b : Bo n) : (starRingEnd ℂ) (dif α ψ b) = dif (-cj α) (cj ψ) b := by
  simp only [dif, map_sub, map_mul, cj_exp, cj_apply, Pi.neg_apply, exn]

theorem enC_real [LamR] {F : FF M N} (hR : F.Real) (q : Si (side M h)) : (enC h x₀ F (F.dat h x₀) (F.dat' h x₀) q).im = 0 := by
  have hα : cj F.α = F.α := funext fun b => Complex.conj_eq_iff_im.2 (hR.2 b)
  have hψ : cj F.ψ = F.ψ' := funext fun x => (hR.1 x).symm
  have hψ' : cj F.ψ' = F.ψ := by rw [← hψ, cj_cj]
  have hψa : ∀ x, (starRingEnd ℂ) (F.ψ x) = F.ψ' x := fun x => (hR.1 x).symm
  have hψb : ∀ x, (starRingEnd ℂ) (F.ψ' x) = F.ψ x := fun x => congrFun hψ' x
  have hαa : ∀ b, (starRingEnd ℂ) (F.α b) = F.α b := fun b => congrFun hα b
  have hnα : cj (-F.α) = -F.α := by funext b; simp only [cj_apply, Pi.neg_apply, map_neg, hαa]
  have d1 : (starRingEnd ℂ) (F.dat h x₀ q) = F.dat' h x₀ q := by
    show (starRingEnd ℂ) (PaperLean.dat N h x₀ F.α F.ψ F.ψ' q) = PaperLean.dat N h x₀ (-F.α) F.ψ' F.ψ q
    rw [dat_cj, hα, hψ, hψ']
  have d2 : (starRingEnd ℂ) (F.dat' h x₀ q) = F.dat h x₀ q := by rw [← d1, Complex.conj_conj]
  have m1 : (starRingEnd ℂ) (mea N h F.α F.ψ q) = mea N h (-F.α) F.ψ' q := by rw [mea_cj, hα, hψ]
  have m2 : (starRingEnd ℂ) (mea N h (-F.α) F.ψ' q) = mea N h F.α F.ψ q := by rw [← m1, Complex.conj_conj]
  have f1 : ∀ b, (starRingEnd ℂ) (dif F.α F.ψ b) = dif (-F.α) F.ψ' b := fun b => by rw [dif_cj, hα, hψ]
  have f2 : ∀ b, (starRingEnd ℂ) (dif (-F.α) F.ψ' b) = dif F.α F.ψ b := fun b => by rw [← f1, Complex.conj_conj]
  have c1 : ∀ p, (starRingEnd ℂ) (cur F.α p) = cur F.α p := fun p => by simp only [cur, map_sub, map_add, hαa]
  refine Complex.conj_eq_iff_im.1 ?_
  have e1 : ∀ x, (starRingEnd ℂ) (enD x₀ F x) = enD x₀ F x := fun x => by
    unfold enD
    simp only [map_add, map_mul, map_sum, map_sub, map_pow, map_div₀, map_one, cj_ofNat, Complex.conj_ofReal, f1, f2, c1, hψa, hψb]
    rw [mul_comm (F.ψ x)]
    simp only [mul_comm (dif (-F.α) F.ψ' _)]
  unfold enC
  rw [map_add, map_sum, map_mul, map_mul, map_sub, map_sub, d1, d2, m1, m2, Complex.conj_ofReal]
  simp only [e1]
  rw [mul_comm (F.dat' h x₀ q - _)]

end

end ElP

namespace ElP

noncomputable section

open MiP

variable {M N h : ℕ} [NeZero M] {s : Sys (Si (side M N))} {g δ Mc x₀ : ℝ} {K : GKer M N δ Mc}

/-! ## part 3: gauge transformations of the finest lattice -/

/-- the gauge transform of a configuration by a function `l` of the finest lattice. -/
def gsc {n : ℕ} (l : Si n → ℂ) (ψ : Si n → ℂ) : Si n → ℂ := fun x => Complex.exp (-Complex.I * l x) * ψ x
def gtr (F : FF M N) (l : Sc M N) : FF M N := ⟨gsc l F.ψ, gsc (-l) F.ψ', F.α + AlP.gr l⟩

theorem gr_neg {n : ℕ} (l : Si n → ℂ) : AlP.gr (-l) = -AlP.gr l := by funext b; simp only [AlP.gr, Pi.neg_apply]; ring
theorem neg_gr {n : ℕ} (α : Bo n → ℂ) (l : Si n → ℂ) : -(α + AlP.gr l) = -α + AlP.gr (-l) := by rw [gr_neg, neg_add]
theorem gsc_neg {n : ℕ} (l ψ : Si n → ℂ) (x : Si n) : gsc (-l) ψ x = Complex.exp (Complex.I * l x) * ψ x := by simp only [gsc, Pi.neg_apply, neg_mul_neg]
theorem Mn_neg (hh : h ≤ N) (l : Sc M N) : AlP.Mn N h (-l) = -AlP.Mn N h l := by
  funext y; rw [Pi.neg_apply, AlP.Mn_eq _ _ hh, AlP.Mn_eq _ _ hh]; simp only [Pi.neg_apply, sum_neg_distrib, mul_neg]

theorem e1 (a b c : ℂ) : Complex.exp (Complex.I * (a + (b - c))) * Complex.exp (-Complex.I * b) = Complex.exp (-Complex.I * c) * Complex.exp (Complex.I * a) := by
  rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
theorem e2 (a b c : ℂ) : Complex.exp (-Complex.I * (a + (b - c))) * Complex.exp (-Complex.I * c) = Complex.exp (-Complex.I * b) * Complex.exp (-Complex.I * a) := by
  rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring

theorem dif_gt {n : ℕ} (α : Bo n → ℂ) (ψ l : Si n → ℂ) (b : Bo n) : dif (α + AlP.gr l) (gsc l ψ) b = Complex.exp (-Complex.I * l b.1) * dif α ψ b := by
  simp only [dif, gsc, Pi.add_apply, AlP.gr]
  linear_combination ψ (b.1 + ev n b.2) * e1 (α b) (l (b.1 + ev n b.2)) (l b.1)

theorem lapA_gt {n : ℕ} (α : Bo n → ℂ) (ψ l : Si n → ℂ) (x : Si n) : lapA (α + AlP.gr l) (gsc l ψ) x = Complex.exp (-Complex.I * l x) * lapA α ψ x := by
  unfold lapA
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  simp only [gsc, Pi.add_apply, AlP.gr, sub_add_cancel]
  linear_combination -ψ (x + ev n μ) * e1 (α (x, μ)) (l (x + ev n μ)) (l x) - ψ (x - ev n μ) * e2 (α (x - ev n μ, μ)) (l x) (l (x - ev n μ))

theorem cur_gt {n : ℕ} (α : Bo n → ℂ) (l : Si n → ℂ) (p : Pl n) : cur (α + AlP.gr l) p = cur α p := by
  have := AlP.cur_gr l p
  simp only [cur, Pi.add_apply] at this ⊢
  linear_combination this

theorem th_gt (hh : h ≤ N) (α : Bf M N) (l : Sc M N) (x : Si (side M N)) : th N h (α + AlP.gr l) x = th N h α x + (l x - AlP.Mn N h l (prj N h x)) := by
  rw [← AlP.thL_apply hh, map_add, AlP.thL_apply, AlP.thL_apply, AlP.th_gr _ _ _ hh]

theorem mea_gt (hh : h ≤ N) (α : Bf M N) (ψ l : Sc M N) (y : Si (side M h)) : mea N h (α + AlP.gr l) (gsc l ψ) y = Complex.exp (-Complex.I * AlP.Mn N h l y) * mea N h α ψ y := by
  unfold mea
  rw [mul_left_comm]
  refine congrArg _ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [th_gt hh, (Finset.mem_filter.1 hx).2]
  simp only [gsc]
  linear_combination ψ x * e1 (th N h α x) (l x) (AlP.Mn N h l y)

theorem e3 (a : ℂ) : Complex.exp (-Complex.I * a) * Complex.exp (Complex.I * a) = 1 := by rw [← Complex.exp_add]; simp

theorem eqS_gt [LamR] (hh : h ≤ N) (α : Bf M N) (ψ ψ' l : Sc M N) (ζ : Sc M h) (x : Si (side M N)) :
    eqS h x₀ (α + AlP.gr l) (gsc l ψ) (gsc (-l) ψ') (gsc (AlP.Mn N h l) ζ) x = Complex.exp (-Complex.I * l x) * eqS h x₀ α ψ ψ' ζ x := by
  unfold eqS
  rw [lapA_gt, th_gt hh, mea_gt hh, gsc_neg]
  simp only [gsc]
  linear_combination ((pin (N - h) * (1 / 25 : ℝ) ^ (N - h) : ℝ) : ℂ) * (mea N h α ψ (prj N h x) - ζ (prj N h x)) * e2 (th N h α x) (l x) (AlP.Mn N h l (prj N h x)) +
    4 * (lamR : ℂ) * ψ' x * ψ x * Complex.exp (-Complex.I * l x) * ψ x * e3 (l x)

theorem e4 (a b c : ℂ) : Complex.exp (Complex.I * b) * Complex.exp (Complex.I * (a + (c - b))) * Complex.exp (-Complex.I * c) = Complex.exp (Complex.I * a) := by
  rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
theorem e5 (a b c : ℂ) : Complex.exp (-Complex.I * b) * Complex.exp (-Complex.I * (a + (c - b))) * Complex.exp (Complex.I * c) = Complex.exp (-Complex.I * a) := by
  rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring

theorem mea_gt' (hh : h ≤ N) (α : Bf M N) (ψ' l : Sc M N) (y : Si (side M h)) : mea N h (-(α + AlP.gr l)) (gsc (-l) ψ') y = Complex.exp (Complex.I * AlP.Mn N h l y) * mea N h (-α) ψ' y := by
  rw [neg_gr, mea_gt hh, Mn_neg hh, Pi.neg_apply, neg_mul_neg]

theorem curJ_gt (hh : h ≤ N) (F : FF M N) (l : Sc M N) (ζ ζ' : Sc M h) (e : Bo (side M N)) :
    curJ h (gtr F l) (gsc (AlP.Mn N h l) ζ) (gsc (-AlP.Mn N h l) ζ') e = curJ h F ζ ζ' e := by
  unfold curJ
  show 1 / (2 * Complex.I) * (gsc (-l) F.ψ' e.1 * Complex.exp (Complex.I * (F.α + AlP.gr l) e) * gsc l F.ψ (e.1 + ev _ e.2) - gsc l F.ψ e.1 * Complex.exp (-Complex.I * (F.α + AlP.gr l) e) * gsc (-l) F.ψ' (e.1 + ev _ e.2)) +
    (pin (N - h) * (1 / 25 : ℝ) ^ (N - h) : ℝ) / (2 * Complex.I) * ∑ x, th N h (Pi.single e 1) x *
      ((gsc (-AlP.Mn N h l) ζ' (prj N h x) - mea N h (-(F.α + AlP.gr l)) (gsc (-l) F.ψ') (prj N h x)) * Complex.exp (Complex.I * th N h (F.α + AlP.gr l) x) * gsc l F.ψ x -
        (gsc (AlP.Mn N h l) ζ (prj N h x) - mea N h (F.α + AlP.gr l) (gsc l F.ψ) (prj N h x)) * Complex.exp (-Complex.I * th N h (F.α + AlP.gr l) x) * gsc (-l) F.ψ' x) = _
  refine congrArg₂ (· + ·) ?_ ?_
  · refine congrArg _ ?_
    rw [gsc_neg, gsc_neg]
    simp only [gsc, Pi.add_apply, AlP.gr]
    linear_combination F.ψ' e.1 * F.ψ (e.1 + ev _ e.2) * e4 (F.α e) (l e.1) (l (e.1 + ev _ e.2)) - F.ψ e.1 * F.ψ' (e.1 + ev _ e.2) * e5 (F.α e) (l e.1) (l (e.1 + ev _ e.2))
  · refine congrArg _ (Finset.sum_congr rfl fun x _ => congrArg _ ?_)
    rw [mea_gt hh, mea_gt' hh, th_gt hh, gsc_neg, gsc_neg]
    simp only [gsc]
    linear_combination (ζ' (prj N h x) - mea N h (-F.α) F.ψ' (prj N h x)) * F.ψ x * e4 (th N h F.α x) (AlP.Mn N h l (prj N h x)) (l x) -
      (ζ (prj N h x) - mea N h F.α F.ψ (prj N h x)) * F.ψ' x * e5 (th N h F.α x) (AlP.Mn N h l (prj N h x)) (l x)

theorem e6 (a : ℂ) (u v : ℂ) : (Complex.exp (-Complex.I * a) * u) * (Complex.exp (Complex.I * a) * v) = u * v := by linear_combination u * v * e3 a

theorem enC_gt [LamR] (hh : h ≤ N) (F : FF M N) (l : Sc M N) (ζ ζ' : Sc M h) (q : Si (side M h)) :
    enC h x₀ (gtr F l) (gsc (AlP.Mn N h l) ζ) (gsc (-AlP.Mn N h l) ζ') q = enC h x₀ F ζ ζ' q := by
  have hD : ∀ x, enD x₀ (gtr F l) x = enD x₀ F x := fun x => by
    show 1 / 2 * ∑ μ : Fin 3, dif (F.α + AlP.gr l) (gsc l F.ψ) (x, μ) * dif (-(F.α + AlP.gr l)) (gsc (-l) F.ψ') (x, μ) + lamR * (gsc (-l) F.ψ' x * gsc l F.ψ x - (x₀ : ℂ) ^ 2) ^ 2 +
      1 / 2 * ∑ p ∈ univ.filter (fun p : Pl (side M N) => p.1 = x), cur (F.α + AlP.gr l) p ^ 2 = _
    unfold enD
    simp only [cur_gt, neg_gr, dif_gt, gsc_neg, Pi.neg_apply, neg_mul_neg, e6]
    simp only [gsc]
    rw [mul_comm (Complex.exp (Complex.I * l x) * F.ψ' x), e6, mul_comm (F.ψ x)]
  unfold enC
  simp only [hD]
  refine congrArg (HAdd.hAdd _) (congrArg _ ?_)
  show (gsc (AlP.Mn N h l) ζ q - mea N h (F.α + AlP.gr l) (gsc l F.ψ) q) * (gsc (-AlP.Mn N h l) ζ' q - mea N h (-(F.α + AlP.gr l)) (gsc (-l) F.ψ') q) = _
  rw [mea_gt hh, mea_gt' hh, gsc_neg]
  simp only [gsc]
  rw [← mul_sub, ← mul_sub, e6]

theorem crit_gt [LamR] (hh : h < N) {F : FF M N} {ζ ζ' : Sc M h} {a b : Bf M h} (hF : Crit K h x₀ F ζ ζ' a) (l : Sc M N) (hb : K.HH h b = AlP.gr l) :
    Crit K h x₀ (gtr F l) (gsc (AlP.Mn N h l) ζ) (gsc (-AlP.Mn N h l) ζ') (a + b) where
  avg := by
    show Qb N h (F.α + AlP.gr l) = a + b
    rw [← AlP.QbL_apply hh.le, map_add, AlP.QbL_apply, AlP.QbL_apply, hF.avg, ← hb, MiP.Qb_HH K hh.le]
  top e := absurd e hh.ne
  sca _ x := by
    have h1 := hF.sca hh x
    constructor
    · show eqS h x₀ (F.α + AlP.gr l) (gsc l F.ψ) (gsc (-l) F.ψ') (gsc (AlP.Mn N h l) ζ) x = 0
      rw [eqS_gt hh.le, h1.1, mul_zero]
    · show eqS h x₀ (-(F.α + AlP.gr l)) (gsc (-l) F.ψ') (gsc l F.ψ) (gsc (-AlP.Mn N h l) ζ') x = 0
      have := eqS_gt (x₀ := x₀) hh.le (-F.α) F.ψ' F.ψ (-l) ζ' x
      rw [neg_neg, Mn_neg hh.le] at this
      rw [neg_gr, this, h1.2, mul_zero]
  lnd e := by
    have h1 : curJ h (gtr F l) (gsc (AlP.Mn N h l) ζ) (gsc (-AlP.Mn N h l) ζ') = curJ h F ζ ζ' := funext fun e => curJ_gt hh.le F l ζ ζ' e
    rw [h1]
    show F.α e + AlP.gr l e = _
    rw [hF.lnd e, ← hb, ← AlP.HHL_apply K h (a + b), map_add, Pi.add_apply, AlP.HHL_apply, AlP.HHL_apply]; ring

/-! ### the gauge function of the finest lattice over a gauge function of the height `h` -/

theorem Mn_re (hh : h ≤ N) (f : Sc M N) (y : Si (side M h)) : AlP.Mn N h (fun x => ((f x).re : ℂ)) y = ((AlP.Mn N h f y).re : ℂ) := by
  rw [AlP.Mn_eq _ _ hh, AlP.Mn_eq _ _ hh]
  have : (1 / 125 : ℂ) ^ (N - h) = (((1 / 125 : ℝ) ^ (N - h) : ℝ) : ℂ) := by push_cast; rfl
  rw [this, Complex.re_ofReal_mul, Complex.re_sum]; push_cast; rfl

theorem ex_lam (K : GKer M N δ Mc) (hh : h ≤ N) (lam : Si (side M h) → ℝ) : ∃ l : Si (side M N) → ℝ, AlP.Mn N h (fun x => (l x : ℂ)) = (fun y => (lam y : ℂ)) ∧
    K.HH h (fun b => (1 / 5 : ℂ) ^ (N - h) * AlP.gr (fun y => (lam y : ℂ)) b) = AlP.gr (fun x => (l x : ℂ)) := by
  set L : Sc M h := fun y => (lam y : ℂ) with hL
  set B : Bf M h := fun b => (1 / 5 : ℂ) ^ (N - h) * AlP.gr L b with hB
  set L0 : Sc M N := fun x => L (prj N h x) with hL0
  have hQ : Qb N h (AlP.gr L0) = B := by rw [AlP.Qb_gr _ _ hh, hL0, AlP.Mn_lift hh]
  have hA := AlP.lan_HH K hh B
  set A := K.HH h B with hAdef
  have hD0 : Qb N h (A - AlP.gr L0) = 0 := by rw [← AlP.QbL_apply hh, map_sub, AlP.QbL_apply, AlP.QbL_apply, hQ, hA.avg, sub_self]
  have hcD : ∀ p, cur (A - AlP.gr L0) p = cur A p := fun p => by
    have := AlP.cur_gr L0 p
    simp only [cur, Pi.sub_apply] at this ⊢
    linear_combination -this
  have hcA : ∀ p, cur A p = 0 := by
    refine AlP.zero_of_sq _ ?_
    have h1 := hA.mini (fun b => (starRingEnd ℂ) ((A - AlP.gr L0) b)) (by rw [AlP.Qb_conj _ h hh, hD0]; funext b; simp)
    rw [← h1]
    refine sum_congr rfl fun p _ => ?_
    rw [← hcD p]
    congr 1
    simp only [cur, map_sub, map_add]
  obtain ⟨l₁, hl, hD⟩ := AlP.closed_gr K h hh _ hD0 fun p => by rw [hcD, hcA]
  have hAg : A = AlP.gr (L0 + l₁) := by rw [AlP.gr_add, ← hD]; abel
  have hM : AlP.Mn N h (L0 + l₁) = L := by rw [AlP.Mn_add hh, hl, add_zero, hL0, AlP.Mn_lift hh]
  have hBr : cj B = B := by
    funext b
    simp only [hB, cj_apply, AlP.gr, hL, map_mul, map_pow, map_sub, Complex.conj_ofReal, map_div₀, map_one, cj_ofNat]
  have hAr : ∀ b, ((A b).re : ℂ) = A b := fun b => by
    refine Complex.conj_eq_iff_re.1 ?_
    rw [hAdef, HH_cj, hBr]
  refine ⟨fun x => ((L0 + l₁) x).re, ?_, ?_⟩
  · funext y
    rw [Mn_re hh, hM]
    simp only [hL, Complex.ofReal_re]
  · funext b
    rw [← hAr b, hAg]
    simp only [AlP.gr, Complex.sub_re, Complex.ofReal_sub]

end

end ElP

namespace ElP

noncomputable section

open MiP

variable {M N h : ℕ} [NeZero M] {δ Mc x₀ : ℝ} {K : GKer M N δ Mc}

/-! ### the bounds of the transformed configuration, invariance of the energy -/

theorem nb_pt {Q : Type} (q : Q) {c : ℂ} {B : ℝ} (h : ‖c‖ ≤ B) : (SysPt Q).NB q (fun _ => c) B := (Sys.NB.const q c).mono h
theorem pt_norm {Q : Type} {q : Q} {c : ℂ} {B : ℝ} (h : (SysPt Q).NB q (fun _ => c) B) : ‖c‖ ≤ B := h.norm_le (fun _ => ())

theorem exp1 (r : ℝ) : ‖Complex.exp (-Complex.I * (r : ℂ))‖ = 1 := by rw [Complex.norm_exp]; simp

theorem gt_bd [LamR] (hδ : 0 < δ) (hMc : 0 ≤ Mc) (hh : h < N) {c c₀ : ℝ} (hc : 0 ≤ c) (hcL : 2100000 * (lamHi * c) ≤ 1) (hcc : c ≤ c₀) (hcK : (9 * cK δ Mc + 4200000 * cK δ Mc ^ 3) * c ≤ c₀) (hx0 : 0 ≤ x₀)
    (hx : x₀ * 5 ^ (N - h) ≤ c) {F F' : FF M N} (hF : Cr K h x₀ F) (hFb : FBd N h (SysPt _) (fun _ => F) c) (hFb' : FBd N h (SysPt _) (fun _ => F') c) (l : Si (side M N) → ℝ)
    (hα : ∀ b, F.α b + AlP.gr (fun x => (l x : ℂ)) b = K.HH h (Qb N h F'.α) b - K.DD h (curJ h F (F.dat h x₀) (F.dat' h x₀)) b) :
    FBd N h (SysPt _) (fun _ => gtr F (fun x => (l x : ℂ))) c₀ := by
  have hcl0 := mul_nonneg lamHi_pos.le hc
  have hcl1 := le_mul_of_one_le_left hc one_le_lamHi
  have hc1 : 2100000 * c ≤ 1 := by linarith
  have h0 := lu_pos (N := N) (h := h)
  have hL := lu_mul (N := N) (h := h)
  have hs : SysH N h 0 (SysPt (Si (side M N))) := sysPt_H le_rfl
  have hgδ : (0 : ℝ) ≤ δ / 2 := by linarith
  have hck := cK_nonneg (δ := δ) hMc
  have hv := of_fbd hs le_rfl zero_le_one hh.le hc (by linarith) hFb
  obtain ⟨hζ, hζ', -⟩ := nD_iff.1 (dat_NB hs le_rfl zero_le_one hh.le K (d := fun _ => (F.dat h x₀, F.dat' h x₀, Qb N h F.α)) (by positivity) (by linarith) hx0 (hx.trans (by linarith)) hv fun _ => hF)
  obtain ⟨hψ, hψ', hα1⟩ := nV_iff.1 (hv.mono (fun j => (nV_scl j).1) (by linarith : 7 * c ≤ 300 * (7 * c)))
  have hJ := fun b => curJ_NB hs le_rfl zero_le_one hh (F := fun _ => F) (c := 300 * (7 * c)) (by positivity) (by linarith) hα1 hψ hψ' hζ hζ' b
  have ha := fun x μ => Qb_NB' hs le_rfl zero_le_one le_rfl hh.le (α := fun _ => F'.α) hFb'.α_le x μ
  have hβ : 0 ≤ 9 * (c * (1 / 5 : ℝ) ^ (N - h)) := by positivity
  have hβ' : 0 ≤ 2000000 * (300 * (7 * c)) ^ 2 * lu N h ^ 3 := by positivity
  have H1 := fun b => HH_NB hs le_rfl zero_le_one hgδ hδ hMc K le_rfl hh.le hβ ha b
  have H2 := fun b ν => dHH_NB hs le_rfl zero_le_one hgδ hδ hMc K le_rfl hh.le hβ ha b ν
  have H3 := fun b => DD_NB hs le_rfl zero_le_one hgδ hδ hMc K hβ' hJ b
  have H4 := fun b ν => dDD_NB hs le_rfl zero_le_one hgδ hδ hMc K hβ' hJ b ν
  have hck3 : 0 ≤ cK δ Mc ^ 3 := by positivity
  have key : 9 * cK δ Mc * c + cK δ Mc ^ 3 * (8820000000000 * c ^ 2) ≤ c₀ := by
    refine le_trans ?_ hcK
    have : 8820000000000 * c ^ 2 ≤ 4200000 * c := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this hck3]
  have e1 : (1 / 5 : ℝ) ^ (N - h) = lu N h := rfl
  have e2 : (1 / 25 : ℝ) ^ (N - h) = lu N h ^ 2 := lu_sq
  refine ⟨fun x => ?_, fun x => ?_, fun b => ?_, fun b => ?_, fun b => ?_, fun b ν => ?_⟩
  · refine nb_pt x ?_
    show ‖gsc (fun x => (l x : ℂ)) F.ψ x‖ ≤ _
    have := pt_norm (hFb.ψ_le x)
    rw [gsc, norm_mul, exp1, one_mul]
    exact this.trans (by rw [e1]; exact mul_le_mul_of_nonneg_right hcc h0.le)
  · refine nb_pt x ?_
    show ‖gsc (-fun x => (l x : ℂ)) F.ψ' x‖ ≤ _
    have := pt_norm (hFb.ψ'_le x)
    have h5 := exp1 (-(l x))
    rw [Complex.ofReal_neg] at h5
    rw [gsc, Pi.neg_apply, norm_mul, h5, one_mul]
    exact this.trans (by rw [e1]; exact mul_le_mul_of_nonneg_right hcc h0.le)
  · refine nb_pt b.1 ?_
    show ‖dif (F.α + AlP.gr (fun x => (l x : ℂ))) (gsc (fun x => (l x : ℂ)) F.ψ) b‖ ≤ _
    have := pt_norm (hFb.dψ_le b)
    rw [dif_gt, norm_mul, exp1, one_mul]
    exact this.trans (by rw [e2]; exact mul_le_mul_of_nonneg_right hcc (by positivity))
  · refine nb_pt b.1 ?_
    show ‖dif (-(F.α + AlP.gr (fun x => (l x : ℂ)))) (gsc (-fun x => (l x : ℂ)) F.ψ') b‖ ≤ _
    have := pt_norm (hFb.dψ'_le b)
    have h5 := exp1 (-(l b.1))
    rw [Complex.ofReal_neg] at h5
    rw [neg_gr, dif_gt, Pi.neg_apply, norm_mul, h5, one_mul]
    exact this.trans (by rw [e2]; exact mul_le_mul_of_nonneg_right hcc (by positivity))
  · refine (((H1 b).sub (H3 b)).congr fun _ => hα b).mono ?_
    have e : cK δ Mc * (9 * (c * (1 / 5 : ℝ) ^ (N - h))) + cK δ Mc ^ 3 * 25 ^ (N - h) * (2000000 * (300 * (7 * c)) ^ 2 * lu N h ^ 3) = (9 * cK δ Mc * c + cK δ Mc ^ 3 * (8820000000000 * c ^ 2)) * lu N h := by
      rw [lu25, e1]
      calc _ = 9 * cK δ Mc * c * lu N h + cK δ Mc ^ 3 * (8820000000000 * c ^ 2) * lu N h * (lu N h * 5 ^ (N - h)) ^ 2 := by ring
        _ = _ := by rw [hL]; ring
    rw [e, e1]
    exact mul_le_mul_of_nonneg_right key h0.le
  · refine (((H2 b ν).sub (H4 b ν)).congr fun _ => ?_).mono ?_
    · show (F.α (b.1 + ev _ ν, b.2) + AlP.gr (fun x => (l x : ℂ)) (b.1 + ev _ ν, b.2)) - (F.α b + AlP.gr (fun x => (l x : ℂ)) b) = _
      rw [hα, hα]; ring
    have e : cK δ Mc * (1 / 5) ^ (N - h) * (9 * (c * (1 / 5 : ℝ) ^ (N - h))) + cK δ Mc ^ 3 * 5 ^ (N - h) * (2000000 * (300 * (7 * c)) ^ 2 * lu N h ^ 3) = (9 * cK δ Mc * c + cK δ Mc ^ 3 * (8820000000000 * c ^ 2)) * lu N h ^ 2 := by
      rw [e1]
      calc _ = 9 * cK δ Mc * c * lu N h ^ 2 + cK δ Mc ^ 3 * (8820000000000 * c ^ 2) * lu N h ^ 2 * (lu N h * 5 ^ (N - h)) := by ring
        _ = _ := by rw [hL]; ring
    rw [e, e2]
    exact mul_le_mul_of_nonneg_right key (by positivity)

/-- **gauge equivalent data have gauge equivalent solutions**: if the data of two critical configurations differ by the gauge function `lam` of the height `h`, the second configuration is the transform of the first by every real function `l` with
    `d l = HH h (5^(-κ) d lam)` and block means `lam`. -/
theorem sol_gauge [LamR] (hδ : 0 < δ) (hMc : 0 ≤ Mc) (hh : h ≤ N) {c c₀ : ℝ} (hc : 0 ≤ c) (hcL : 2100000 * (lamHi * c) ≤ 1) (hcc : c ≤ c₀) (hcK : (9 * cK δ Mc + 4200000 * cK δ Mc ^ 3) * c ≤ c₀) (hx0 : 0 ≤ x₀)
    (hx : x₀ * 5 ^ (N - h) ≤ c)
    (hun : ∀ (F F' : FF M N) (ζ ζ' : Sc M h) (a : Bf M h), Crit K h x₀ F ζ ζ' a → Crit K h x₀ F' ζ ζ' a → FBd N h (SysPt _) (fun _ => F) c₀ → FBd N h (SysPt _) (fun _ => F') c₀ → F = F')
    {F F' : FF M N} (lam : Si (side M h) → ℝ) (hF : Cr K h x₀ F) (hF' : Cr K h x₀ F') (hFb : FBd N h (SysPt _) (fun _ => F) c) (hFb' : FBd N h (SysPt _) (fun _ => F') c)
    (hd : ∀ y, F'.dat h x₀ y = Complex.exp (-Complex.I * lam y) * F.dat h x₀ y ∧ F'.dat' h x₀ y = Complex.exp (Complex.I * lam y) * F.dat' h x₀ y)
    (ha : ∀ b, Qb N h F'.α b = Qb N h F.α b + ((1 / 5 : ℝ) ^ (N - h) * (lam (b.1 + ev _ b.2) - lam b.1) : ℝ))
    (l : Si (side M N) → ℝ) (hl : AlP.Mn N h (fun x => (l x : ℂ)) = (fun y => (lam y : ℂ))) (hH : K.HH h (fun b => (1 / 5 : ℂ) ^ (N - h) * AlP.gr (fun y => (lam y : ℂ)) b) = AlP.gr (fun x => (l x : ℂ))) :
    F' = gtr F (fun x => (l x : ℂ)) := by
  have hd1 : F'.dat h x₀ = gsc (fun y => (lam y : ℂ)) (F.dat h x₀) := funext fun y => (hd y).1
  have hd2 : F'.dat' h x₀ = gsc (-(fun y => (lam y : ℂ))) (F.dat' h x₀) := funext fun y => by rw [gsc_neg]; exact (hd y).2
  have ha1 : Qb N h F'.α = Qb N h F.α + fun b => (1 / 5 : ℂ) ^ (N - h) * AlP.gr (fun y => (lam y : ℂ)) b := funext fun b => by
    rw [ha b]; simp only [Pi.add_apply, AlP.gr]; push_cast; ring
  rcases eq_or_lt_of_le hh with e | hlt
  · subst e
    have t1 : ∀ G : FF M h, G.dat h x₀ = G.ψ := fun G => EnG.dat_top _ _ _ _
    have t2 : ∀ G : FF M h, G.dat' h x₀ = G.ψ' := fun G => EnG.dat_top _ _ _ _
    rw [AlP.Mn_self] at hl
    rw [hl]
    refine FF.ext ?_ ?_ ?_
    · rw [← t1, hd1, t1]; rfl
    · rw [← t2, hd2, t2]; rfl
    · rw [AlP.Qb_self, AlP.Qb_self] at ha1
      rw [ha1]; funext b
      show _ = F.α b + AlP.gr (fun y => (lam y : ℂ)) b
      simp
  · have hG := crit_gt hlt hF (fun x => (l x : ℂ)) hH
    have hJ : curJ h (gtr F fun x => (l x : ℂ)) (gsc (AlP.Mn N h fun x => (l x : ℂ)) (F.dat h x₀)) (gsc (-AlP.Mn N h fun x => (l x : ℂ)) (F.dat' h x₀)) = curJ h F (F.dat h x₀) (F.dat' h x₀) := funext fun e => curJ_gt hh F _ _ _ e
    have hGl := hG.lnd
    rw [hJ, ← ha1] at hGl
    rw [hl, ← hd1, ← hd2, ← ha1] at hG
    have hGb := gt_bd hδ hMc hlt hc hcL hcc hcK hx0 hx hF hFb hFb' l fun b => hGl b
    exact hun _ _ _ _ _ hF' hG (FBd.mono' hFb' hcc) hGb

/-- **the energy is invariant**: two critical configurations with gauge equivalent data have the same local energies. -/
theorem mE_gauge [LamR] (hδ : 0 < δ) (hMc : 0 ≤ Mc) (hh : h ≤ N) {c c₀ : ℝ} (hc : 0 ≤ c) (hcL : 2100000 * (lamHi * c) ≤ 1) (hcc : c ≤ c₀) (hcK : (9 * cK δ Mc + 4200000 * cK δ Mc ^ 3) * c ≤ c₀) (hx0 : 0 ≤ x₀)
    (hx : x₀ * 5 ^ (N - h) ≤ c)
    (hun : ∀ (F F' : FF M N) (ζ ζ' : Sc M h) (a : Bf M h), Crit K h x₀ F ζ ζ' a → Crit K h x₀ F' ζ ζ' a → FBd N h (SysPt _) (fun _ => F) c₀ → FBd N h (SysPt _) (fun _ => F') c₀ → F = F')
    {F F' : FF M N} (lam : Si (side M h) → ℝ) (hF : Cr K h x₀ F) (hF' : Cr K h x₀ F') (hFb : FBd N h (SysPt _) (fun _ => F) c) (hFb' : FBd N h (SysPt _) (fun _ => F') c)
    (hd : ∀ y, F'.dat h x₀ y = Complex.exp (-Complex.I * lam y) * F.dat h x₀ y ∧ F'.dat' h x₀ y = Complex.exp (Complex.I * lam y) * F.dat' h x₀ y)
    (ha : ∀ b, Qb N h F'.α b = Qb N h F.α b + ((1 / 5 : ℝ) ^ (N - h) * (lam (b.1 + ev _ b.2) - lam b.1) : ℝ)) (q : Si (side M h)) : mE h x₀ F' q = mE h x₀ F q := by
  obtain ⟨l, hl, hH⟩ := ex_lam K hh lam
  have e := sol_gauge hδ hMc hh hc hcL hcc hcK hx0 hx hun lam hF hF' hFb hFb' hd ha l hl hH
  have hd1 : F'.dat h x₀ = gsc (fun y => (lam y : ℂ)) (F.dat h x₀) := funext fun y => (hd y).1
  have hd2 : F'.dat' h x₀ = gsc (-(fun y => (lam y : ℂ))) (F.dat' h x₀) := funext fun y => by rw [gsc_neg]; exact (hd y).2
  have := enC_gt (x₀ := x₀) hh F (fun x => (l x : ℂ)) (F.dat h x₀) (F.dat' h x₀) q
  rw [hl, ← hd1, ← hd2, ← e] at this
  rw [mE_eq hh hF, ← this]
  exact mE_eq hh hF' q

end

end ElP

namespace ElP

noncomputable section

open MiP

variable {M N h : ℕ} [NeZero M]

/-! ## part 5: translations -/

theorem pts_adds (i : ℕ) (y : Si (side M i)) (t : Offs) (ν : Fin 3) (j : ℕ) : pts i (y + j • ev _ ν) t = pts i y t + (5 * j) • ev _ ν := by
  induction j with
  | zero => simp
  | succ j ih => rw [succ_nsmul, ← add_assoc, pts_shift, ih, mul_add, mul_one, add_nsmul, add_assoc]

theorem bls_adds (i : ℕ) (z : Si (side M (i + 1))) (ν : Fin 3) (j : ℕ) : bls i (z + (5 * j) • ev _ ν) = bls i z + j • ev _ ν := by
  conv_lhs => rw [← pts_bls i z, ← pts_adds, bls_pts]
theorem ofs_adds (i : ℕ) (z : Si (side M (i + 1))) (ν : Fin 3) (j : ℕ) : ofs i (z + (5 * j) • ev _ ν) = ofs i z := by
  conv_lhs => rw [← pts_bls i z, ← pts_adds, ofs_pts]

theorem Qb_tr {i : ℕ} (hi : i ≤ N) {α β : Bf M N} {ν : Fin 3} {j : ℕ} (hα : ∀ x μ, β (x + (j * 5 ^ (N - i)) • ev _ ν, μ) = α (x, μ)) (y : Si (side M i)) (μ : Fin 3) :
    Qb N i β (y + j • ev _ ν, μ) = Qb N i α (y, μ) := by
  rw [Qb_eq hi, Qb_eq hi, fib_add hi]
  refine congrArg _ (Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun k _ => ?_)
  rw [add_right_comm, hα]

theorem trS_tr {i : ℕ} {c c' : Bf M (i + 1)} {ν : Fin 3} {j : ℕ} (hc : ∀ x μ, c' (x + (5 * j) • ev _ ν, μ) = c (x, μ)) (y : Si (side M i)) (t : Offs) :
    trS i c' (y + j • ev _ ν) t = trS i c y t := by
  simp only [trS_eq, pts_adds, hc]

theorem twS_tr {i : ℕ} {c c' : Bf M (i + 1)} {ν : Fin 3} {j : ℕ} (hc : ∀ x μ, c' (x + (5 * j) • ev _ ν, μ) = c (x, μ)) (z : Si (side M (i + 1))) :
    twS i c' (z + (5 * j) • ev _ ν) = twS i c z := by
  simp only [twS_eq, bls_adds, ofs_adds, trS_tr hc]

theorem pw1 {i : ℕ} (hi : h ≤ i) : 5 * 5 ^ (i - h) = 5 ^ (i + 1 - h) := by rw [show i + 1 - h = (i - h) + 1 by omega, pow_succ]; ring
theorem pw2 {i : ℕ} (hi : h ≤ i) (hN : i ≤ N) : 5 ^ (i - h) * 5 ^ (N - i) = 5 ^ (N - h) := by rw [← pow_add]; congr 1; omega

section
variable {α β : Bf M N} {ν : Fin 3} (hα : ∀ x μ, β (x + 5 ^ (N - h) • ev _ ν, μ) = α (x, μ))
include hα

theorem Qb_tr' {i : ℕ} (hhi : h ≤ i) (hi : i ≤ N) (y : Si (side M i)) (μ : Fin 3) : Qb N i β (y + 5 ^ (i - h) • ev _ ν, μ) = Qb N i α (y, μ) :=
  Qb_tr hi (by rw [pw2 hhi hi]; exact hα) y μ

theorem twS_tr' {i : ℕ} (hhi : h ≤ i) (hi : i < N) (z : Si (side M (i + 1))) :
    twS i (Qb N (i + 1) β) (z + 5 ^ (i + 1 - h) • ev _ ν) = twS i (Qb N (i + 1) α) z := by
  rw [← pw1 hhi]
  refine twS_tr (fun x μ => ?_) z
  rw [pw1 hhi]
  exact Qb_tr' hα (by omega) (by omega) x μ

theorem phs_tr {i : ℕ} (hhi : h ≤ i) (hi : i < N) (z : Si (side M (i + 1))) : phs N i β (z + 5 ^ (i + 1 - h) • ev _ ν) = phs N i α z := by
  show (5 : ℂ) ^ (N - (i + 1)) * twS i (Qb N (i + 1) β) (z + 5 ^ (i + 1 - h) • ev _ ν) = (5 : ℂ) ^ (N - (i + 1)) * twS i (Qb N (i + 1) α) z
  rw [twS_tr' hα hhi hi z]

omit hα in
theorem prj_tr {i : ℕ} (hhi : h ≤ i) (hi : i ≤ N) (x : Si (side M N)) : prj N i (x + 5 ^ (N - h) • ev _ ν) = prj N i x + 5 ^ (i - h) • ev _ ν := by
  rw [← pw2 hhi hi, prj_adds hi]

theorem th_tr {k : ℕ} (hk : h ≤ k) (x : Si (side M N)) : th N k β (x + 5 ^ (N - h) • ev _ ν) = th N k α x := by
  rw [th_eq, th_eq]
  refine Finset.sum_congr rfl fun i hi => ?_
  have h1 := Finset.mem_Ico.1 hi
  rw [prj_tr (by omega) (by omega), twS_tr' hα (by omega) (by omega)]

theorem mea_tr {φ φ' : Sc M N} (hφ : ∀ x, φ' (x + 5 ^ (N - h) • ev _ ν) = φ x) {k : ℕ} (hk : h ≤ k) (hkN : k ≤ N) (y : Si (side M k)) : mea N k β φ' (y + 5 ^ (k - h) • ev _ ν) = mea N k α φ y := by
  show (1 / 125 : ℂ) ^ (N - k) * ∑ x ∈ MiP.fib N k (y + 5 ^ (k - h) • ev _ ν), Complex.exp (Complex.I * th N k β x) * φ' x = (1 / 125 : ℂ) ^ (N - k) * ∑ x ∈ MiP.fib N k y, Complex.exp (Complex.I * th N k α x) * φ x
  rw [fib_add hkN, pw2 hk hkN]
  simp only [th_tr hα hk, hφ]

theorem rsd_tr {i : ℕ} (hhi : h ≤ i) (hi : i < N) {ζ ζ' : Sc M i} {ξ ξ' : Sc M (i + 1)} (hζ : ∀ y, ζ' (y + 5 ^ (i - h) • ev _ ν) = ζ y) (hξ : ∀ y, ξ' (y + 5 ^ (i + 1 - h) • ev _ ν) = ξ y)
    (y : Si (side M i)) : rsd N i β ξ' ζ' (y + 5 ^ (i - h) • ev _ ν) = rsd N i α ξ ζ y := by
  show ζ' (y + 5 ^ (i - h) • ev _ ν) - (1 / 125 : ℂ) * ∑ t : Offs, Complex.exp (Complex.I * phs N i β (pts i (y + 5 ^ (i - h) • ev _ ν) t)) * ξ' (pts i (y + 5 ^ (i - h) • ev _ ν) t) =
    ζ y - (1 / 125 : ℂ) * ∑ t : Offs, Complex.exp (Complex.I * phs N i α (pts i y t)) * ξ (pts i y t)
  simp only [pts_adds, pw1 hhi, hζ, hξ, phs_tr hα hhi hi]

end

theorem dif_tr {n : ℕ} {w : Si n} {α β : Bo n → ℂ} {φ φ' : Si n → ℂ} (hα : ∀ x μ, β (x + w, μ) = α (x, μ)) (hφ : ∀ x, φ' (x + w) = φ x) (x : Si n) (μ : Fin 3) :
    dif β φ' (x + w, μ) = dif α φ (x, μ) := by
  simp only [dif, hα, hφ, add_right_comm x w]

theorem lapA_tr {n : ℕ} {w : Si n} {α β : Bo n → ℂ} {φ φ' : Si n → ℂ} (hα : ∀ x μ, β (x + w, μ) = α (x, μ)) (hφ : ∀ x, φ' (x + w) = φ x) (x : Si n) : lapA β φ' (x + w) = lapA α φ x := by
  have h1 : ∀ μ, x + w - ev n μ = x - ev n μ + w := fun μ => add_sub_right_comm _ _ _
  simp only [lapA, add_right_comm x w, h1, hα, hφ]

theorem cur_tr {n : ℕ} {w : Si n} {α β : Bo n → ℂ} (hα : ∀ x μ, β (x + w, μ) = α (x, μ)) (x : Si n) (d : HiggsIF.Dir2) : cur β (x + w, d) = cur α (x, d) := by
  simp only [cur, add_right_comm x w, hα]

theorem dat_tr [LamR] {α β : Bf M N} {ν : Fin 3} (hα : ∀ x μ, β (x + 5 ^ (N - h) • ev _ ν, μ) = α (x, μ)) {ψ ψ' φ φ' : Sc M N} (h1 : ∀ x, φ (x + 5 ^ (N - h) • ev _ ν) = ψ x)
    (h2 : ∀ x, φ' (x + 5 ^ (N - h) • ev _ ν) = ψ' x) (x₀ : ℝ) {k : ℕ} (hk : h ≤ k) (hkN : k ≤ N) (y : Si (side M k)) :
    PaperLean.dat N k x₀ β φ φ' (y + 5 ^ (k - h) • ev _ ν) = PaperLean.dat N k x₀ α ψ ψ' y := by
  refine mea_tr hα (fun x => ?_) hk hkN y
  rw [lapA_tr hα h1, h1, h2]

/-- the translation by one coarse step in one direction. -/
theorem mE_tr1 [LamR] (hh : h ≤ N) (x₀ : ℝ) (F : FF M N) (ν : Fin 3) (q : Si (side M h)) : mE h x₀ (F.shift (5 ^ (N - h) • ev _ ν)) (q + ev _ ν) = mE h x₀ F q := by
  set G := F.shift (5 ^ (N - h) • ev _ ν) with hG
  have g1 : ∀ x, G.ψ (x + 5 ^ (N - h) • ev _ ν) = F.ψ x := fun x => by show F.ψ (x + _ - _) = _; rw [add_sub_cancel_right]
  have g2 : ∀ x, G.ψ' (x + 5 ^ (N - h) • ev _ ν) = F.ψ' x := fun x => by show F.ψ' (x + _ - _) = _; rw [add_sub_cancel_right]
  have g3 : ∀ x μ, G.α (x + 5 ^ (N - h) • ev _ ν, μ) = F.α (x, μ) := fun x μ => by show F.α (x + _ - _, μ) = _; rw [add_sub_cancel_right]
  have g4 : ∀ x μ, (-G.α) (x + 5 ^ (N - h) • ev _ ν, μ) = (-F.α) (x, μ) := fun x μ => by rw [Pi.neg_apply, g3]; rfl
  have hD : ∀ x, enD x₀ G (x + 5 ^ (N - h) • ev _ ν) = enD x₀ F x := fun x => by
    unfold enD
    rw [sum_plaq, sum_plaq]
    simp only [dif_tr g3 g1, dif_tr g4 g2, cur_tr g3, g1, g2]
  have d1 : ∀ k, h ≤ k → k ≤ N → ∀ y, G.dat k x₀ (y + 5 ^ (k - h) • ev _ ν) = F.dat k x₀ y := fun k hk hkN y => dat_tr g3 g1 g2 x₀ hk hkN y
  have d2 : ∀ k, h ≤ k → k ≤ N → ∀ y, G.dat' k x₀ (y + 5 ^ (k - h) • ev _ ν) = F.dat' k x₀ y := fun k hk hkN y => dat_tr g4 g2 g1 x₀ hk hkN y
  unfold mE
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun i hi => ?_)
  · have := fib_add hh q 1 ν (fun x => enD x₀ G x)
    rw [one_nsmul, one_mul] at this
    refine this.trans (Finset.sum_congr rfl fun x _ => hD x)
  · have h1 := Finset.mem_Ico.1 hi
    have := fib_add h1.1 q 1 ν (fun y => kerE N i G.α (G.dat (i + 1) x₀) (G.dat' (i + 1) x₀) (G.dat i x₀) (G.dat' i x₀) y)
    rw [one_nsmul, one_mul] at this
    refine this.trans (Finset.sum_congr rfl fun y _ => ?_)
    unfold kerE
    rw [rsd_tr g3 h1.1 h1.2 (d1 i h1.1 h1.2.le) (d1 (i + 1) (by omega) (by omega)), rsd_tr g4 h1.1 h1.2 (d2 i h1.1 h1.2.le) (d2 (i + 1) (by omega) (by omega))]

omit [NeZero M] in
theorem side_mul (hh : h ≤ N) : side M N = 5 ^ (N - h) * side M h := by
  rw [sideEq, sideEq, mul_left_comm, ← pow_add, Nat.sub_add_cancel hh]

theorem upv_add (hh : h ≤ N) (v w : Si (side M h)) : upv N h (v + w) = upv N h v + upv N h w := by
  funext i
  show ((5 ^ (N - h) * (v i + w i).val : ℕ) : ZMod (side M N)) = ((5 ^ (N - h) * (v i).val : ℕ) : ZMod (side M N)) + ((5 ^ (N - h) * (w i).val : ℕ) : ZMod (side M N))
  rw [← Nat.cast_add, ← mul_add, ZMod.natCast_eq_natCast_iff, side_mul hh, ZMod.val_add]
  exact Nat.ModEq.mul_left' _ (Nat.mod_modEq _ _)

omit [NeZero M] in
theorem upv_ev (hh : h ≤ N) (ν : Fin 3) : upv N h (ev (side M h) ν) = 5 ^ (N - h) • ev (side M N) ν := by
  funext i
  have h1 := AvP.add_smul_ev (0 : Si (side M N)) (5 ^ (N - h)) ν i
  rw [zero_add] at h1
  rw [h1]
  by_cases hi : i = ν
  · subst hi
    show ((5 ^ (N - h) * (ev (side M h) i i).val : ℕ) : ZMod (side M N)) = _
    rw [AvP.ev_same, ite_eq_left rfl]
    show _ = (0 : ZMod (side M N)) + _
    rw [zero_add, ZMod.natCast_eq_natCast_iff, side_mul hh, ZMod.val_one_eq_one_mod]
    conv_rhs => rw [← mul_one (5 ^ (N - h))]
    exact Nat.ModEq.mul_left' _ (Nat.mod_modEq _ _)
  · show ((5 ^ (N - h) * (ev (side M h) ν i).val : ℕ) : ZMod (side M N)) = _
    rw [AvP.ev_ne hi, ite_eq_right hi, ZMod.val_zero, mul_zero, Nat.cast_zero]
    show (0 : ZMod (side M N)) = 0 + 0
    rw [add_zero]

omit [NeZero M] in
theorem upv_zero : upv N h (0 : Si (side M h)) = 0 := by
  funext i
  show ((5 ^ (N - h) * (0 : ZMod (side M h)).val : ℕ) : ZMod (side M N)) = 0
  rw [ZMod.val_zero, mul_zero, Nat.cast_zero]

omit [NeZero M] in
theorem shift_add (F : FF M N) (v w : Si (side M N)) : F.shift (v + w) = (F.shift v).shift w := by
  refine FF.ext (funext fun x => ?_) (funext fun x => ?_) (funext fun b => ?_)
  · show F.ψ (x - (v + w)) = F.ψ (x - w - v); rw [add_comm, sub_sub]
  · show F.ψ' (x - (v + w)) = F.ψ' (x - w - v); rw [add_comm, sub_sub]
  · show F.α (b.1 - (v + w), b.2) = F.α (b.1 - w - v, b.2); rw [add_comm, sub_sub]

theorem vec_eq {n : ℕ} [NeZero n] (v : Si n) : v = (v 0).val • ev n 0 + (v 1).val • ev n 1 + (v 2).val • ev n 2 := by
  funext i
  rw [AvP.add_smul_ev, AvP.add_smul_ev]
  have h1 := AvP.add_smul_ev (0 : Si n) (v 0).val 0 i
  rw [zero_add] at h1
  rw [h1]
  show v i = (0 : ZMod n) + _ + _ + _
  fin_cases i <;> simp

/-- **the energy is translation invariant**. -/
theorem mE_tr [LamR] (hh : h ≤ N) (x₀ : ℝ) (v : Si (side M h)) : ∀ (F : FF M N) (q : Si (side M h)), mE h x₀ (F.shift (upv N h v)) (q + v) = mE h x₀ F q := by
  have hadd : ∀ v w : Si (side M h), (∀ (F : FF M N) q, mE h x₀ (F.shift (upv N h v)) (q + v) = mE h x₀ F q) → (∀ (F : FF M N) q, mE h x₀ (F.shift (upv N h w)) (q + w) = mE h x₀ F q) →
      ∀ (F : FF M N) q, mE h x₀ (F.shift (upv N h (v + w))) (q + (v + w)) = mE h x₀ F q := fun v w hv hw F q => by
    rw [upv_add hh, shift_add, ← add_assoc, hw, hv]
  have hone : ∀ ν, ∀ (F : FF M N) q, mE h x₀ (F.shift (upv N h (ev _ ν))) (q + ev _ ν) = mE h x₀ F q := fun ν F q => by rw [upv_ev hh]; exact mE_tr1 hh x₀ F ν q
  have hzero : ∀ (F : FF M N) q, mE h x₀ (F.shift (upv N h (0 : Si (side M h)))) (q + 0) = mE h x₀ F q := fun F q => by
    rw [upv_zero, add_zero]
    have : F.shift 0 = F := by
      refine FF.ext (funext fun x => ?_) (funext fun x => ?_) (funext fun b => ?_)
      · show F.ψ (x - 0) = F.ψ x; rw [sub_zero]
      · show F.ψ' (x - 0) = F.ψ' x; rw [sub_zero]
      · show F.α (b.1 - 0, b.2) = F.α b; rw [sub_zero]
    rw [this]
  have hsm : ∀ ν (k : ℕ), ∀ (F : FF M N) q, mE h x₀ (F.shift (upv N h (k • ev _ ν))) (q + k • ev _ ν) = mE h x₀ F q := fun ν k => by
    induction k with
    | zero => rw [zero_nsmul]; exact hzero
    | succ k ih => rw [succ_nsmul]; exact hadd _ _ ih (hone ν)
  rw [vec_eq v]
  exact hadd _ _ (hadd _ _ (hsm 0 _) (hsm 1 _)) (hsm 2 _)

end

end ElP

namespace ElP

noncomputable section

open MiP

variable {M N h : ℕ} [NeZero M] {δ Mc : ℝ}

/-! ## the gauge function of the finest lattice as a linear map -/

/-- a function without differences is constant. -/
theorem gr_const {n : ℕ} [NeZero n] {l : Si n → ℂ} (h0 : AlP.gr l = 0) (v : Si n) : l v = l 0 := by
  have h1 : ∀ x ν, l (x + ev n ν) = l x := fun x ν => sub_eq_zero.1 (congrFun h0 (x, ν))
  have h2 : ∀ x ν (k : ℕ), l (x + k • ev n ν) = l x := fun x ν k => by
    induction k with
    | zero => rw [zero_nsmul, add_zero]
    | succ k ih => rw [succ_nsmul, ← add_assoc, h1, ih]
  rw [vec_eq v, h2, h2, ← zero_add ((v 0).val • ev n 0), h2]

/-- the differences and the block means determine a function of the finest lattice. -/
theorem lam_uniq (hh : h ≤ N) {l l' : Sc M N} (h1 : AlP.Mn N h l = AlP.Mn N h l') (h2 : AlP.gr l = AlP.gr l') : l = l' := by
  have g0 : AlP.gr (l + -l') = 0 := by rw [AlP.gr_add, gr_neg, h2, add_neg_cancel]
  have m0 : AlP.Mn N h (l + -l') = 0 := by rw [AlP.Mn_add hh, Mn_neg hh, h1, add_neg_cancel]
  have hc := gr_const g0
  have e : l + -l' = fun x => (fun _ : Si (side M h) => (l + -l') 0) (prj N h x) := funext hc
  have m1 := AlP.Mn_lift hh (fun _ : Si (side M h) => (l + -l') 0)
  have z : (l + -l') 0 = 0 := congrFun (m1.symm.trans ((congrArg (AlP.Mn N h) e).symm.trans m0)) 0
  have : l + -l' = 0 := funext fun x => (hc x).trans z
  rw [← sub_eq_zero, sub_eq_add_neg, this]

/-- the gauge function over `lam`: `d (lamF lam) = HH h (5^(-κ) d lam)`, block means `lam`. -/
def lamF (K : GKer M N δ Mc) (hh : h ≤ N) (lam : Si (side M h) → ℝ) : Si (side M N) → ℝ := Classical.choose (ex_lam K hh lam)
theorem lamF_mn (K : GKer M N δ Mc) (hh : h ≤ N) (lam : Si (side M h) → ℝ) : AlP.Mn N h (fun x => (lamF K hh lam x : ℂ)) = fun y => (lam y : ℂ) := (Classical.choose_spec (ex_lam K hh lam)).1
theorem lamF_gr (K : GKer M N δ Mc) (hh : h ≤ N) (lam : Si (side M h) → ℝ) :
    K.HH h (fun b => (1 / 5 : ℂ) ^ (N - h) * AlP.gr (fun y => (lam y : ℂ)) b) = AlP.gr (fun x => (lamF K hh lam x : ℂ)) := (Classical.choose_spec (ex_lam K hh lam)).2

theorem Mn_smul (hh : h ≤ N) (r : ℂ) (l : Sc M N) : AlP.Mn N h (r • l) = r • AlP.Mn N h l := by
  funext y; rw [Pi.smul_apply, AlP.Mn_eq _ _ hh, AlP.Mn_eq _ _ hh]; simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]; ring
theorem gr_smul {n : ℕ} (r : ℂ) (l : Si n → ℂ) : AlP.gr (r • l) = r • AlP.gr l := by funext b; simp only [AlP.gr, Pi.smul_apply, smul_eq_mul]; ring

/-- **the gauge function of the finest lattice, linear in the gauge function of the height `h`**; it depends on the kernels and on `h` only. -/
def lamL (K : GKer M N δ Mc) (hh : h ≤ N) : (Si (side M h) → ℝ) →ₗ[ℝ] (Si (side M N) → ℝ) where
  toFun := lamF K hh
  map_add' a b := by
    have e1 : (fun x => ((lamF K hh a + lamF K hh b) x : ℂ)) = (fun x => (lamF K hh a x : ℂ)) + fun x => (lamF K hh b x : ℂ) := by funext x; simp only [Pi.add_apply, Complex.ofReal_add]
    have e2 : (fun y => ((a + b) y : ℂ)) = (fun y => (a y : ℂ)) + fun y => (b y : ℂ) := by funext x; simp only [Pi.add_apply, Complex.ofReal_add]
    have := lam_uniq hh (l := fun x => (lamF K hh (a + b) x : ℂ)) (l' := fun x => ((lamF K hh a + lamF K hh b) x : ℂ)) (by rw [e1, AlP.Mn_add hh, lamF_mn, lamF_mn, lamF_mn, e2]) (by
      rw [e1, AlP.gr_add, ← lamF_gr, ← lamF_gr, ← lamF_gr, e2, AlP.gr_add, ← AlP.HHL_apply, ← AlP.HHL_apply, ← AlP.HHL_apply, ← map_add]
      congr 1; funext c; simp only [Pi.add_apply, mul_add])
    funext x
    exact Complex.ofReal_injective (congrFun this x)
  map_smul' r a := by
    have e1 : (fun x => ((r • lamF K hh a) x : ℂ)) = (r : ℂ) • fun x => (lamF K hh a x : ℂ) := by funext x; simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
    have e2 : (fun y => ((r • a) y : ℂ)) = (r : ℂ) • fun y => (a y : ℂ) := by funext x; simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
    have := lam_uniq hh (l := fun x => (lamF K hh (r • a) x : ℂ)) (l' := fun x => ((r • lamF K hh a) x : ℂ)) (by rw [e1, Mn_smul hh, lamF_mn, lamF_mn, e2]) (by
      rw [e1, gr_smul, ← lamF_gr, ← lamF_gr, e2, gr_smul, ← AlP.HHL_apply, ← AlP.HHL_apply, ← map_smul]
      congr 1; funext c; simp only [Pi.smul_apply, smul_eq_mul]; ring)
    funext x
    exact Complex.ofReal_injective (congrFun this x)

theorem lamL_sum (K : GKer M N δ Mc) (hh : h ≤ N) (lam : Si (side M h) → ℝ) (y : Si (side M h)) :
    ∑ x ∈ univ.filter (fun x : Si (side M N) => prj N h x = y), lamL K hh lam x = 125 ^ (N - h) * lam y := by
  have h1 := congrFun (lamF_mn K hh lam) y
  rw [AlP.Mn_eq _ _ hh] at h1
  have h2 : (125 : ℂ) ^ (N - h) * (1 / 125 : ℂ) ^ (N - h) = 1 := by rw [← mul_pow]; norm_num
  apply Complex.ofReal_injective
  push_cast
  rw [← h1, ← mul_assoc, h2, one_mul]; rfl

theorem lamL_diff (K : GKer M N δ Mc) (hh : h ≤ N) (lam : Si (side M h) → ℝ) (b : Bo (side M N)) :
    K.HH h (fun b => ((1 / 5 : ℝ) ^ (N - h) * (lam (b.1 + ev _ b.2) - lam b.1) : ℝ)) b = ((lamL K hh lam (b.1 + ev _ b.2) - lamL K hh lam b.1 : ℝ) : ℂ) := by
  have h1 := congrFun (lamF_gr K hh lam) b
  have e : (fun b : Bo (side M h) => (((1 / 5 : ℝ) ^ (N - h) * (lam (b.1 + ev _ b.2) - lam b.1) : ℝ) : ℂ)) = fun b => (1 / 5 : ℂ) ^ (N - h) * AlP.gr (fun y => (lam y : ℂ)) b := by
    funext b; simp only [AlP.gr]; push_cast; rfl
  rw [e, h1, Complex.ofReal_sub]; rfl

end

end ElP

/-- **Gauge covariance of the critical configurations.** For every kernel family `K` and height `h` there is a linear map `Lam` from the gauge functions of the height `h` to those of the finest lattice (real functions) with `d (Lam lam) = HH h (5^(-κ) d lam)` and block means `lam`,
    such that two critical configurations with bounds `c ≤ cs` whose data differ by the gauge function `lam` (as in `Loc.gauge`) differ by the gauge function `Lam lam`. -/
def GaugeSol [LamR] : Prop := ∀ (δ Mc g : ℝ) (k : MinC), 0 < δ → 1 ≤ Mc → 0 < g → g ≤ 1 → MinF1 δ Mc g k → ∃ cs : ℝ, 0 < cs ∧ cs ≤ k.c₂ ∧ ∀ (M N h : ℕ) [NeZero M], h ≤ N → ∀ K : GKer M N δ Mc,
  ∃ Lam : (Si (side M h) → ℝ) →ₗ[ℝ] (Si (side M N) → ℝ),
    (∀ lam b, K.HH h (fun b => ((1 / 5 : ℝ) ^ (N - h) * (lam (b.1 + ev _ b.2) - lam b.1) : ℝ)) b = ((Lam lam (b.1 + ev _ b.2) - Lam lam b.1 : ℝ) : ℂ)) ∧
    (∀ lam y, ∑ x ∈ univ.filter (fun x : Si (side M N) => prj N h x = y), Lam lam x = 125 ^ (N - h) * lam y) ∧
    (2 * k.M₁ ∣ M → ∀ (x₀ c : ℝ), 0 ≤ x₀ → 0 ≤ c → c ≤ cs → x₀ * 5 ^ (N - h) ≤ c → ∀ (lam : Si (side M h) → ℝ) (F F' : FF M N),
      Crit K h x₀ F (F.dat h x₀) (F.dat' h x₀) (Qb N h F.α) → Crit K h x₀ F' (F'.dat h x₀) (F'.dat' h x₀) (Qb N h F'.α) → FBd N h (SysPt _) (fun _ => F) c → FBd N h (SysPt _) (fun _ => F') c →
      (∀ y, F'.dat h x₀ y = Complex.exp (-Complex.I * lam y) * F.dat h x₀ y ∧ F'.dat' h x₀ y = Complex.exp (Complex.I * lam y) * F.dat' h x₀ y) →
      (∀ b, Qb N h F'.α b = Qb N h F.α b + ((1 / 5 : ℝ) ^ (N - h) * (lam (b.1 + ev _ b.2) - lam b.1) : ℝ)) →
        (∀ x, F'.ψ x = Complex.exp (-Complex.I * Lam lam x) * F.ψ x) ∧ (∀ x, F'.ψ' x = Complex.exp (Complex.I * Lam lam x) * F.ψ' x) ∧
        ∀ b, F'.α b = F.α b + (Lam lam (b.1 + ev _ b.2) - Lam lam b.1 : ℝ))

open MiP ElP in
theorem gaugeSol [LamR] : GaugeSol := by
  intro δ Mc g k hδ hMc hg hg1 hF1
  have hck := cK_nonneg (δ := δ) (zero_le_one.trans hMc)
  have hDp : 0 < 1 + 9 * cK δ Mc + 4200000 * cK δ Mc ^ 3 := by positivity
  refine ⟨min k.c₂ (min (1 / 2100000) (k.c₀ / (1 + 9 * cK δ Mc + 4200000 * cK δ Mc ^ 3))), lt_min k.c₂_pos (lt_min (by norm_num) (div_pos k.c₀_pos hDp)), min_le_left _ _, ?_⟩
  intro M N h _ hh K
  refine ⟨lamL K hh, lamL_diff K hh, lamL_sum K hh, ?_⟩
  intro hM x₀ c hx0 hc hcs hx lam F F' hF hF' hFb hFb' hd ha
  have h2 : c ≤ k.c₂ := hcs.trans (min_le_left _ _)
  have h3 : c ≤ 1 / 2100000 := hcs.trans ((min_le_right _ _).trans (min_le_left _ _))
  have h4 : c * (1 + 9 * cK δ Mc + 4200000 * cK δ Mc ^ 3) ≤ k.c₀ := (le_div_iff₀ hDp).1 (hcs.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have h5 : (9 * cK δ Mc + 4200000 * cK δ Mc ^ 3) * c ≤ k.c₀ := by nlinarith
  have e := sol_gauge hδ (zero_le_one.trans hMc) hh hc (by have a1 := k.lam_le₂ h2; have a2 := mul_nonneg lamHi_pos.le hc; linarith) (h2.trans k.c₂_le) h5 hx0 hx (hF1 M N h hM hh K x₀ hx0 (hx.trans h2)).2 lam hF hF' hFb hFb' hd ha (lamF K hh lam) (lamF_mn K hh lam) (lamF_gr K hh lam)
  refine ⟨fun x => ?_, fun x => ?_, fun b => ?_⟩
  · rw [e]; rfl
  · rw [e]; exact gsc_neg _ _ x
  · rw [e, Complex.ofReal_sub]; rfl

open MiP ElP in
/-- **the energy is a local function**: the bound (with the constant 1, for small `cD`), holomorphy, invariance under gauge transformations, charge conjugation and translations, reality. -/
theorem engLoc [LamR] : EngLoc := by
  intro δ Mc g k hδ hMc hg hg1 hF1
  have hck := cK_nonneg (δ := δ) (zero_le_one.trans hMc)
  have hDp : 0 < 1 + 9 * cK δ Mc + 4200000 * cK δ Mc ^ 3 := by positivity
  refine ⟨1, min k.c₂ (min (1 / 2100000) (k.c₀ / (1 + 9 * cK δ Mc + 4200000 * cK δ Mc ^ 3))), le_rfl, lt_min k.c₂_pos (lt_min (by norm_num) (div_pos k.c₀_pos hDp)), min_le_left _ _, ?_⟩
  intro cD hcD hcs M N l _ hM hl p hpδ hpM hpc hx0 hx
  have h2 : cD ≤ k.c₂ := hcs.trans (min_le_left _ _)
  have h3 : cD ≤ 1 / 2100000 := hcs.trans ((min_le_right _ _).trans (min_le_left _ _))
  have h4 : cD * (1 + 9 * cK δ Mc + 4200000 * cK δ Mc ^ 3) ≤ k.c₀ := (le_div_iff₀ hDp).1 (hcs.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have h5 : (9 * cK δ Mc + 4200000 * cK δ Mc ^ 3) * cD ≤ k.c₀ := by nlinarith
  obtain ⟨δ', Mc', K, c₀', e₀, x₀, chi⟩ := p
  dsimp only at hpδ hpM hpc hx0 hx
  subst hpδ
  subst hpM
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs F hE hF x
    refine ((enC_NB hs hg.le hg1 hl hcD.le (by have a1 := k.lam_le₂ h2; have a2 := mul_nonneg lamHi_pos.le hcD.le; linarith) hE hF hx0 hx x).congr fun ω => mE_eq hl (hE ω) _).mono ?_
    refine mul_le_mul_of_nonneg_right ?_ (lu_pos (N := N) (h := l)).le
    nlinarith
  · intro n U F _ hE h1 h2 q
    exact mE_hol hl (fun z hz => (hE z hz).1) h1 h2 q
  · intro F F' lam hF hF' hFb hFb' hd ha q
    exact mE_gauge hδ (zero_le_one.trans hMc) hl hcD.le (by have a1 := k.lam_le₂ h2; have a2 := mul_nonneg lamHi_pos.le hcD.le; linarith) (h2.trans k.c₂_le) h5 hx0 hx (hF1 M N l hM hl K x₀ hx0 (hx.trans h2)).2 lam hF hF' hFb hFb' hd ha q
  · intro F _ _ q
    exact mE_conj x₀ F q
  · intro F v _ _ q
    exact mE_tr hl x₀ v F q
  · intro F hF _ hR q
    show (mE l x₀ F q).im = 0
    rw [mE_eq hl hF]
    exact enC_real hR q

end PaperLean

#print axioms PaperLean.gaugeSol
#print axioms PaperLean.engLoc
