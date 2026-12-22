import PaperThCG
import PaperFlowProof
import PaperLawProof
import PaperGeoProof
import PaperStepC1Proof
import PaperStartFProof

/-!
# `VacZero`: the energies of the empty family vanish at the vacuum

`vacZero : VacZero` (Paper/PaperThCG.lean), no hypotheses. The constant field with the modulus `x₀ / eps h` and the links `1` is mapped by one step (`cS`, no regions) to the constant field of the next finer lattice; every term of the energy vanishes there.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset MeasureTheory
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

namespace IbP

section base
variable {n : ℕ}

/-- the constant field with links `1`. -/
def yc (n : ℕ) (c : ℝ) : Yy n := (fun _ => (c : ℂ), fun _ => 1)

theorem runZ_one (x : Si n) (μ : Fin 3) (t : ℤ) : runZ (fun _ : Bo n => (1 : Circle)) x μ t = 1 := by
  unfold runZ; split_ifs <;> simp
theorem radG_one (y₀ x : Si n) : radG (fun _ : Bo n => (1 : Circle)) y₀ x = 1 := by
  unfold radG; simp only [runZ_one, mul_one]
theorem guC_one (y₀ : Si n) : guC (radG (fun _ : Bo n => (1 : Circle)) y₀) (fun _ => (1 : Circle)) = fun _ => 1 := by
  funext b; unfold guC; simp only [radG_one, mul_one, inv_one]
theorem foldA_one (s : ℕ) (y₀ : Si n) (b : Bo n) : foldA s y₀ (fun _ : Bo n => (1 : Circle)) b = 0 := by
  unfold foldA
  simp only [Circle.coe_one, Complex.arg_one, neg_zero, ite_self]
theorem run_one {m : ℕ} (x : Si m) (μ : Fin 3) (s : ℕ) : run (cl fun _ : Bo m => (1 : Circle)) x μ s = 1 := by
  unfold run cl; simp
theorem trans_one (y : Si n) (t : Offs) : trans (cl fun _ : Bo (5 * n) => (1 : Circle)) y t = 1 := by
  unfold trans; simp only [run_one, mul_one]
theorem setT_one : setT (n := n) (fun _ => (1 : Circle)) = fun _ => 1 := by
  funext e; unfold setT; simp
theorem avuC_one (b : Bo n) : avuC (n := n) (fun _ => (1 : Circle)) b = 1 := by
  have h1 : avu (n := n) (cl fun _ => (1 : Circle)) b = 1 := by
    unfold avu loop
    simp only [run_one, trans_one, mul_one, inv_one, one_mul]
    unfold lnb
    have : ¬ (1 : ℂ).arg = Real.pi := by rw [Complex.arg_one]; exact Real.pi_ne_zero.symm
    rw [if_neg this, Complex.log_one]; simp
  unfold avuC
  rw [h1]; exact (dif_pos norm_one).trans (Subtype.ext rfl)
theorem fib_one : fib (n := n) (fun _ => (1 : Circle)) (fun _ => 1) = fun _ => 1 := by
  funext e; unfold fib
  simp only [setT_one, avuC_one, inv_one, mul_one, ite_self]
theorem lnk_zero : lnk (n := n) (fun _ => 0) = fun _ => 1 := by
  funext b; unfold lnk; simp
theorem avz_one (c : ℝ) (y : Si n) : avz (n := n) (cl fun _ => (1 : Circle)) (fun _ => (c : ℂ)) y = ((Real.sqrt 5 * c : ℝ) : ℂ) := by
  unfold avz
  simp only [trans_one, one_mul, Finset.sum_const, Finset.card_univ]
  have : Fintype.card Offs = 125 := by simp [Offs]
  rw [this]; push_cast; ring
theorem covD_one [NeZero n] (c : ℝ) (b : Bo n) : covD (cl fun _ => (1 : Circle)) (fun _ => (c : ℂ)) b = 0 := by
  unfold covD cl; simp
theorem plaq_one [NeZero n] (p : Pl n) : plaqU (cl fun _ => (1 : Circle)) p = 1 := by
  unfold plaqU cl; simp

end base

variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g}

theorem fam_empty : IsFam g (∅ : Fam g) := ⟨fun s hs => absurd hs (Finset.notMem_empty _), fun s hs => absurd hs (Finset.notMem_empty _)⟩
theorem HO_empty {h : ℕ} (hh : h < g.N) : HO (∅ : Fam g) h = ∅ := by rw [GeP.HO_union fam_empty hh, Finset.biUnion_empty]
theorem RR_empty {h : ℕ} (hh : h ≤ g.N) : RR (∅ : Fam g) h = ∅ := by rw [GeP.RR_union fam_empty hh, Finset.biUnion_empty]

theorem eps_ep (h : ℕ) : P.p.eps (h + 1) = P.p.ep h := rfl

/-- one step maps the vacuum to the vacuum. -/
theorem cS_vac [LamR] {δ Mc gM : ℝ} {k : MinC} (hF1 : MinF1 δ Mc gM k) (h1 : P.p.δ = δ) (h2 : P.p.Mc = Mc) (h3 : P.p.c₀ = k.c₀) (h4 : 0 < P.p.x₀) (h5 : ∀ i, i ≤ g.N → P.p.x₀ * 5 ^ (g.N - i) ≤ k.c₂ ∧ P.p.x₀ * 5 ^ (g.N - i) ≤ k.c₀ ∧ P.p.x₀ * 5 ^ (g.N - i) ≤ P.c₇)
    (h6 : 2 * k.M₁ ∣ M) {h : ℕ} (hh : h < g.N) (w : Wd M) {c : ℝ} (hc : P.p.eps h * c = P.p.x₀) : P.cS h ∅ (yc (side M h) c) w 0 = yc (side M (h + 1)) ((P.p.ep h)⁻¹ * P.p.x₀) := by
  subst h1 h2
  have e1 : ∀ s y₀, P.p.fz h s (yc (side M h) c) y₀ = fun _ => (P.p.x₀ : ℂ) := fun s y₀ => by
    funext x
    show (P.p.eps h : ℂ) * ((radG (fun _ => (1 : Circle)) y₀ (fold s y₀ x) : Circle) : ℂ) * (c : ℂ) = _
    rw [radG_one, Circle.coe_one, mul_one, ← Complex.ofReal_mul, hc]
  have e2 : ∀ s y₀, P.p.fa h s (yc (side M h) c) y₀ = 0 := fun s y₀ => by
    funext b
    show (((1 / 5 : ℝ) ^ (g.N - h) * foldA s y₀ (guC (radG (fun _ => (1 : Circle)) y₀) fun _ => 1) b : ℝ) : ℂ) = 0
    rw [guC_one, foldA_one, mul_zero, Complex.ofReal_zero]
  obtain ⟨g1, g2, g3⟩ := h5 h hh.le
  have hd : P.p.vac.dat h P.p.x₀ = fun _ => (P.p.x₀ : ℂ) := funext fun y => (FlP.vac_dat P.p hh.le y).1
  have hd' : P.p.vac.dat' h P.p.x₀ = fun _ => (P.p.x₀ : ℂ) := funext fun y => (FlP.vac_dat P.p hh.le y).2
  have e3 : ∀ s y₀, P.p.cF h s (yc (side M h) c) y₀ = P.p.vac := fun s y₀ => by
    unfold Par.cF
    rw [e1, e2, h3]
    refine TaP.solv_eq hF1 h6 hh.le P.p.K h4.le g1 ?_ (FlP.vac_fbd P.p h4.le g2 _)
    have h7 := FlP.vac_crit P.p hh.le
    have h8 : Crit P.p.K h P.p.x₀ P.p.vac (P.p.vac.dat h P.p.x₀) (P.p.vac.dat' h P.p.x₀) (Qb g.N h P.p.vac.α) := h7
    rw [hd, hd'] at h8
    have h9 : Qb g.N h P.p.vac.α = 0 := VaP.Qb_zero hh.le
    rw [h9] at h8
    simpa only [Complex.conj_ofReal] using h8
  have e4 : ∀ s y₀, P.p.Rgl h s P.c₇ (yc (side M h) c) y₀ := fun s y₀ => by
    have hx : P.p.x₀ ≤ P.c₇ * (1 / 5 : ℝ) ^ (g.N - h) := FlP.lu_mul_le g3
    refine ⟨fun x => ?_, fun b => ?_⟩
    · rw [e1, Complex.norm_real, Real.norm_of_nonneg h4.le]; exact hx
    · rw [e2]; show ‖(0 : ℂ)‖ ≤ _
      rw [norm_zero]; exact h4.le.trans hx
  have hp : ∀ x, phs g.N h P.p.vac.α x = 0 := fun x => VaP.phs_zero hh x
  have hq : Qb g.N (h + 1) P.p.vac.α = 0 := VaP.Qb_zero (show h + 1 ≤ g.N from hh)
  have e5 : ∀ x, P.p.zc h (P.s h) P.c₇ (yc (side M h) c) x = (((P.p.ep h)⁻¹ * P.p.x₀ : ℝ) : ℂ) := fun x => by
    unfold Par.zc
    simp only [e3, if_pos (e4 _ _), hp, mul_zero, Complex.exp_zero, mul_one]
    rw [(FlP.vac_dat P.p (show h + 1 ≤ g.N from hh) x).1]; push_cast; ring
  have e6 : ∀ b, axA g.N h P.p.vac.α b = 0 := fun b => by
    unfold axA
    rw [hq, hp, hp]; simp
  have e7 : ∀ b, P.p.tc h (P.s h) P.c₇ (yc (side M h) c) b = 0 := fun b => by
    have h7 : P.p.tc h (P.s h) P.c₇ (yc (side M h) c) b = if P.p.Rgl h (P.s h) P.c₇ (yc (side M h) c) (bl (n := side M h) b.1.1) then axA g.N h (P.p.cF h (P.s h) (yc (side M h) c) (bl (n := side M h) b.1.1)).α b.1 -
      (if (off b.1.1 b.1.2 : ℕ) = 4 then axA g.N h (P.p.cF h (P.s h) (yc (side M h) c) (bl (n := side M h) b.1.1)).α (refB b.1) else 0) else 0 := rfl
    rw [h7, if_pos (e4 _ _), e3]
    have h8 : (if (off b.1.1 b.1.2 : ℕ) = 4 then axA g.N h P.p.vac.α (refB b.1) else 0) = 0 := by split_ifs with h9; exacts [e6 _, rfl]
    exact (congrArg₂ (· - ·) (e6 b.1) h8).trans (sub_zero (0 : ℝ))
  have hs : ∀ u, P.shf h (∅ : Fam g) (yc (side M h) c) w u + (0 : Lb (side M h) → ℝ) u = 0 := fun u => by
    unfold RPar.shf; rw [Finset.sum_empty]; exact add_zero _
  unfold RPar.cS RPar.cn
  simp only [hs]
  unfold Par.cnf
  refine Prod.ext (funext fun x => ?_) ?_
  · have hx : x ∉ HO (∅ : Fam g) h := by rw [HO_empty hh]; exact Finset.notMem_empty _
    show (if x ∈ HO (∅ : Fam g) h then _ else _) = _
    rw [if_neg hx, e5]
    show _ = (((P.p.ep h)⁻¹ * P.p.x₀ : ℝ) : ℂ)
    simp
  · have h10 : (fun b : frB (side M h) => if b.1.1 ∈ HO (∅ : Fam g) h then (w h).2 b else P.p.tc h (P.s h) P.c₇ (yc (side M h) c) b + P.p.ek h * (0 : ℝ)) = fun _ => 0 := by
      funext b
      have hx : b.1.1 ∉ HO (∅ : Fam g) h := by rw [HO_empty hh]; exact Finset.notMem_empty _
      rw [if_neg hx, e7]; ring
    show fib (n := side M h) (fun _ => (1 : Circle)) (lnk fun b : frB (side M h) => if b.1.1 ∈ HO (∅ : Fam g) h then (w h).2 b else P.p.tc h (P.s h) P.c₇ (yc (side M h) c) b + P.p.ek h * (0 : ℝ)) = fun _ => 1
    rw [h10, lnk_zero]; exact fib_one

theorem eps_pos (he : 0 < P.p.e₀) (h : ℕ) : 0 < P.p.eps h := by unfold Par.eps; positivity
theorem eps_ne (he : 0 < P.p.e₀) (h : ℕ) : P.p.eps h ≠ 0 := (eps_pos he h).ne'

/-- the values at two heights. -/
theorem eps_next {h : ℕ} (hh : h < g.N) : P.p.ep h = Real.sqrt 5 * P.p.eps h := by
  rw [← eps_ep]; unfold Par.eps
  rw [show g.N - h = (g.N - (h + 1)) + 1 by omega, pow_succ]
  have : Real.sqrt 5 ≠ 0 := by positivity
  field_simp

/-- **the energies vanish at the vacuum**, at every height. -/
theorem mS_vac [LamR] {δ Mc gM : ℝ} {k : MinC} (hF1 : MinF1 δ Mc gM k) (h1 : P.p.δ = δ) (h2 : P.p.Mc = Mc) (h3 : P.p.c₀ = k.c₀) (h4 : 0 < P.p.x₀) (h5 : ∀ i, i ≤ g.N → P.p.x₀ * 5 ^ (g.N - i) ≤ k.c₂ ∧ P.p.x₀ * 5 ^ (g.N - i) ≤ k.c₀ ∧ P.p.x₀ * 5 ^ (g.N - i) ≤ P.c₇)
    (h6 : 2 * k.M₁ ∣ M) (he : 0 < P.p.e₀) (w : Wd M) : ∀ (n h : ℕ), h + n = g.N → ∀ (c : ℝ), P.p.eps h * c = P.p.x₀ → ∀ q, (P.Fh h).mS ∅ (yc (side M h) c) w q = 0
  | 0, h, hn, c, hc, q => by
    have e : h = g.N := by omega
    subst e
    rw [LaP.Fh_top]
    show 1 / 2 * ∑ μ : Fin 3, ‖covD (cl fun _ => (1 : Circle)) (fun _ => (c : ℂ)) (q, μ)‖ ^ 2 + lamR * P.p.e₀ ^ 2 * (‖(c : ℂ)‖ ^ 2 - (P.p.x₀ / P.p.e₀) ^ 2) ^ 2 +
      1 / 2 * ∑ r ∈ univ.filter (fun r : Pl (side M g.N) => r.1 = q), (Complex.arg (plaqU (cl fun _ => (1 : Circle)) r) / P.p.e₀) ^ 2 = 0
    have e1 : P.p.eps g.N = P.p.e₀ := by unfold Par.eps; rw [Nat.sub_self, pow_zero, mul_one]
    have e2 : c = P.p.x₀ / P.p.e₀ := by rw [← hc, e1]; field_simp
    simp only [covD_one, plaq_one, Complex.arg_one, norm_zero, zero_div, Complex.norm_real, Real.norm_eq_abs, sq_abs, e2]
    simp
  | n + 1, h, hn, c, hc, q => by
    have hh : h < g.N := by omega
    have hc' : P.p.eps (h + 1) * ((P.p.ep h)⁻¹ * P.p.x₀) = P.p.x₀ := by rw [eps_ep, ← mul_assoc, mul_inv_cancel₀ (show P.p.ep h ≠ 0 from eps_ne he (h + 1)), one_mul]
    rw [C1P.mS_rec hh, cS_vac hF1 h1 h2 h3 h4 h5 h6 hh w hc]
    have ih := mS_vac hF1 h1 h2 h3 h4 h5 h6 he w n (h + 1) (by omega) _ hc'
    have e0 : ∑ t : Offs, (P.Fh (h + 1)).mS ∅ (yc (side M (h + 1)) ((P.p.ep h)⁻¹ * P.p.x₀)) w (pt (n := side M h) q t) = 0 := Finset.sum_eq_zero fun t _ => ih _
    refine (congrArg₂ (· + ·) e0 ?_).trans (add_zero (0 : ℝ))
    show ‖(c : ℂ) - avz (n := side M h) (cl fun _ => (1 : Circle)) (fun _ => (((P.p.ep h)⁻¹ * P.p.x₀ : ℝ) : ℂ)) q‖ ^ 2 = 0
    have e1 : Real.sqrt 5 * ((P.p.ep h)⁻¹ * P.p.x₀) = c := by
      rw [eps_next hh, ← hc]
      have h7 := eps_ne he h
      have h8 : Real.sqrt 5 ≠ 0 := by positivity
      field_simp
    rw [avz_one, e1, sub_self, norm_zero]; norm_num

theorem vac0_eq : P.vac0 = yc (side M 0) P.rho := by
  unfold RPar.vac0 conf yc
  refine Prod.ext (funext fun x => ?_) (funext fun b => ?_)
  · show ((P.rho + 0 : ℝ) : ℂ) = _; rw [add_zero]
  · show Circle.exp (P.p.eh 0 * 0) = _; rw [mul_zero, Circle.exp_zero]

/-- the numbers at the vacuum, from good parameters. -/
theorem good_vac [LamR] {A : RBase} {K cR η : ℝ} (hK : 1 ≤ K) (hcR : 0 < cR) (hP : P.Good A K cR η) (h1 : η ≤ A.k.c₂) (h2 : η ≤ A.k.c₀) (h3 : η ≤ cR) :
    ∀ i, i ≤ g.N → P.p.x₀ * 5 ^ (g.N - i) ≤ A.k.c₂ ∧ P.p.x₀ * 5 ^ (g.N - i) ≤ A.k.c₀ ∧ P.p.x₀ * 5 ^ (g.N - i) ≤ P.c₇ := fun i hi => by
  have h4 : P.p.x₀ * 5 ^ (g.N - i) ≤ η := by
    refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) hP.x_pos.le) (?_ : P.p.x₀ * 5 ^ (g.N - 0) ≤ η)
    exact hP.x_le
  have h5 : cR ≤ P.c₇ := by rw [hP.c₇_eq]; exact le_mul_of_one_le_left hcR.le hK
  exact ⟨h4.trans h1, h4.trans h2, h4.trans (h3.trans h5)⟩

end IbP

/-- **the energies of the empty family vanish at the vacuum.** -/
theorem vacZero [LamR] : VacZero := by
  intro δ Mc gM k hδ hMc hgM hgM1 hF1 hF3 hHol
  refine ⟨1, 1, 1, one_pos, le_rfl, le_rfl, one_pos, 1, one_pos, fun A hA hAδ hAM hAg hAk hAγ κ₁ ε _ _ => ⟨1, 1, le_rfl, le_rfl, fun K hK => ⟨1, one_pos, fun cR hcR _ => ?_⟩⟩⟩
  refine ⟨min cR (min A.k.c₂ A.k.c₀), lt_min hcR (lt_min A.k.c₂_pos A.k.c₀_pos), fun M κ _ g P hP w q => ?_⟩
  have h := IbP.good_vac hK hcR hP ((min_le_right _ _).trans (min_le_left _ _)) ((min_le_right _ _).trans (min_le_right _ _)) (min_le_left _ _)
  have h1 := IbP.mS_vac hA.F1 hP.hδ hP.hMc hP.hc₀ hP.x_pos h hP.div hP.e_pos w g.N 0 (Nat.zero_add _) P.rho (StF.eps_rho hP.e_pos) q
  rw [IbP.vac0_eq]; exact h1

end

end PaperLean

#print axioms PaperLean.vacZero
