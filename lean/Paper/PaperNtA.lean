import PaperNTs
import PaperSumProof
import PaperHeldUse

/-!
# A function of the averaged links in the exact formula, part 1: the sum over the structures

A function of the links of the unit lattice, evaluated at the averaged links, can be pulled through every step of the representation, because the links of a step are `fib v u` with the average exactly `v`. `sumU` : the sum over the valid structures (T4) with this function.
-/

set_option autoImplicit false

open Finset MeasureTheory
open scoped BigOperators Classical ENNReal

namespace PaperLean

noncomputable section

namespace NtU

/-! ## pulling a function of the averages through a step -/

section Pull

variable {n : ℕ} [NeZero n]

theorem eff_av (Y' : Yy n) (Y : Yy (5 * n)) : avuC (eff Y' Y).2 = Y'.2 := AvP.avuC_fib _ _

theorem stepOp_U (G : Yy (5 * n) → ℂ) (θ : Yy (5 * n) → Yy n → ℝ) (V : (Bo n → Circle) → ℂ) :
    stepOp (fun Y => G Y * V (avuC Y.2)) θ = fun Y' => stepOp G θ Y' * V Y'.2 := by
  funext Y'
  unfold stepOp
  rw [← integral_mul_const]
  refine integral_congr_ae (Filter.Eventually.of_forall fun Y => ?_)
  show G (eff Y' Y) * V (avuC (eff Y' Y).2) * _ = G (eff Y' Y) * _ * V Y'.2
  rw [eff_av]; ring

theorem stepOpZ_U (G : Yy (5 * n) → Cl (5 * n) → ℂ) (θ : Yy (5 * n) → Cl (5 * n) → Yy n → ℝ) (V : (Bo n → Circle) → ℂ) :
    stepOpZ (fun Y m => G Y m * V (avuC Y.2)) θ = fun Y' => stepOpZ G θ Y' * V Y'.2 := by
  funext Y'
  unfold stepOpZ
  rw [← integral_mul_const]
  refine integral_congr_ae (Filter.Eventually.of_forall fun Y => ?_)
  show (∑' m, G (eff Y' Y) m * V (avuC (eff Y' Y).2) * _) * _ = (∑' m, G (eff Y' Y) m * _) * _ * V Y'.2
  rw [eff_av]
  have h : ∀ m, G (eff Y' Y) m * V Y'.2 * ((θ (eff Y' Y) m Y' : ℝ) : ℂ) = G (eff Y' Y) m * ((θ (eff Y' Y) m Y' : ℝ) : ℂ) * V Y'.2 := fun m => by ring
  simp only [h, tsum_mul_right]
  ring

end Pull

/-! ## the averages of all steps -/

section AvN

variable {M : ℕ} [NeZero M]

theorem ms_avN : ∀ i, Measurable (avN (M := M) i)
  | 0 => measurable_id
  | i + 1 => (ms_avN i).comp (AvP.meas_avuC (n := side M i))

theorem avN_gu : ∀ (i : ℕ) (lam : Si (side M i) → Circle), ∃ lam' : Si (side M 0) → Circle, ∀ u : Bo (side M i) → Circle, avN i (guC lam u) = guC lam' (avN i u)
  | 0, lam => ⟨lam, fun _ => rfl⟩
  | i + 1, lam => by
    obtain ⟨lam', h⟩ := avN_gu i fun y => lam (corner (n := side M i) y)
    refine ⟨lam', fun u => ?_⟩
    show avN i (avuC (n := side M i) (guC lam u)) = guC lam' (avN i (avuC (n := side M i) u))
    rw [← h]
    exact congrArg (avN i) (AvP.avuC_guC (n := side M i) lam u)

theorem U_inv {E : Type} {U : (Bo (side M 0) → Circle) → E} (hU : ∀ (lam : Si (side M 0) → Circle) v, U (guC lam v) = U v) (i : ℕ) (lam : Si (side M i) → Circle) (u : Bo (side M i) → Circle) : U (avN i (guC lam u)) = U (avN i u) := by
  obtain ⟨lam', h⟩ := avN_gu i lam
  rw [h, hU]

end AvN

section Dns

variable {M κ : ℕ} [NeZero M] {g : Geom M κ} (P : RPar g) (K : ℝ)

theorem dns_U [LamR] (s : Str g.p) (U : (Bo (side M 0) → Circle) → ℂ) : ∀ (j : ℕ) (G : Yy (side M j) → ℂ) (y : Yy (side M 0)),
    P.dnsS K s j (fun Y => G Y * U (avN j Y.2)) y = P.dnsS K s j G y * U y.2 := by
  intro j
  induction j with
  | zero => intro G y; rfl
  | succ j ih =>
    intro G y
    have h : stepOp (n := side M j) (fun Y => G Y * U (avN (j + 1) Y.2)) (P.thS K j (RRs s (j + 1)) (Dps s (j + 1)) (s.t j)) =
        fun Y' => stepOp (n := side M j) G (P.thS K j (RRs s (j + 1)) (Dps s (j + 1)) (s.t j)) Y' * U (avN j Y'.2) :=
      stepOp_U (n := side M j) G _ fun v => U (avN j v)
    show P.dnsS K s j (stepOp (n := side M j) (fun Y => G Y * U (avN (j + 1) Y.2)) (P.thS K j (RRs s (j + 1)) (Dps s (j + 1)) (s.t j))) y = _
    rw [h, ih]
    rfl

/-- the function on the lattice of height `n` that the first step leaves, for a general function of the finest level. -/
def fstG [LamR] (s : Str g.p) (n : ℕ) (G : Yy (5 * side M n) → Cl (5 * side M n) → ℂ) : Yy (side M n) → ℂ := stepOpZ (n := side M n) G (P.thZ K n (RRs s (n + 1)) (s.t n))

/-- the integral of a structure, for a general function of the finest level. -/
def ISg [LamR] (Pw : ℝ) (n : ℕ) (G : Yy (5 * side M n) → Cl (5 * side M n) → ℂ) (s : Str g.p) : ℂ :=
  ∫ x in rangeL (n := M) (P.p.eh 0) P.rho, ((labD (P.p.eh 0) P.rho x * (∏ u ∈ s.fl, (1 - chU Pw x u)) * (∏ u ∈ univ \ s.fl, chU Pw x u) * P.omW K 0 (Dps s 0) (conf (P.p.eh 0) P.rho x) : ℝ) : ℂ) *
    P.dnsS K s n (fstG P K s n G) (conf (P.p.eh 0) P.rho x)

theorem ISg_inv [LamR] (Pw : ℝ) {n : ℕ} (G : Yy (5 * side M n) → Cl (5 * side M n) → ℂ) (s : Str g.p) (hs : ∃ h, h ≤ n ∧ ¬ ((g.p h).geo (RRs s (h + 1))).IsStr (s.t h)) : ISg P K Pw n G s = 0 := by
  have h1 : P.dnsS K s n (fstG P K s n G) = fun _ => 0 := by
    obtain ⟨h, hh, hn⟩ := hs
    rcases Nat.lt_or_eq_of_le hh with h2 | h2
    · exact SuP.dns_inv P K s n _ ⟨h, h2, hn⟩
    · subst h2
      have h3 : P.thZ K h (RRs s (h + 1)) (s.t h) = fun _ _ _ => 0 := by
        funext Y m Y'
        exact if_neg hn
      have h4 : fstG P K s h G = fun _ => 0 := by
        unfold fstG
        rw [h3]
        exact SuP.stepOpZ_zero _
      rw [h4]
      exact SuP.dns_zero P K s h
  unfold ISg
  simp only [h1, mul_zero, integral_zero]

end Dns

/-! ## the sum over the structures for a general function -/

section Main

variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {K : ℝ}

/-- the proof of `SuP.sum_at` for a general gauge invariant function `G` of the finest level. -/
theorem sum_gen [LamR] (h2 : RepFirst) (h3 : RepHistW) (he : 0 < P.p.e₀) (hx : 0 < P.p.x₀)
    (H1 : ∀ h, h < g.N → ∀ (Rm Dp : Finset (Si (side M (h + 1)))) (t : Trip (g.p h)), Fac (n := side M h) (P.thS K h Rm Dp t))
    (H2 : ∀ i, i < g.N → ∀ Dp : Finset (Si (side M i)), Measurable (P.omW K i Dp) ∧ GInv (P.omW K i Dp))
    (H3 : ∀ h, h + 1 < g.N → ∀ (Rm Dp : Finset (Si (side M (h + 1)))) (Y : Yy (side M (h + 1))) (ψ : Si (side M h) → ℂ),
      ∑ t : Trip (g.p h), P.thS K h Rm Dp t Y (ψ, avuC (n := side M h) Y.2) * P.omW K h (dpV (g := g) h Rm t.1) (ψ, avuC (n := side M h) Y.2) = P.omW K (h + 1) Dp Y)
    {n : ℕ} (hN : g.N = n + 1)
    (σ : (Si (5 * side M n) → Circle) → Yy (5 * side M n) → Cl (5 * side M n) ≃ Cl (5 * side M n))
    (H4 : ∀ (Rm : Finset (Si (side M (n + 1)))) (t : Trip (g.p n)), FacZ σ (P.thZ K n Rm t))
    (H5 : ∀ (Rm : Finset (Si (side M (n + 1)))) (Y : Yy (5 * side M n)) (m : Cl (5 * side M n)) (ψ : Si (side M n) → ℂ),
      ∑ t : Trip (g.p n), P.thZ K n Rm t Y m (ψ, avuC Y.2) * P.omW K n (dpV (g := g) n Rm t.1) (ψ, avuC Y.2) = 1)
    (Pw : ℝ) (G : Yy (5 * side M n) → Cl (5 * side M n) → ℂ) (hGm : ∀ m, Measurable fun Y => G Y m) (hGf : ∫⁻ Y, ∑' m, ENNReal.ofReal ‖G Y m‖ ∂(volY (5 * side M n)) ≠ ⊤)
    (hGi : ∀ lam Y m, G (gY lam Y) (σ lam Y m) = G Y m) (B : Finset (Fin 2)) :
    ∫ Y, ∑' m, G Y m ∂(volY (5 * side M n)) =
      ∑ t : Trip (g.p n), ∑ tt : (∀ h : Fin n, Trip (g.p h)), ∑ fl : Finset (NewLeanP5.A0Var M), ISg P K Pw n G (SuP.mk n B t tt fl) := by
  have hnN : n < g.N := by omega
  let RB : Finset (Si (side M (n + 1))) := B.biUnion fun i => g.bx i (n + 1)
  -- the first step
  have hR1 := (h2 (side M n) G σ hGm hGf hGi (Finset (El (side M n)) × Finset (El (side M n)) × Finset (g.p n).Q) (fun t Y m Y' => P.thZ K n RB t Y m Y' * P.omW K n (dpV (g := g) n RB t.1) Y')
    (fun t => SuP.facZ_mul (H4 RB t) (H2 n hnN _).1 (SuP.omW_le P K n _) (H2 n hnN _).2) (H5 RB)).2
  have hR2 : ∀ t : Trip (g.p n), Measurable (stepOpZ G (P.thZ K n RB t)) ∧ Integrable (stepOpZ G (P.thZ K n RB t)) (volY (side M n)) ∧ GInv (stepOpZ G (P.thZ K n RB t)) := by
    intro t
    have h4 := (h2 (side M n) G σ hGm hGf hGi Bool (fun b => if b then P.thZ K n RB t else fun Y m Y' => 1 - P.thZ K n RB t Y m Y') (fun b => by
      cases b
      · simp only [Bool.false_eq_true, if_false]; exact SuP.facZ_sub (H4 RB t)
      · simp only [if_true]; exact H4 RB t) (fun Y m ψ => by rw [Fintype.sum_bool]; simp)).1 true
    simpa using h4
  rw [hR1]
  refine sum_congr rfl fun t _ => ?_
  -- the other steps
  let S := SuP.S0 P K H1 H2 H3
  let r : Finset (Si (side M n)) × Finset (Si (side M n)) := (nextR (g.p n) RB t, dpV (g := g) n RB t.1)
  let t₀ : ∀ h, Trip (g.p h) := fun h => (SuP.mk n B t (fun _ => (∅, ∅, ∅)) ∅).t h
  obtain ⟨m1, m2, m3⟩ := hR2 t
  obtain ⟨hR3, hR4⟩ := h3 M S t₀ n r (stepOpZ G (P.thZ K n RB t)) m1 m2 m3
  have h4 : ∫ Y', stepOpZ G (fun Y m Y' => P.thZ K n RB t Y m Y' * P.omW K n (dpV (g := g) n RB t.1) Y') Y' ∂(volY (side M n)) = ∫ Y, stepOpZ G (P.thZ K n RB t) Y * (S.om n r Y : ℂ) ∂(volY (side M n)) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun Y => ?_)
    show _ = stepOpZ G (P.thZ K n RB t) Y * (SuP.omT P K n r Y : ℂ)
    rw [SuP.omT_lt P K hnN]
    exact SuP.stepOpZ_mul G _ _ Y
  refine (h4.trans hR3).trans (sum_congr rfl fun tt _ => ?_)
  obtain ⟨q1, q2, q3⟩ := hR4 (fun h => if hh : h < n then tt ⟨h, hh⟩ else t₀ h)
  -- one history
  have hE0 : 0 < P.p.eh 0 := by unfold Par.eh; positivity
  have hρ : 0 < P.rho := by unfold RPar.rho Par.xh; positivity
  have h5 : ∀ fl, S.dens n r (stepOpZ G (P.thZ K n RB t)) (fun h => if hh : h < n then tt ⟨h, hh⟩ else t₀ h) = P.dnsS K (SuP.mk n B t tt fl) n (fstG P K (SuP.mk n B t tt fl) n G) ∧
      S.last n r (fun h => if hh : h < n then tt ⟨h, hh⟩ else t₀ h) = SuP.his (SuP.mk n B t tt fl) 0 := by
    intro fl
    have a1 : RRs (SuP.mk n B t tt fl) (n + 1) = RB := by
      unfold RRs
      rw [Str.R, if_neg (by omega)]
      rfl
    have b1 : (SuP.mk n B t tt fl).t n = t := SuP.mk_n t tt fl
    have a2 : SuP.his (SuP.mk n B t tt fl) n = r := by
      refine Prod.ext ((SuP.RRs_lt _ hnN).trans ?_) ?_
      · rw [a1]; exact congrArg (nextR (g.p n) RB) b1
      · show dpV (g := g) n (RRs (SuP.mk n B t tt fl) (n + 1)) ((SuP.mk n B t tt fl).t n).1 = dpV (g := g) n RB t.1
        rw [a1]; exact congrArg (fun t' : Trip (g.p n) => dpV (g := g) n RB t'.1) b1
    have a3 : fstG P K (SuP.mk n B t tt fl) n G = stepOpZ G (P.thZ K n RB t) := by
      unfold fstG
      rw [a1]
      exact congrArg (fun t' : Trip (g.p n) => stepOpZ G (P.thZ K n RB t')) b1
    have a4 := SuP.dens_eq P K H1 H2 H3 (SuP.mk n B t tt fl) n hnN (stepOpZ G (P.thZ K n RB t)) (fun h => if hh : h < n then tt ⟨h, hh⟩ else t₀ h) fun h hh => (dif_pos hh).trans (SuP.mk_lt t tt fl hh).symm
    rw [a2] at a4
    rw [a3]
    exact a4
  have h6 := SuP.unit_split (M := M) hE0 hρ Pw _ (S.om 0 (S.last n r fun h => if hh : h < n then tt ⟨h, hh⟩ else t₀ h)) q1 q2 q3 (S.om_meas 0 _) (fun Y => by
    have h8 : ∀ r', |SuP.omT P K 0 r' Y| ≤ 1 := fun r' => by rw [SuP.omT_lt P K (show 0 < g.N by omega)]; exact SuP.omW_le P K 0 _ Y
    exact h8 _) (S.om_inv 0 _)
  refine h6.trans (sum_congr rfl fun fl _ => ?_)
  rw [(h5 fl).1, (h5 fl).2]
  have h7 : S.om 0 (SuP.his (SuP.mk n B t tt fl) 0) = P.omW K 0 (Dps (SuP.mk n B t tt fl) 0) := SuP.omT_lt P K (show 0 < g.N by omega) _
  rw [h7]
  rfl

/-- the weight of the model with a function of the averaged links. -/
def GU [LamR] (P : RPar g) (n : ℕ) (U : (Bo (side M 0) → Circle) → ℂ) (Y : Yy (5 * side M n)) (m : Cl (5 * side M n)) : ℂ :=
  (wgt0 (lamR * P.p.e₀ ^ 2) (P.p.x₀ / P.p.e₀) (2 * P.μ₀ * P.p.e₀ ^ 2) Y (curvC P.p.e₀ Y.2 m.1) : ℂ) * U (avN n (avuC (n := side M n) Y.2))

theorem GU_lint [LamR] (P : RPar g) (n : ℕ) (he : 0 < P.p.e₀) (hx : 0 < P.p.x₀) {U : (Bo (side M 0) → Circle) → ℂ} {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ v, ‖U v‖ ≤ C) :
    ∫⁻ Y, ∑' m, ENNReal.ofReal ‖GU P n U Y m‖ ∂(volY (5 * side M n)) ≠ ⊤ := by
  have h4 := StP.lint_sE_ne_top (n := 5 * side M n) (SuP.cfP P he hx) rfl
  have h5 : ∀ Y, ∑' m, ENNReal.ofReal ‖GU P n U Y m‖ ≤ ENNReal.ofReal C * StP.sE (SuP.cfP P he hx).γ (SuP.cfP P he hx).lam (SuP.cfP P he hx).ρ0 (SuP.cfP P he hx).δm Y := by
    intro Y
    unfold StP.sE
    rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun m => ?_
    rw [← ENNReal.ofReal_mul hC0]
    refine ENNReal.ofReal_le_ofReal ?_
    unfold GU
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (StP.wgt0_nonneg _ _ _ _ _), mul_comm]
    exact mul_le_mul_of_nonneg_right (hC _) (StP.wgt0_nonneg _ _ _ _ _)
  refine ne_top_of_le_ne_top ?_ (lintegral_mono h5)
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top h4

theorem GU_meas [LamR] (P : RPar g) (n : ℕ) {U : (Bo (side M 0) → Circle) → ℂ} (hU : Measurable U) (m : Cl (5 * side M n)) : Measurable fun Y => GU P n U Y m :=
  (Complex.measurable_ofReal.comp (StP.meas_wgt0 P.p.e₀ (lamR * P.p.e₀ ^ 2) (P.p.x₀ / P.p.e₀) (2 * P.μ₀ * P.p.e₀ ^ 2) m.1)).mul
    (hU.comp ((ms_avN n).comp ((AvP.meas_avuC (n := side M n)).comp measurable_snd)))

/-- **T4 with a function of the averaged links.** -/
theorem sumU [LamR] (h1 : SchLaw) (h2 : RepFirst) (h3 : RepHistW) : RLem fun _ K _ => fun {M _} _ {g} P => ∀ n, g.N = n + 1 → ∀ (Pw : ℝ) (U : (Bo (side M 0) → Circle) → ℂ), Measurable U → (∃ C, ∀ v, ‖U v‖ ≤ C) →
    (∀ (lam : Si (side M 0) → Circle) v, U (guC lam v) = U v) → ∀ B : Finset (Fin 2),
    ∫ Y, ∑' m, GU P n U Y m ∂(volY (5 * side M n)) = ∑ᶠ s ∈ {s : Str g.p | s.Valid g.N g.bx ∧ s.mks = B}, ISg P K Pw n (GU P n U) s := by
  refine RLem.impG h1 fun A K cR η M κ _ g P hG H n hN Pw U hU hUb hUi B => ?_
  obtain ⟨H1, H2, H3, H4⟩ := H
  obtain ⟨⟨σ, hσ, H4⟩, H5⟩ := H4 n hN.symm
  obtain ⟨C, hC⟩ := hUb
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC fun _ => 1)
  have hGi : ∀ lam Y m, GU P n U (gY lam Y) (σ lam Y m) = GU P n U Y m := by
    intro lam Y m
    have h4 : wgt0 (lamR * P.p.e₀ ^ 2) (P.p.x₀ / P.p.e₀) (2 * P.μ₀ * P.p.e₀ ^ 2) (gY lam Y) (curvC P.p.e₀ Y.2 m.1) = wgt0 (lamR * P.p.e₀ ^ 2) (P.p.x₀ / P.p.e₀) (2 * P.μ₀ * P.p.e₀ ^ 2) Y (curvC P.p.e₀ Y.2 m.1) := StP.wgt0_gY _ _ _ lam Y _
    show (wgt0 _ _ _ (gY lam Y) (curvC P.p.e₀ (guC lam Y.2) (σ lam Y m).1) : ℂ) * U (avN (n + 1) (guC (m := side M (n + 1)) lam Y.2)) = _
    rw [hσ lam Y m, h4]
    exact congrArg (fun z : ℂ => (wgt0 (lamR * P.p.e₀ ^ 2) (P.p.x₀ / P.p.e₀) (2 * P.μ₀ * P.p.e₀ ^ 2) Y (curvC P.p.e₀ Y.2 m.1) : ℂ) * z) (U_inv hUi (n + 1) lam Y.2)
  rw [sum_gen h2 h3 hG.e_pos hG.x_pos H1 H2 H3 hN σ H4 H5 Pw (GU P n U) (GU_meas P n hU) (GU_lint P n hG.e_pos hG.x_pos hC0 hC) hGi B]
  exact SuP.sum_valid hN B (ISg P K Pw n (GU P n U)) fun s hs => ISg_inv P K Pw _ s hs

/-- the integral of a structure with a function of the averaged links: the function stands under the integral over the labels, at the links of the configuration. -/
theorem ISg_GU [LamR] (Pw : ℝ) (n : ℕ) (U : (Bo (side M 0) → Circle) → ℂ) (s : Str g.p) (X : (Pl (5 * side M n) → ℝ) → ℂ) (hX : ∀ F, X F = 1) :
    ISg P K Pw n (GU P n U) s = ∫ x in rangeL (n := M) (P.p.eh 0) P.rho, ((labD (P.p.eh 0) P.rho x * (∏ u ∈ s.fl, (1 - chU Pw x u)) * (∏ u ∈ univ \ s.fl, chU Pw x u) * P.omW K 0 (Dps s 0) (conf (P.p.eh 0) P.rho x) : ℝ) : ℂ) *
      P.dnsS K s n (P.fstS K s n X) (conf (P.p.eh 0) P.rho x) * U (conf (P.p.eh 0) P.rho x : Yy (side M 0)).2 := by
  have h1 : fstG P K s n (GU P n U) = fun Y' => P.fstS K s n X Y' * U (avN n Y'.2) := by
    have h2 := stepOpZ_U (n := side M n) (fun Y m => (wgt0 (lamR * P.p.e₀ ^ 2) (P.p.x₀ / P.p.e₀) (2 * P.μ₀ * P.p.e₀ ^ 2) Y (curvC P.p.e₀ Y.2 m.1) : ℂ) * X (curvC P.p.e₀ Y.2 m.1)) (P.thZ K n (RRs s (n + 1)) (s.t n)) fun v => U (avN n v)
    refine Eq.trans ?_ h2
    unfold fstG
    congr 1
    funext Y m
    unfold GU
    rw [hX, mul_one]
  unfold ISg
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  show _ * P.dnsS K s n (fstG P K s n (GU P n U)) (conf (P.p.eh 0) P.rho x) = _
  rw [h1, dns_U P K s U n (P.fstS K s n X)]
  ring

end Main

end NtU

end

end PaperLean

#print axioms PaperLean.NtU.sumU
#print axioms PaperLean.NtU.ISg_GU
