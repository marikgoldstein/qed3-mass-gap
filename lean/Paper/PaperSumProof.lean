import PaperModG
import PaperStartProof
import PaperUnitProof
import PaperStrcProof
import PaperChnW

/-!
# The integral of the model as a sum over the structures of all steps: proof of `SumStr`

1. `RepFirst` for the first step with the factors `thZ` times the window on the new field. 2. `RepHistW` for the other steps: the scheme `S0`. 3. The cutoffs of the unit labels and the unitary gauge. 4. The structures of all steps, with the failed labels, are the triples of the steps together with the set of failed labels; the integral of a structure that is not valid vanishes.
-/

set_option autoImplicit false

open Finset MeasureTheory
open scoped BigOperators Classical ENNReal

namespace PaperLean

noncomputable section

namespace SuP

section First

variable {n : ℕ} [NeZero n]

theorem facZ_mul {σ : (Si (5 * n) → Circle) → Yy (5 * n) → Cl (5 * n) ≃ Cl (5 * n)} {θ : Yy (5 * n) → Cl (5 * n) → Yy n → ℝ} (h : FacZ σ θ) {ω : Yy n → ℝ} (h1 : Measurable ω) (h2 : ∀ Y, |ω Y| ≤ 1) (h3 : GInv ω) :
    FacZ σ fun Y m Y' => θ Y m Y' * ω Y' where
  meas := fun m => (h.meas m).mul (h1.comp measurable_snd)
  bdd := by
    obtain ⟨B, hB⟩ := h.bdd
    refine ⟨B, fun Y m Y' => ?_⟩
    rw [abs_mul]
    have h4 := hB Y m Y'
    have h5 := abs_nonneg (θ Y m Y')
    exact (mul_le_of_le_one_right h5 (h2 Y')).trans h4
  block := fun lam hl Y m Y' => by simp only [h.block lam hl Y m Y']
  coarse := fun lam Y m Y' => by simp only [h.coarse lam Y m Y', h3 lam Y']

theorem facZ_sub {σ : (Si (5 * n) → Circle) → Yy (5 * n) → Cl (5 * n) ≃ Cl (5 * n)} {θ : Yy (5 * n) → Cl (5 * n) → Yy n → ℝ} (h : FacZ σ θ) : FacZ σ fun Y m Y' => 1 - θ Y m Y' where
  meas := fun m => measurable_const.sub (h.meas m)
  bdd := by
    obtain ⟨B, hB⟩ := h.bdd
    refine ⟨1 + B, fun Y m Y' => ?_⟩
    have h4 := abs_sub 1 (θ Y m Y')
    rw [abs_one] at h4
    linarith [hB Y m Y']
  block := fun lam hl Y m Y' => by simp only [h.block lam hl Y m Y']
  coarse := fun lam Y m Y' => by simp only [h.coarse lam Y m Y']

theorem stepOpZ_mul (G : Yy (5 * n) → Cl (5 * n) → ℂ) (θ : Yy (5 * n) → Cl (5 * n) → Yy n → ℝ) (ω : Yy n → ℝ) (Y' : Yy n) : stepOpZ G (fun Y m Y' => θ Y m Y' * ω Y') Y' = stepOpZ G θ Y' * (ω Y' : ℂ) := by
  unfold stepOpZ
  rw [← integral_mul_const]
  refine integral_congr_ae (Filter.Eventually.of_forall fun Y => ?_)
  show (∑' m, G (eff Y' Y) m * ((θ (eff Y' Y) m Y' * ω Y' : ℝ) : ℂ)) * _ = (∑' m, G (eff Y' Y) m * ((θ (eff Y' Y) m Y' : ℝ) : ℂ)) * _ * _
  have h1 : ∀ m, G (eff Y' Y) m * ((θ (eff Y' Y) m Y' * ω Y' : ℝ) : ℂ) = G (eff Y' Y) m * ((θ (eff Y' Y) m Y' : ℝ) : ℂ) * (ω Y' : ℂ) := fun m => by push_cast; ring
  simp only [h1, tsum_mul_right]
  ring

theorem stepOpZ_zero (G : Yy (5 * n) → Cl (5 * n) → ℂ) : stepOpZ G (fun _ _ _ => 0) = fun _ => (0 : ℂ) := by
  funext Y'
  unfold stepOpZ
  simp

theorem stepOp_zero' (G : Yy (5 * n) → ℂ) : stepOp G (fun _ _ => 0) = fun _ : Yy n => (0 : ℂ) := by
  funext Y'
  unfold stepOp
  simp

theorem stepOp_zero (θ : Yy (5 * n) → Yy n → ℝ) : stepOp (fun _ => (0 : ℂ)) θ = fun _ => (0 : ℂ) := by
  funext Y'
  unfold stepOp
  simp

end First

section Scheme

variable {M κ : ℕ} [NeZero M] {g : Geom M κ} (P : RPar g) (K : ℝ)

theorem omW_le (i : ℕ) (Dp : Finset (Si (side M i))) (Y : Yy (side M i)) : |P.omW K i Dp Y| ≤ 1 := by
  unfold RPar.omW; split_ifs <;> simp

theorem crn_ne {n : ℕ} [NeZero n] (e : EC n) : (crn e).Nonempty := by
  rcases e with x | b | q
  · exact ⟨x, mem_singleton_self x⟩
  · exact ⟨b.1, mem_insert_self _ _⟩
  · exact ⟨q.1, mem_insert_self _ _⟩

theorem omW_univ (i : ℕ) (Y : Yy (side M i)) : P.omW K i univ Y = 1 := by
  unfold RPar.omW
  refine if_pos fun e he => ?_
  obtain ⟨z, hz⟩ := crn_ne e
  exact absurd (mem_univ z) (disjoint_left.1 he hz)

variable [LamR]
variable (H1 : ∀ h, h < g.N → ∀ (Rm Dp : Finset (Si (side M (h + 1)))) (t : Trip (g.p h)), Fac (n := side M h) (P.thS K h Rm Dp t))
  (H2 : ∀ i, i < g.N → ∀ Dp : Finset (Si (side M i)), Measurable (P.omW K i Dp) ∧ GInv (P.omW K i Dp))
  (H3 : ∀ h, h + 1 < g.N → ∀ (Rm Dp : Finset (Si (side M (h + 1)))) (Y : Yy (side M (h + 1))) (ψ : Si (side M h) → ℂ),
    ∑ t : Trip (g.p h), P.thS K h Rm Dp t Y (ψ, avuC (n := side M h) Y.2) * P.omW K h (dpV (g := g) h Rm t.1) (ψ, avuC (n := side M h) Y.2) = P.omW K (h + 1) Dp Y)

theorem fac_const {n : ℕ} (c : ℝ) : Fac (n := n) fun _ _ => c := ⟨measurable_const, ⟨|c|, fun _ _ => le_rfl⟩, fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩

/-- the factors, the histories, the windows of the scheme: those of the steps for `h + 1 < N`, trivial ones from there on. -/
def thT (h : ℕ) (r : Finset (Si (side M (h + 1))) × Finset (Si (side M (h + 1)))) (t : Trip (g.p h)) : Yy (5 * side M h) → Yy (side M h) → ℝ :=
  if h + 1 < g.N then P.thS K h r.1 r.2 t else fun _ _ => if t = (∅, ∅, ∅) then 1 else 0
def nxT (h : ℕ) (r : Finset (Si (side M (h + 1))) × Finset (Si (side M (h + 1)))) (t : Trip (g.p h)) : Finset (Si (side M h)) × Finset (Si (side M h)) :=
  if h + 1 < g.N then (nextR (g.p h) r.1 t, dpV (g := g) h r.1 t.1) else (∅, univ)
def omT (h : ℕ) (r : Finset (Si (side M h)) × Finset (Si (side M h))) : Yy (side M h) → ℝ := if h < g.N then P.omW K h r.2 else fun _ => 1

theorem thT_lt {h : ℕ} (hh : h + 1 < g.N) (r) (t : Trip (g.p h)) : thT P K h r t = P.thS K h r.1 r.2 t := if_pos hh
theorem thT_ge {h : ℕ} (hh : ¬ h + 1 < g.N) (r) (t : Trip (g.p h)) : thT P K h r t = fun _ _ => if t = (∅, ∅, ∅) then 1 else 0 := if_neg hh
theorem nxT_lt {h : ℕ} (hh : h + 1 < g.N) (r) (t : Trip (g.p h)) : nxT (g := g) h r t = (nextR (g.p h) r.1 t, dpV (g := g) h r.1 t.1) := if_pos hh
theorem nxT_ge {h : ℕ} (hh : ¬ h + 1 < g.N) (r) (t : Trip (g.p h)) : nxT (g := g) h r t = (∅, univ) := if_neg hh
theorem omT_lt {h : ℕ} (hh : h < g.N) (r) : omT P K h r = P.omW K h r.2 := if_pos hh
theorem omT_ge {h : ℕ} (hh : ¬ h < g.N) (r) : omT P K h r = fun _ => 1 := if_neg hh
theorem omT_univ (h : ℕ) (Y : Yy (side M h)) : omT P K h (∅, univ) Y = 1 := by
  by_cases hh : h < g.N
  · rw [omT_lt P K hh]; exact omW_univ P K h Y
  · rw [omT_ge P K hh]

include H1 in
theorem facT (h : ℕ) (r) (t : Trip (g.p h)) : Fac (n := side M h) (thT P K h r t) := by
  by_cases hh : h + 1 < g.N
  · rw [thT_lt P K hh]; exact H1 h (by omega) r.1 r.2 t
  · rw [thT_ge P K hh]; exact fac_const _

include H3 in
theorem sumT (h : ℕ) (r : Finset (Si (side M (h + 1))) × Finset (Si (side M (h + 1)))) (Y : Yy (5 * side M h)) (ψ : Si (side M h) → ℂ) :
    ∑ t : Trip (g.p h), thT P K h r t Y (ψ, avuC Y.2) * omT P K h (nxT (g := g) h r t) (ψ, avuC Y.2) = omT P K (h + 1) r Y := by
  by_cases hh : h + 1 < g.N
  · rw [omT_lt P K hh]
    refine Eq.trans (sum_congr rfl fun t _ => ?_) (H3 h hh r.1 r.2 Y ψ)
    rw [thT_lt P K hh, nxT_lt hh, omT_lt P K (show h < g.N by omega)]
  · rw [omT_ge P K hh]
    have h1 : ∀ t : Trip (g.p h), thT P K h r t Y (ψ, avuC Y.2) * omT P K h (nxT (g := g) h r t) (ψ, avuC Y.2) = if t = (∅, ∅, ∅) then 1 else 0 := by
      intro t
      rw [thT_ge P K hh, nxT_ge hh, omT_univ, mul_one]
    rw [sum_congr rfl fun t _ => h1 t]
    exact (Finset.sum_ite_eq' univ _ _).trans (if_pos (mem_univ _))

/-- the scheme of the steps below the first one; the steps from the height `N` on are trivial. -/
def S0 : SchW M where
  R := fun h => Finset (Si (side M h)) × Finset (Si (side M h))
  T := fun h => Trip (g.p h)
  fT := fun h => (inferInstance : Fintype (Finset (El (side M h)) × Finset (El (side M h)) × Finset (g.p h).Q))
  θ := fun h r t => thT P K h r t
  nx := fun h r t => nxT (g := g) h r t
  om := fun h r => omT P K h r
  fac := fun h r t => facT P K H1 h r t
  om_meas := fun h r => by
    by_cases hh : h < g.N
    · rw [omT_lt P K hh]; exact (H2 h hh r.2).1
    · rw [omT_ge P K hh]; exact measurable_const
  om_bdd := fun h r => ⟨1, fun Y => by
    by_cases hh : h < g.N
    · rw [omT_lt P K hh]; exact omW_le P K h r.2 Y
    · rw [omT_ge P K hh]; simp⟩
  om_inv := fun h r => by
    by_cases hh : h < g.N
    · rw [omT_lt P K hh]; exact (H2 h hh r.2).2
    · rw [omT_ge P K hh]; exact fun _ _ => rfl
  sum := fun h r Y ψ => sumT P K H3 h r Y ψ

/-- the history of a structure at the height `j`. -/
def his (s : Str g.p) (j : ℕ) : Finset (Si (side M j)) × Finset (Si (side M j)) := (RRs s j, Dps s j)

theorem RRs_lt (s : Str g.p) {j : ℕ} (hj : j < g.N) : RRs s j = nextR (g.p j) (RRs s (j + 1)) (s.t j) := by
  unfold RRs
  rw [Str.R, if_pos hj]

theorem dens_eq (s : Str g.p) : ∀ j, j < g.N → ∀ (G : Yy (side M j) → ℂ) (t : ∀ h, Trip (g.p h)), (∀ h, h < j → t h = s.t h) →
    (S0 P K H1 H2 H3).dens j (his s j) G t = P.dnsS K s j G ∧ (S0 P K H1 H2 H3).last j (his s j) t = his s 0 := by
  intro j
  induction j with
  | zero => intro _ G t _; exact ⟨rfl, rfl⟩
  | succ j ih =>
    intro hj G t ht
    have h1 : (S0 P K H1 H2 H3).nx j (his s (j + 1)) (t j) = his s j := by
      show nxT (g := g) j (his s (j + 1)) (t j) = (RRs s j, Dps s j)
      rw [nxT_lt hj, ht j (Nat.lt_succ_self j), RRs_lt s (show j < g.N by omega)]
      rfl
    have h2 : (S0 P K H1 H2 H3).θ j (his s (j + 1)) (t j) = P.thS K j (RRs s (j + 1)) (Dps s (j + 1)) (s.t j) := by
      show thT P K j (his s (j + 1)) (t j) = _
      rw [thT_lt P K hj, ht j (Nat.lt_succ_self j)]
      rfl
    have h3 := ih (by omega) (stepOp (n := side M j) G (P.thS K j (RRs s (j + 1)) (Dps s (j + 1)) (s.t j))) t fun h hh => ht h (by omega)
    constructor
    · show (S0 P K H1 H2 H3).dens j ((S0 P K H1 H2 H3).nx j (his s (j + 1)) (t j)) (stepOp (n := side M j) G ((S0 P K H1 H2 H3).θ j (his s (j + 1)) (t j))) t = _
      rw [h1, h2]
      exact h3.1
    · show (S0 P K H1 H2 H3).last j ((S0 P K H1 H2 H3).nx j (his s (j + 1)) (t j)) t = _
      rw [h1]
      exact h3.2

/-! ## structures that are not valid -/

theorem dns_zero (s : Str g.p) : ∀ j, P.dnsS K s j (fun _ => 0) = fun _ => 0 := by
  intro j
  induction j with
  | zero => rfl
  | succ j ih =>
    exact (congrArg (P.dnsS K s j) (stepOp_zero (n := side M j) (P.thS K j (RRs s (j + 1)) (Dps s (j + 1)) (s.t j)))).trans ih

theorem dns_inv (s : Str g.p) : ∀ j (G : Yy (side M j) → ℂ), (∃ h, h < j ∧ ¬ ((g.p h).geo (RRs s (h + 1))).IsStr (s.t h)) → P.dnsS K s j G = fun _ => 0 := by
  intro j
  induction j with
  | zero => rintro G ⟨h, hh, _⟩; omega
  | succ j ih =>
    rintro G ⟨h, hh, hn⟩
    show P.dnsS K s j (stepOp (n := side M j) G (P.thS K j (RRs s (j + 1)) (Dps s (j + 1)) (s.t j))) = _
    rcases Nat.lt_succ_iff_lt_or_eq.1 hh with h1 | h1
    · exact ih _ ⟨h, h1, hn⟩
    · subst h1
      have h2 : P.thS K h (RRs s (h + 1)) (Dps s (h + 1)) (s.t h) = fun _ _ => 0 := by
        funext Y Y'
        exact if_neg hn
      rw [h2]
      exact (congrArg (P.dnsS K s h) (stepOp_zero' (n := side M h) G)).trans (dns_zero P K s h)

theorem fst_inv (s : Str g.p) (n : ℕ) (X : (Pl (5 * side M n) → ℝ) → ℂ) (hn : ¬ ((g.p n).geo (RRs s (n + 1))).IsStr (s.t n)) : P.fstS K s n X = fun _ => 0 := by
  have h2 : P.thZ K n (RRs s (n + 1)) (s.t n) = fun _ _ _ => 0 := by
    funext Y m Y'
    exact if_neg hn
  unfold RPar.fstS
  rw [h2]
  exact stepOpZ_zero _

end Scheme

/-! ## the unit lattice -/

section Unit

variable {M : ℕ} [NeZero M]

theorem ms_chU (Pw : ℝ) (u : NewLeanP5.A0Var M) : Measurable fun x : NewLeanP5.A0Var M → ℝ => chU Pw x u :=
  Measurable.ite (measurableSet_le (measurable_pi_apply u).abs measurable_const) measurable_const measurable_const

theorem chU_01 (Pw : ℝ) (x : NewLeanP5.A0Var M → ℝ) (u : NewLeanP5.A0Var M) : 0 ≤ chU Pw x u ∧ chU Pw x u ≤ 1 := by unfold chU; split_ifs <;> norm_num

/-- the integral over the unit lattice in the labels, with the sum over the sets of failed labels. -/
theorem unit_split {e ρ : ℝ} (he : 0 < e) (hρ : 0 < ρ) (Pw : ℝ) (F : Yy M → ℂ) (ω : Yy M → ℝ) (hF : Measurable F) (hI : Integrable F (volY M)) (hi : GInv F) (hω : Measurable ω) (hω1 : ∀ Y, |ω Y| ≤ 1) (hωi : GInv ω) :
    ∫ Y, F Y * (ω Y : ℂ) ∂(volY M) = ∑ fl : Finset (NewLeanP5.A0Var M), ∫ x in rangeL (n := M) e ρ,
      ((labD e ρ x * (∏ u ∈ fl, (1 - chU Pw x u)) * (∏ u ∈ univ \ fl, chU Pw x u) * ω (conf e ρ x) : ℝ) : ℂ) * F (conf e ρ x) := by
  have hI' : Integrable (fun Y => F Y * (ω Y : ℂ)) (volY M) := by
    refine hI.mono (hF.mul (Complex.measurable_ofReal.comp hω)).aestronglyMeasurable (Filter.Eventually.of_forall fun Y => ?_)
    rw [norm_mul, Complex.norm_real]
    exact mul_le_of_le_one_right (norm_nonneg _) (hω1 Y)
  obtain ⟨h1, h2⟩ := (unitGauge M e ρ he hρ).2 (fun Y => F Y * (ω Y : ℂ)) (hF.mul (Complex.measurable_ofReal.comp hω)) hI' fun lam Y => by simp only [hi lam Y, hωi lam Y]
  rw [h2]
  let c : Finset (NewLeanP5.A0Var M) → (NewLeanP5.A0Var M → ℝ) → ℝ := fun fl x => (∏ u ∈ fl, (1 - chU Pw x u)) * ∏ u ∈ univ \ fl, chU Pw x u
  have hc0 : ∀ fl x, 0 ≤ c fl x ∧ c fl x ≤ 1 := fun fl x => by
    have a1 : 0 ≤ ∏ u ∈ fl, (1 - chU Pw x u) := prod_nonneg fun u _ => by linarith [(chU_01 Pw x u).2]
    have a2 : ∏ u ∈ fl, (1 - chU Pw x u) ≤ 1 := Finset.prod_le_one₀ (fun u _ => by linarith [(chU_01 Pw x u).2]) fun u _ => by linarith [(chU_01 Pw x u).1]
    have a3 : 0 ≤ ∏ u ∈ univ \ fl, chU Pw x u := prod_nonneg fun u _ => (chU_01 Pw x u).1
    have a4 : ∏ u ∈ univ \ fl, chU Pw x u ≤ 1 := Finset.prod_le_one₀ (fun u _ => (chU_01 Pw x u).1) fun u _ => (chU_01 Pw x u).2
    exact ⟨mul_nonneg a1 a3, mul_le_one₀ a2 a3 a4⟩
  have hcm : ∀ fl, Measurable (c fl) := fun fl =>
    (Finset.measurable_prod _ fun u _ => measurable_const.sub (ms_chU Pw u)).mul (Finset.measurable_prod _ fun u _ => ms_chU Pw u)
  have hcs : ∀ x, ∑ fl, c fl x = 1 := fun x => by
    have a1 := Finset.prod_add (fun u => 1 - chU Pw x u) (fun u => chU Pw x u) (univ : Finset (NewLeanP5.A0Var M))
    simp only [sub_add_cancel, prod_const_one, powerset_univ] at a1
    exact a1.symm
  have h3 : ∀ fl x, ((labD e ρ x * (∏ u ∈ fl, (1 - chU Pw x u)) * (∏ u ∈ univ \ fl, chU Pw x u) * ω (conf e ρ x) : ℝ) : ℂ) * F (conf e ρ x) = (c fl x : ℂ) * (((labD e ρ x : ℝ) : ℂ) * (F (conf e ρ x) * (ω (conf e ρ x) : ℂ))) := by
    intro fl x
    simp only [c]
    push_cast
    ring
  simp only [h3]
  rw [← integral_finset_sum]
  · refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    show _ = ∑ fl, (c fl x : ℂ) * _
    rw [← sum_mul, ← Complex.ofReal_sum, hcs x, Complex.ofReal_one, one_mul]
  · intro fl _
    refine Integrable.mono h1 ((Complex.measurable_ofReal.comp (hcm fl)).aestronglyMeasurable.mul h1.aestronglyMeasurable) (Filter.Eventually.of_forall fun x => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hc0 fl x).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hc0 fl x).2

end Unit

/-! ## the structures as families of triples -/

section Mk

variable {M κ : ℕ} [NeZero M] {g : Geom M κ}

instance fiT (h : ℕ) : Fintype (Trip (g.p h)) := (inferInstance : Fintype (Finset (El (side M h)) × Finset (El (side M h)) × Finset (g.p h).Q))
instance fiP (n : ℕ) : Fintype (∀ h : Fin n, Trip (g.p h)) := @Pi.instFintype (Fin n) (fun h => Trip (g.p h)) _ _ fun h => fiT h

/-- the structure of the triples of the steps `h < n`, of the step `n`, of the failed labels and marks. -/
def mk (n : ℕ) (B : Finset (Fin 2)) (t : Trip (g.p n)) (tt : ∀ h : Fin n, Trip (g.p h)) (fl : Finset (NewLeanP5.A0Var M)) : Str g.p :=
  ⟨fun h => if hh : h < n then tt ⟨h, hh⟩ else if e : n = h then e ▸ t else (∅, ∅, ∅), fl, B⟩

variable {n : ℕ} {B : Finset (Fin 2)} (t : Trip (g.p n)) (tt : ∀ h : Fin n, Trip (g.p h)) (fl : Finset (NewLeanP5.A0Var M))

theorem mk_lt {h : ℕ} (hh : h < n) : (mk n B t tt fl).t h = tt ⟨h, hh⟩ := dif_pos hh
theorem mk_n : (mk n B t tt fl).t n = t := by
  show (if hh : n < n then tt ⟨n, hh⟩ else if e : n = n then e ▸ t else (∅, ∅, ∅)) = t
  rw [dif_neg (lt_irrefl n), dif_pos rfl]
theorem mk_gt {h : ℕ} (hh : n < h) : (mk n B t tt fl).t h = (∅, ∅, ∅) := by
  show (if hh : h < n then tt ⟨h, hh⟩ else if e : n = h then e ▸ t else (∅, ∅, ∅)) = _
  rw [dif_neg (by omega), dif_neg (by omega)]

theorem mk_inj {t t' : Trip (g.p n)} {tt tt' : ∀ h : Fin n, Trip (g.p h)} {fl fl' : Finset (NewLeanP5.A0Var M)} (h : mk n B t tt fl = mk n B t' tt' fl') : t = t' ∧ tt = tt' ∧ fl = fl' := by
  refine ⟨?_, funext fun i => ?_, congrArg Str.fl h⟩
  · have h1 := congrArg (fun s : Str g.p => s.t n) h
    simp only [mk_n] at h1
    exact h1
  · have h1 := congrArg (fun s : Str g.p => s.t i) h
    simp only [mk_lt _ _ _ i.2] at h1
    exact h1

theorem mk_of (s : Str g.p) (hB : s.mks = B) (h0 : ∀ h, n < h → s.t h = (∅, ∅, ∅)) : s = mk n B (s.t n) (fun h => s.t h) s.fl := by
  have h1 : s.t = (mk n B (s.t n) (fun h => s.t h) s.fl).t := by
    funext h
    rcases lt_trichotomy h n with hh | hh | hh
    · rw [mk_lt _ _ _ hh]
    · subst hh; rw [mk_n]
    · rw [mk_gt _ _ _ hh, h0 h hh]
  rcases s with ⟨a, b, c⟩
  have h2 : a = (mk n B (a n) (fun h => a h) b).t := h1
  have h3 : c = B := hB
  show Str.mk a b c = Str.mk _ b B
  rw [h3]
  exact congrArg (fun a' => Str.mk a' b B) h2

end Mk

/-! ## the sum -/

section Main

variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {K : ℝ}

/-- the coefficients of the model. -/
def cfP [LamR] (P : RPar g) (he : 0 < P.p.e₀) (hx : 0 < P.p.x₀) : HiggsIF.Coeffs := ⟨P.p.e₀, lamR * P.p.e₀ ^ 2, P.p.x₀ / P.p.e₀, 1, 2 * P.μ₀ * P.p.e₀ ^ 2, he, by positivity, by positivity, zero_le_one⟩

/-- the integral of a structure. -/
def IS [LamR] (P : RPar g) (K Pw : ℝ) (n : ℕ) (Xb : (Pl (5 * side M n) → ℝ) → ℂ) (s : Str g.p) : ℂ :=
  ∫ x in rangeL (n := M) (P.p.eh 0) P.rho, ((labD (P.p.eh 0) P.rho x * (∏ u ∈ s.fl, (1 - chU Pw x u)) * (∏ u ∈ univ \ s.fl, chU Pw x u) * P.omW K 0 (Dps s 0) (conf (P.p.eh 0) P.rho x) : ℝ) : ℂ) *
    P.dnsS K s n (P.fstS K s n Xb) (conf (P.p.eh 0) P.rho x)

theorem IS_inv [LamR] (Pw : ℝ) {n : ℕ} (Xb : (Pl (5 * side M n) → ℝ) → ℂ) (s : Str g.p) (hs : ∃ h, h ≤ n ∧ ¬ ((g.p h).geo (RRs s (h + 1))).IsStr (s.t h)) : IS P K Pw n Xb s = 0 := by
  have h1 : P.dnsS K s n (P.fstS K s n Xb) = fun _ => 0 := by
    obtain ⟨h, hh, hn⟩ := hs
    rcases Nat.lt_or_eq_of_le hh with h2 | h2
    · exact dns_inv P K s n _ ⟨h, h2, hn⟩
    · subst h2
      rw [fst_inv P K s h Xb hn]
      exact dns_zero P K s h
  unfold IS
  simp only [h1, mul_zero, integral_zero]

theorem sum_at [LamR] (h2 : RepFirst) (h3 : RepHistW) (he : 0 < P.p.e₀) (hx : 0 < P.p.x₀)
    (H1 : ∀ h, h < g.N → ∀ (Rm Dp : Finset (Si (side M (h + 1)))) (t : Trip (g.p h)), Fac (n := side M h) (P.thS K h Rm Dp t))
    (H2 : ∀ i, i < g.N → ∀ Dp : Finset (Si (side M i)), Measurable (P.omW K i Dp) ∧ GInv (P.omW K i Dp))
    (H3 : ∀ h, h + 1 < g.N → ∀ (Rm Dp : Finset (Si (side M (h + 1)))) (Y : Yy (side M (h + 1))) (ψ : Si (side M h) → ℂ),
      ∑ t : Trip (g.p h), P.thS K h Rm Dp t Y (ψ, avuC (n := side M h) Y.2) * P.omW K h (dpV (g := g) h Rm t.1) (ψ, avuC (n := side M h) Y.2) = P.omW K (h + 1) Dp Y)
    {n : ℕ} (hN : g.N = n + 1)
    (σ : (Si (5 * side M n) → Circle) → Yy (5 * side M n) → Cl (5 * side M n) ≃ Cl (5 * side M n)) (hσ : ∀ lam Y m, curvC P.p.e₀ (guC lam Y.2) (σ lam Y m).1 = curvC P.p.e₀ Y.2 m.1)
    (H4 : ∀ (Rm : Finset (Si (side M (n + 1)))) (t : Trip (g.p n)), FacZ σ (P.thZ K n Rm t))
    (H5 : ∀ (Rm : Finset (Si (side M (n + 1)))) (Y : Yy (5 * side M n)) (m : Cl (5 * side M n)) (ψ : Si (side M n) → ℂ),
      ∑ t : Trip (g.p n), P.thZ K n Rm t Y m (ψ, avuC Y.2) * P.omW K n (dpV (g := g) n Rm t.1) (ψ, avuC Y.2) = 1)
    (Pw : ℝ) (Xb : (Pl (5 * side M n) → ℝ) → ℂ) (hXm : Measurable Xb) (CB : ℝ) (hXb : ∀ F, ‖Xb F‖ ≤ CB) (B : Finset (Fin 2)) :
    int0 (n := 5 * side M n) P.p.e₀ (lamR * P.p.e₀ ^ 2) (P.p.x₀ / P.p.e₀) (2 * P.μ₀ * P.p.e₀ ^ 2) Xb =
      ∑ t : Trip (g.p n), ∑ tt : (∀ h : Fin n, Trip (g.p h)), ∑ fl : Finset (NewLeanP5.A0Var M), IS P K Pw n Xb (mk n B t tt fl) := by
  have hnN : n < g.N := by omega
  have hCB : 0 ≤ CB := (norm_nonneg _).trans (hXb 0)
  let G : Yy (5 * side M n) → Cl (5 * side M n) → ℂ := fun Y m => (wgt0 (lamR * P.p.e₀ ^ 2) (P.p.x₀ / P.p.e₀) (2 * P.μ₀ * P.p.e₀ ^ 2) Y (curvC P.p.e₀ Y.2 m.1) : ℂ) * Xb (curvC P.p.e₀ Y.2 m.1)
  have hGm : ∀ m, Measurable fun Y => G Y m := fun m =>
    (Complex.measurable_ofReal.comp (StP.meas_wgt0 P.p.e₀ (lamR * P.p.e₀ ^ 2) (P.p.x₀ / P.p.e₀) (2 * P.μ₀ * P.p.e₀ ^ 2) m.1)).mul (hXm.comp (StP.meas_curvC P.p.e₀ m.1))
  have hGf : ∫⁻ Y, ∑' m, ENNReal.ofReal ‖G Y m‖ ∂(volY (5 * side M n)) ≠ ⊤ := by
    have h4 := StP.lint_sE_ne_top (n := 5 * side M n) (cfP P he hx) rfl
    have h5 : ∀ Y, ∑' m, ENNReal.ofReal ‖G Y m‖ ≤ ENNReal.ofReal CB * StP.sE (cfP P he hx).γ (cfP P he hx).lam (cfP P he hx).ρ0 (cfP P he hx).δm Y := by
      intro Y
      unfold StP.sE
      rw [← ENNReal.tsum_mul_left]
      refine ENNReal.tsum_le_tsum fun m => ?_
      rw [← ENNReal.ofReal_mul hCB]
      refine ENNReal.ofReal_le_ofReal ?_
      show ‖(wgt0 _ _ _ Y _ : ℂ) * Xb _‖ ≤ _
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (StP.wgt0_nonneg _ _ _ _ _), mul_comm]
      exact mul_le_mul_of_nonneg_right (hXb _) (StP.wgt0_nonneg _ _ _ _ _)
    refine ne_top_of_le_ne_top ?_ (lintegral_mono h5)
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top h4
  have hGi : ∀ lam Y m, G (gY lam Y) (σ lam Y m) = G Y m := by
    intro lam Y m
    have h4 : wgt0 (lamR * P.p.e₀ ^ 2) (P.p.x₀ / P.p.e₀) (2 * P.μ₀ * P.p.e₀ ^ 2) (gY lam Y) (curvC P.p.e₀ Y.2 m.1) = wgt0 (lamR * P.p.e₀ ^ 2) (P.p.x₀ / P.p.e₀) (2 * P.μ₀ * P.p.e₀ ^ 2) Y (curvC P.p.e₀ Y.2 m.1) := StP.wgt0_gY _ _ _ lam Y _
    show (wgt0 _ _ _ (gY lam Y) (curvC P.p.e₀ (guC lam Y.2) (σ lam Y m).1) : ℂ) * Xb (curvC P.p.e₀ (guC lam Y.2) (σ lam Y m).1) = _
    rw [hσ lam Y m, h4]
  let RB : Finset (Si (side M (n + 1))) := B.biUnion fun i => g.bx i (n + 1)
  -- the first step
  have hR1 := (h2 (side M n) G σ hGm hGf hGi (Finset (El (side M n)) × Finset (El (side M n)) × Finset (g.p n).Q) (fun t Y m Y' => P.thZ K n RB t Y m Y' * P.omW K n (dpV (g := g) n RB t.1) Y')
    (fun t => facZ_mul (H4 RB t) (H2 n hnN _).1 (omW_le P K n _) (H2 n hnN _).2) (H5 RB)).2
  have hR2 : ∀ t : Trip (g.p n), Measurable (stepOpZ G (P.thZ K n RB t)) ∧ Integrable (stepOpZ G (P.thZ K n RB t)) (volY (side M n)) ∧ GInv (stepOpZ G (P.thZ K n RB t)) := by
    intro t
    have h4 := (h2 (side M n) G σ hGm hGf hGi Bool (fun b => if b then P.thZ K n RB t else fun Y m Y' => 1 - P.thZ K n RB t Y m Y') (fun b => by
      cases b
      · simp only [Bool.false_eq_true, if_false]; exact facZ_sub (H4 RB t)
      · simp only [if_true]; exact H4 RB t) (fun Y m ψ => by rw [Fintype.sum_bool]; simp)).1 true
    simpa using h4
  show ∫ Y, ∑' m, G Y m ∂(volY (5 * side M n)) = _
  rw [hR1]
  refine sum_congr rfl fun t _ => ?_
  -- the other steps
  let S := S0 P K H1 H2 H3
  let r : Finset (Si (side M n)) × Finset (Si (side M n)) := (nextR (g.p n) RB t, dpV (g := g) n RB t.1)
  let t₀ : ∀ h, Trip (g.p h) := fun h => (mk n B t (fun _ => (∅, ∅, ∅)) ∅).t h
  obtain ⟨m1, m2, m3⟩ := hR2 t
  obtain ⟨hR3, hR4⟩ := h3 M S t₀ n r (stepOpZ G (P.thZ K n RB t)) m1 m2 m3
  have h4 : ∫ Y', stepOpZ G (fun Y m Y' => P.thZ K n RB t Y m Y' * P.omW K n (dpV (g := g) n RB t.1) Y') Y' ∂(volY (side M n)) = ∫ Y, stepOpZ G (P.thZ K n RB t) Y * (S.om n r Y : ℂ) ∂(volY (side M n)) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun Y => ?_)
    show _ = stepOpZ G (P.thZ K n RB t) Y * (omT P K n r Y : ℂ)
    rw [omT_lt P K hnN]
    exact stepOpZ_mul G _ _ Y
  refine (h4.trans hR3).trans (sum_congr rfl fun tt _ => ?_)
  obtain ⟨q1, q2, q3⟩ := hR4 (fun h => if hh : h < n then tt ⟨h, hh⟩ else t₀ h)
  -- one history
  have hE0 : 0 < P.p.eh 0 := by unfold Par.eh; positivity
  have hρ : 0 < P.rho := by unfold RPar.rho Par.xh; positivity
  have h5 : ∀ fl, S.dens n r (stepOpZ G (P.thZ K n RB t)) (fun h => if hh : h < n then tt ⟨h, hh⟩ else t₀ h) = P.dnsS K (mk n B t tt fl) n (P.fstS K (mk n B t tt fl) n Xb) ∧
      S.last n r (fun h => if hh : h < n then tt ⟨h, hh⟩ else t₀ h) = his (mk n B t tt fl) 0 := by
    intro fl
    have a1 : RRs (mk n B t tt fl) (n + 1) = RB := by
      unfold RRs
      rw [Str.R, if_neg (by omega)]
      rfl
    have b1 : (mk n B t tt fl).t n = t := mk_n t tt fl
    have a2 : his (mk n B t tt fl) n = r := by
      refine Prod.ext ((RRs_lt _ hnN).trans ?_) ?_
      · rw [a1]; exact congrArg (nextR (g.p n) RB) b1
      · show dpV (g := g) n (RRs (mk n B t tt fl) (n + 1)) ((mk n B t tt fl).t n).1 = dpV (g := g) n RB t.1
        rw [a1]; exact congrArg (fun t' : Trip (g.p n) => dpV (g := g) n RB t'.1) b1
    have a3 : P.fstS K (mk n B t tt fl) n Xb = stepOpZ G (P.thZ K n RB t) := by
      unfold RPar.fstS
      rw [a1]
      exact congrArg (fun t' : Trip (g.p n) => stepOpZ G (P.thZ K n RB t')) b1
    have a4 := dens_eq P K H1 H2 H3 (mk n B t tt fl) n hnN (stepOpZ G (P.thZ K n RB t)) (fun h => if hh : h < n then tt ⟨h, hh⟩ else t₀ h) fun h hh => (dif_pos hh).trans (mk_lt t tt fl hh).symm
    rw [a2] at a4
    rw [a3]
    exact a4
  have h6 := unit_split (M := M) hE0 hρ Pw _ (S.om 0 (S.last n r fun h => if hh : h < n then tt ⟨h, hh⟩ else t₀ h)) q1 q2 q3 (S.om_meas 0 _) (fun Y => by
    have h8 : ∀ r', |omT P K 0 r' Y| ≤ 1 := fun r' => by rw [omT_lt P K (show 0 < g.N by omega)]; exact omW_le P K 0 _ Y
    exact h8 _) (S.om_inv 0 _)
  refine h6.trans (sum_congr rfl fun fl _ => ?_)
  rw [(h5 fl).1, (h5 fl).2]
  have h7 : S.om 0 (his (mk n B t tt fl) 0) = P.omW K 0 (Dps (mk n B t tt fl) 0) := omT_lt P K (show 0 < g.N by omega) _
  rw [h7]
  rfl

/-- the sum over the triples is the sum over the valid structures with these marks. -/
theorem sum_valid {n : ℕ} (hN : g.N = n + 1) (B : Finset (Fin 2)) (I : Str g.p → ℂ) (hI : ∀ s, (∃ h, h ≤ n ∧ ¬ ((g.p h).geo (RRs s (h + 1))).IsStr (s.t h)) → I s = 0) :
    ∑ t : Trip (g.p n), ∑ tt : (∀ h : Fin n, Trip (g.p h)), ∑ fl : Finset (NewLeanP5.A0Var M), I (mk n B t tt fl) = ∑ᶠ s ∈ {s : Str g.p | s.Valid g.N g.bx ∧ s.mks = B}, I s := by
  let f : (Trip (g.p n) × (∀ h : Fin n, Trip (g.p h)) × Finset (NewLeanP5.A0Var M)) → Str g.p := fun q => mk n B q.1 q.2.1 q.2.2
  have hf : Function.Injective f := by
    rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
    obtain ⟨h1, h2, h3⟩ := mk_inj h
    simp only [] at h1 h2 h3
    rw [h1, h2, h3]
  have h1 : ∑ᶠ s ∈ {s : Str g.p | s.Valid g.N g.bx ∧ s.mks = B}, I s = ∑ s ∈ univ.image f, I s := by
    refine finsum_mem_eq_sum_of_inter_support_eq I ?_
    ext s
    simp only [Set.mem_inter_iff, Function.mem_support, Set.mem_ofPred_eq, coe_image, coe_univ, Set.image_univ, Set.mem_range]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨(s.t n, fun h => s.t h, s.fl), (mk_of s h2 fun h hh => h1.2 h (by omega)).symm⟩, h3⟩
    · rintro ⟨⟨q, rfl⟩, h3⟩
      refine ⟨⟨⟨fun h hh => ?_, fun h hh => mk_gt _ _ _ (by omega)⟩, rfl⟩, h3⟩
      by_contra h4
      exact h3 (hI _ ⟨h, by omega, h4⟩)
  have h4 : ∑ s ∈ univ.image f, I s = ∑ q, I (f q) := sum_image fun a _ b _ h => hf h
  rw [h1, h4]
  exact Eq.symm (Eq.trans (Fintype.sum_prod_type _) (sum_congr rfl fun t _ => Fintype.sum_prod_type _))

end Main

end SuP

/-- a lemma of the common form implies another one, with the good parameters at hand. -/
theorem RLem.impG [LamR] {C₁ C₂ : ∀ (_A : RBase) (_K _cR : ℝ) {M κ : ℕ} [NeZero M] {g : Geom M κ} (_P : RPar g), Prop} (h₁ : RLem C₁)
    (h : ∀ (A : RBase) (K cR η : ℝ) (M κ : ℕ) [NeZero M] (g : Geom M κ) (P : RPar g), P.Good A K cR η → C₁ A K cR P → C₂ A K cR P) : RLem C₂ := by
  intro δ Mc gM k hδ hMc h0 h1 F1 F3 hol
  obtain ⟨cH, CH, ν₀, a1, a2, a3, a4, γ₁, hγ₁, H₁⟩ := h₁ δ Mc gM k hδ hMc h0 h1 F1 F3 hol
  refine ⟨cH, CH, ν₀, a1, a2, a3, a4, γ₁, hγ₁, fun A hA e1 e2 e3 e4 hγ κ₁ ε hκ hε => ?_⟩
  obtain ⟨Cd, K₁, b1, b2, H₁⟩ := H₁ A hA e1 e2 e3 e4 hγ κ₁ ε hκ hε
  refine ⟨Cd, K₁, b1, b2, fun K hK => ?_⟩
  obtain ⟨c₁, d1, H₁⟩ := H₁ K hK
  refine ⟨c₁, d1, fun cR hc hc' => ?_⟩
  obtain ⟨η₁, f1, H₁⟩ := H₁ cR hc hc'
  exact ⟨η₁, f1, fun M κ _ g P hP => h A K cR η₁ M κ g P hP (H₁ M κ g P hP)⟩

/-- **T4.** The integral of the model with observables is the sum over the valid structures. -/
theorem sumStr [LamR] (h1 : SchLaw) (h2 : RepFirst) (h3 : RepHistW) : SumStr := by
  refine RLem.impG h1 fun A K cR η M κ _ g P hG H n hN Pw _ X hX B => ?_
  obtain ⟨H1, H2, H3, H4⟩ := H
  obtain ⟨⟨σ, hσ, H4⟩, H5⟩ := H4 n hN.symm
  choose C hC using fun i => (hX i).2
  have hXm : Measurable fun F => ∏ i ∈ B, X i F := Finset.measurable_prod _ fun i _ => (hX i).1
  have hXb : ∀ F, ‖∏ i ∈ B, X i F‖ ≤ ∏ i ∈ B, max (C i) 0 := fun F => by
    rw [norm_prod]
    exact Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => (hC i F).trans (le_max_left _ _)
  rw [SuP.sum_at h2 h3 hG.e_pos hG.x_pos H1 H2 H3 hN σ hσ H4 H5 Pw _ hXm _ hXb B]
  exact SuP.sum_valid hN B (SuP.IS P K Pw n fun F => ∏ i ∈ B, X i F) fun s hs => SuP.IS_inv Pw _ s hs

end

end PaperLean

#print axioms PaperLean.sumStr
