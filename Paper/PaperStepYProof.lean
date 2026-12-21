import PaperStepV
import PaperStepWProof
import PaperOneProof
import PaperEngProof

/-!
# Proof of `StepIntegralY` (prover L37, 12-21)

The integral of one step for vertices whose parts have bounds that depend on the field. The proof is that of `StepIntegralW`; new is only what sees the parts of the vertices.
A  the one-point theorem for pieces with bounds `β p T y` of the parts, `∑_T wt T * β p T y ≤ g p y` at one cube of the support, for every field `y` (`OKY`, `onePointY`): the sum over the choices of the
parts is taken inside of the masses, which are linear and monotone; B  the parts of `exp h - 1` with bounds that depend on the field, and the pieces of the vertices with the switch;
C  the data at one value of the parameters satisfy the conditions of `StepIntegralW` (everything is one part, the part of `∅`), so that integrability, continuity in the mass and the formula for the integral
are quoted; D  the family of pieces; E  the bound at a fixed mass; F  assembly.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

/-! Part A: the one-point theorem for pieces whose parts have bounds that depend on the field -/

open Finset MeasureTheory Matrix
open scoped BigOperators Classical

namespace PaperLean
namespace StY

open OnP

noncomputable section

/-- the conditions `PData.OK` with bounds `β p T y` of the parts that depend on the field; the numbers `x.β` are not used. -/
structure OKY {Q L : Type} [Fintype Q] [Fintype L] {s : Sys Q} {P : Type} [Fintype P] (x : PData s L P) (β : P → Finset s.I → (L → ℝ) → ℝ) (d : Q → Q → ℕ) (cb : L → Q)
    (C : Matrix L L ℝ) (o : P) (η κ₀ γ ε : ℝ) : Prop where
  ne : ∀ p, (x.sp p).Nonempty
  graph : ∀ p, ∃ G : Finset (Q × Q), (∀ q ∈ x.sp p, ∀ q' ∈ x.sp p, Relation.ReflTransGen (fun u v => (u, v) ∈ G ∨ (v, u) ∈ G) q q') ∧
    ∑ e ∈ G, d e.1 e.2 ≤ x.len p ∧ G.card ≤ (x.sp p).card
  β_nonneg : ∀ p T y, 0 ≤ β p T y
  β_meas : ∀ p T, Measurable (β p T)
  a_nonneg : ∀ p, 0 ≤ x.a p
  g_nonneg : ∀ p y, 0 ≤ x.g p y
  f_reads : ∀ p T y, s.Reads T (x.f p T y)
  f_local : ∀ p T ω, ReadsL (labs cb (x.sp p)) fun y => x.f p T y ω
  f_meas : ∀ p T ω, Measurable fun y => x.f p T y ω
  f_le : ∀ p T y ω, ‖x.f p T y ω‖ ≤ β p T y
  g_meas : ∀ p, Measurable (x.g p)
  g_bdd : ∀ p, ∃ B : ℝ, ∀ y, x.g p y ≤ B
  /-- the parts of one piece, weighted at one cube of its support, at every field -/
  weight : ∀ p, ∃ q ∈ x.sp p, ∀ y, ∑ T, s.wt q T * β p T y ≤ x.g p y
  mass : ∀ b : Finset P, gMass C (labs cb (b.biUnion x.sp)) (1 + η) (fun y => ∏ p ∈ b, x.g p y) ≤ ∏ p ∈ b, x.a p
  sums : ∀ q, ∑ p ∈ univ.filter (fun p => p ≠ o ∧ q ∈ x.sp p), x.a p * Real.exp (κ₀ * ((x.sp p).card : ℝ) + 2 * γ * (x.len p : ℝ)) ≤ ε

section Lin

variable {L : Type} [Fintype L]

/-- the mass is linear. -/
theorem gMass_lin {C : Matrix L L ℝ} (hC : C.PosDef) (W : Finset L) {lam : ℝ} (hl : 0 < lam) {ι : Type} (J : Finset ι) (w : ι → ℝ) {f : ι → (L → ℝ) → ℝ}
    (hm : ∀ i, Measurable (f i)) (hb : ∀ i, ∃ B : ℝ, ∀ y, |f i y| ≤ B) :
    ∑ i ∈ J, w i * gMass C W lam (f i) = gMass C W lam fun y => ∑ i ∈ J, w i * f i y := by
  have hC' : (lam • C.submatrix (Subtype.val : W → L) (Subtype.val : W → L)).PosDef := (hC.submatrix Subtype.val_injective).smul hl
  have hi : ∀ i, Integrable fun x : W → ℝ => PRF1P.pdens (lam • C.submatrix (Subtype.val : W → L) (Subtype.val : W → L)) x * f i (PRF1P.ext W x) := by
    intro i
    obtain ⟨B, hB⟩ := hb i
    exact (pdens_integrable _ hC').mul_bdd (c := B) ((hm i).comp (ext_measurable W)).aestronglyMeasurable (Filter.Eventually.of_forall fun x => hB _)
  unfold gMass
  simp only [← integral_const_mul]
  rw [← integral_finsetSum J fun i _ => (hi i).const_mul (w i)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem gMass_nonneg {C : Matrix L L ℝ} (hC : C.PosDef) (W : Finset L) {lam : ℝ} (hl : 0 < lam) {f : (L → ℝ) → ℝ} (hf : ∀ y, 0 ≤ f y) : 0 ≤ gMass C W lam f :=
  integral_nonneg fun _ => mul_nonneg (PRF1P.pdens_nonneg_P1AS5 _ ((hC.submatrix Subtype.val_injective).smul hl) _) (hf _)

end Lin

variable {Q L : Type} [Fintype Q] [Fintype L] {d : Q → Q → ℕ} {cb : L → Q} {C : Matrix L L ℝ} {s : Sys Q} {P : Type} [Fintype P]
  {x : PData s L P} {β : P → Finset s.I → (L → ℝ) → ℝ} {o : P} {η κ₀ γ ε : ℝ}

/-- every bound is below the bound of the piece. -/
theorem β_le (hx : OKY x β d cb C o η κ₀ γ ε) (p : P) (T : Finset s.I) (y : L → ℝ) : β p T y ≤ x.g p y := by
  obtain ⟨q, -, h⟩ := hx.weight p
  have h0 : ∀ T, 0 ≤ s.wt q T * β p T y := fun T => mul_nonneg (zero_le_one.trans (s.one_le _ _)) (hx.β_nonneg p T y)
  refine le_trans ?_ ((Finset.single_le_sum (fun T _ => h0 T) (Finset.mem_univ T)).trans (h y))
  exact le_mul_of_one_le_left (hx.β_nonneg p T y) (s.one_le _ _)

theorem f_bd (hx : OKY x β d cb C o η κ₀ γ ε) (p : P) (T : Finset s.I) (ω : s.Om) : Bd fun y => x.f p T y ω := by
  obtain ⟨B, hB⟩ := hx.g_bdd p
  exact ⟨hx.f_meas p T ω, B, fun y => (hx.f_le p T y ω).trans ((β_le hx p T y).trans (hB y))⟩

theorem F_bd (hx : OKY x β d cb C o η κ₀ γ ε) (p : P) (ω : s.Om) : Bd fun y => x.F p y ω := by
  unfold PData.F
  exact Bd.sum univ fun T => f_bd hx p T ω

/-- the activity is the sum of the truncated moments of the parts. -/
theorem zeta_eq (hL : TruncLinear) (hC : C.PosDef) (hx : OKY x β d cb C o η κ₀ γ ε) (J : P → P → Prop) (hs : ∀ a b, J a b → J b a) {Y : Finset P} {n : ℕ}
    (hn : 1 ≤ n) (c : Fin n → Finset P) (hinj : Function.Injective c) (hc : univ.map ⟨c, hinj⟩ = OnP.cl J Y) (ω : s.Om) :
    zeta J (Fm x C ω) Y = ∑ σ : (∀ i, (c i) → Finset s.I), tm x C c σ ω := by
  have h1 := hL L C hC n hn (fun i => (c i) → Finset s.I) (fun i σ y => ∏ p : c i, x.f p (σ p) y ω) fun i σ =>
    Bd.prod univ fun p : c i => f_bd hx p (σ p) ω
  unfold tm
  rw [← h1]
  unfold zeta
  rw [← hc, ← PolymerGas.cumOf_map]
  congr 1
  funext B
  unfold Fm
  congr 1
  funext y
  have hmem : ∀ i, c i ∈ OnP.cl J Y := fun i => by rw [← hc]; exact Finset.mem_map_of_mem ⟨c, hinj⟩ (Finset.mem_univ i)
  have e : (B.map ⟨c, hinj⟩).biUnion id = B.biUnion c := by
    ext p; simp
  rw [e, Finset.prod_biUnion]
  · refine Finset.prod_congr rfl fun i _ => ?_
    unfold PData.F
    rw [← Finset.prod_coe_sort, Finset.prod_univ_sum]
    exact Finset.sum_congr (by ext σ; simp) fun _ _ => rfl
  · intro i _ j _ hij
    exact (cl_part hs Y).2.1 _ (hmem i) _ (hmem j) fun h => hij (hinj h)

/-- every truncated moment reads the parameters of its parts. -/
theorem tm_reads (hx : OKY x β d cb C o η κ₀ γ ε) {n : ℕ} (c : Fin n → Finset P) (σ : ∀ i, (c i) → Finset s.I) :
    s.Reads ((univ : Finset (Σ i, c i)).biUnion fun q => σ q.1 q.2) (tm x C c σ) := by
  intro ω ω' h
  unfold tm
  congr 1
  funext B
  congr 1
  funext y
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun p _ => ?_
  exact hx.f_reads p (σ i p) y ω ω' fun j hj => h j (Finset.mem_biUnion.2 ⟨⟨i, p⟩, Finset.mem_univ _, hj⟩)
/-- the size of a truncated moment. -/
theorem tm_le {n₀ D : ℕ} {ν K₁ : ℝ} (hTB : TB d cb C ν η D K₁) (hK : 0 ≤ K₁) (hη : 0 < η) (hC : C.PosDef) (hd : Cubes Q d)
    (hcard : ∀ q, (univ.filter fun u => cb u = q).card ≤ n₀ ∧ ∃ u, cb u = q) (hx : OKY x β d cb C o η κ₀ γ ε) {n : ℕ} (hn : 1 ≤ n)
    (c : Fin n → Finset P) (hne : ∀ i, (c i).Nonempty) (hsep : ∀ i j, i ≠ j → ∀ p ∈ c i, ∀ p' ∈ c j, ¬ JJ d x.sp D p p')
    (z z' : Fin n → Fin n → Q) (hz : ∀ i j, z i j ∈ cu x.sp (c i)) (hz' : ∀ i j, z' i j ∈ cu x.sp (c j))
    (hzm : ∀ i j, ∀ q ∈ cu x.sp (c i), ∀ q' ∈ cu x.sp (c j), d (z i j) (z' i j) ≤ d q q') (σ : ∀ i, (c i) → Finset s.I) (ω : s.Om) :
    ‖tm x C c σ ω‖ ≤ (∏ i, gMass C (labs cb (cu x.sp (c i))) (1 + η) fun y => ∏ p : c i, β p (σ i p) y) * ((∏ i, ∏ p ∈ c i, (2 : ℝ) ^ (n₀ * (x.sp p).card)) *
      RecB.GenP1663.BprimeT.treeSum fun i j => K₁ * Real.exp (-(ν / 2) * (d (z i j) (z' i j) : ℝ))) := by
  have h1 := hTB n hn (fun i => labs cb (cu x.sp (c i))) (fun i j => d (z i j) (z' i j)) (fun i y => ∏ p : c i, x.f p (σ i p) y ω) (fun i => ?_)
    (fun i j hij => ⟨?_, ?_, fun u hu v hv => hzm i j _ (Finset.mem_filter.1 hu).2 _ (Finset.mem_filter.1 hv).2⟩) (fun i => ⟨?_, ?_⟩)
  · refine h1.trans ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (RecB.GenPK112.GTiG4.treeSum_nonneg fun _ _ => mul_nonneg hK (Real.exp_pos _).le)
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun i _ => ?_) fun i _ => ?_
    · refine mul_nonneg (by positivity) (integral_nonneg fun y => mul_nonneg (PRF1P.pdens_nonneg_P1AS5 _ ?_ _) (norm_nonneg _))
      exact (hC.submatrix Subtype.val_injective).smul (by linarith)
    · have hβm : Measurable fun y => ∏ p : c i, β p (σ i p) y := Finset.measurable_fun_prod _ fun p _ => hx.β_meas p (σ i p)
      choose B hB using hx.g_bdd
      have h2 : gMass C (labs cb (cu x.sp (c i))) (1 + η) (fun y => ‖∏ p : c i, x.f p (σ i p) y ω‖) ≤
          gMass C (labs cb (cu x.sp (c i))) (1 + η) (fun y => ∏ p : c i, β p (σ i p) y) := by
        have h2' := gMass_le hC (labs cb (cu x.sp (c i))) (lam := 1 + η) (by linarith) (f := fun y => ‖∏ p : c i, x.f p (σ i p) y ω‖) (β := 1) (fun y => norm_nonneg _) hβm
          (B := ∏ p : c i, B p) (fun y => ?_) fun y => ?_
        · rwa [one_mul] at h2'
        · rw [abs_of_nonneg (Finset.prod_nonneg fun (p : c i) _ => hx.β_nonneg p (σ i p) y)]
          exact Finset.prod_le_prod₀ (fun (p : c i) _ => hx.β_nonneg p (σ i p) y) fun (p : c i) _ => (β_le hx p (σ i p) y).trans (hB p y)
        · rw [norm_prod, one_mul]
          exact Finset.prod_le_prod₀ (fun p _ => norm_nonneg _) fun p _ => hx.f_le p (σ i p) y ω
      have h4 : (2 : ℝ) ^ (labs cb (cu x.sp (c i))).card ≤ ∏ p ∈ c i, (2 : ℝ) ^ (n₀ * (x.sp p).card) := by
        rw [Finset.prod_pow_eq_pow_sum, ← Finset.mul_sum]
        refine pow_le_pow_right₀ (by norm_num) ((labs_card cb n₀ (fun q => (hcard q).1) _).trans (Nat.mul_le_mul_left _ ?_))
        exact Finset.card_biUnion_le
      refine (mul_le_mul h4 h2 (gMass_nonneg hC _ (by linarith) fun y => norm_nonneg _) (Finset.prod_nonneg fun p _ => by positivity)).trans (le_of_eq ?_)
      ring
  · obtain ⟨p, hp⟩ := hne i
    obtain ⟨q, hq⟩ := hx.ne p
    obtain ⟨u, hu⟩ := (hcard q).2
    exact ⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [hu]; exact Finset.mem_biUnion.2 ⟨p, hp, hq⟩⟩⟩
  · obtain ⟨p, hp, hq⟩ := Finset.mem_biUnion.1 (hz i j)
    obtain ⟨p', hp', hq'⟩ := Finset.mem_biUnion.1 (hz' i j)
    by_contra h
    exact hsep i j hij p hp p' hp' ⟨_, hq, _, hq', not_lt.1 h⟩
  · refine le_antisymm ?_ ?_
    · rw [hd.symm (z j i)]; exact hzm i j _ (hz' j i) _ (hz j i)
    · rw [hd.symm (z i j)]; exact hzm j i _ (hz' i j) _ (hz i j)
  · intro y y' h
    refine Finset.prod_congr rfl fun p _ => hx.f_local p (σ i p) ω y y' fun u hu => h u (labs_mono cb ?_ hu)
    exact Finset.subset_biUnion_of_mem x.sp p.2
  · exact Bd.prod univ fun p : c i => f_bd hx p (σ i p) ω

/-- the weighted sum over the choices of the parts. -/
theorem sum_wt {A : ℝ} (hA : 1 ≤ A) (hγ : 0 ≤ γ) (hη : 0 < η) (hC : C.PosDef) (hd : s.Lip d A γ) (hq : Cubes Q d) (hx : OKY x β d cb C o η κ₀ γ ε) {n : ℕ} (c : Fin n → Finset P)
    {Y : Finset P} (hY : ∀ i, c i ⊆ Y) {q₀ : Q} (hq₀ : q₀ ∈ cu x.sp Y) :
    ∑ σ : (∀ i, (c i) → Finset s.I), s.wt q₀ ((univ : Finset (Σ i, c i)).biUnion fun q => σ q.1 q.2) *
        (∏ i, gMass C (labs cb (cu x.sp (c i))) (1 + η) fun y => ∏ p : c i, β p (σ i p) y) ≤
      MM d A γ (cu x.sp Y) * ∏ i, ∏ p ∈ c i, x.a p := by
  have h0 : 0 ≤ MM d A γ (cu x.sp Y) := zero_le_one.trans (one_le_MM hA hγ _)
  have hl : 0 < 1 + η := by linarith
  choose qp hqp1 hqp2 using hx.weight
  choose B hB using hx.g_bdd
  set G : ∀ i, ((c i) → Finset s.I) → ℝ := fun i τ => gMass C (labs cb (cu x.sp (c i))) (1 + η) fun y => ∏ p : c i, β p (τ p) y with hG
  have hG0 : ∀ i τ, 0 ≤ G i τ := fun i τ => gMass_nonneg hC _ hl fun y => Finset.prod_nonneg fun p _ => hx.β_nonneg _ _ _
  have hw0 : ∀ p T, 0 ≤ s.wt (qp p) T := fun p T => zero_le_one.trans (s.one_le _ _)
  calc _ ≤ ∑ σ : (∀ i, (c i) → Finset s.I), MM d A γ (cu x.sp Y) * ∏ i, ((∏ p : c i, s.wt (qp p) (σ i p)) * G i (σ i)) := by
        refine Finset.sum_le_sum fun σ _ => ?_
        have h1 := wt_merge s hA hγ hd hq.symm (cu x.sp Y) (univ : Finset (Σ i, c i)) (fun q => qp q.2)
          (fun q _ => Finset.mem_biUnion.2 ⟨q.2, hY q.1 q.2.2, hqp1 q.2⟩) (fun q => σ q.1 q.2) hq₀
        have h2 : ∏ q : (Σ i, c i), s.wt (qp q.2) (σ q.1 q.2) = ∏ i, ∏ p : c i, s.wt (qp p) (σ i p) := Fintype.prod_sigma _
        rw [h2] at h1
        rw [Finset.prod_mul_distrib, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right h1 (Finset.prod_nonneg fun i _ => hG0 i _)
    _ = MM d A γ (cu x.sp Y) * ∏ i, ∑ τ : (c i) → Finset s.I, (∏ p : c i, s.wt (qp p) (τ p)) * G i τ := by
        rw [← Finset.mul_sum]
        congr 1
        rw [Finset.prod_univ_sum]
        exact (Finset.sum_congr (by ext σ; simp) fun _ _ => rfl).symm
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun τ _ => mul_nonneg (Finset.prod_nonneg fun p _ => hw0 _ _) (hG0 i τ)) fun i _ => ?_) h0
        have h3 := gMass_lin hC (labs cb (cu x.sp (c i))) hl (univ : Finset ((c i) → Finset s.I)) (fun τ => ∏ p : c i, s.wt (qp p) (τ p)) (f := fun τ y => ∏ p : c i, β p (τ p) y)
          (fun τ => Finset.measurable_fun_prod _ fun p _ => hx.β_meas p (τ p)) (fun τ => ⟨∏ p : c i, B p, fun y => by
            rw [abs_of_nonneg (Finset.prod_nonneg fun (p : c i) _ => hx.β_nonneg p (τ p) y)]
            exact Finset.prod_le_prod₀ (fun (p : c i) _ => hx.β_nonneg p (τ p) y) fun (p : c i) _ => (β_le hx p (τ p) y).trans (hB p y)⟩)
        refine (le_of_eq h3).trans (le_trans ?_ (hx.mass (c i)))
        have h4 : ∀ y, ∑ τ : (c i) → Finset s.I, (∏ p : c i, s.wt (qp p) (τ p)) * ∏ p : c i, β p (τ p) y = ∏ p : c i, ∑ T, s.wt (qp p) T * β p T y := by
          intro y
          rw [Finset.prod_univ_sum]
          refine Finset.sum_congr (by ext σ; simp) fun τ _ => ?_
          rw [Finset.prod_mul_distrib]
        have h5 : ∀ (p : P) T y, 0 ≤ s.wt (qp p) T * β p T y := fun p T y => mul_nonneg (hw0 _ _) (hx.β_nonneg _ _ _)
        have h6 := gMass_le hC (labs cb (cu x.sp (c i))) hl (f := fun y => ∑ τ : (c i) → Finset s.I, (∏ p : c i, s.wt (qp p) (τ p)) * ∏ p : c i, β p (τ p) y) (β := 1)
          (g := fun y => ∏ p ∈ c i, x.g p y) (fun y => Finset.sum_nonneg fun τ _ => mul_nonneg (Finset.prod_nonneg fun p _ => hw0 _ _) (Finset.prod_nonneg fun p _ => hx.β_nonneg _ _ _))
          (Finset.measurable_fun_prod _ fun p _ => hx.g_meas p) (B := ∏ p ∈ c i, B p) (fun y => ?_) (fun y => ?_)
        · rw [one_mul] at h6; exact h6
        · rw [abs_of_nonneg (Finset.prod_nonneg fun p _ => hx.g_nonneg p y)]
          exact Finset.prod_le_prod₀ (fun p _ => hx.g_nonneg p y) fun p _ => hB p y
        · rw [one_mul, ← Finset.prod_coe_sort (c i)]
          refine (le_of_eq (h4 y)).trans ?_
          exact Finset.prod_le_prod₀ (fun p _ => Finset.sum_nonneg fun T _ => h5 _ _ _) fun p _ => hqp2 p y

/-- **The activity of a polymer.** -/
theorem zeta_bound {A ν K₁ : ℝ} {n₀ D : ℕ} (hTB : TB d cb C ν η D K₁) (hL : TruncLinear) (hK : 0 ≤ K₁) (hη : 0 < η) (hC : C.PosDef) (hA : 1 ≤ A)
    (hγ : 0 ≤ γ) (hν : 8 * γ ≤ ν) (hlip : s.Lip d A γ) (hd : Cubes Q d) (hcard : ∀ q, (univ.filter fun u => cb u = q).card ≤ n₀ ∧ ∃ u, cb u = q)
    (hx : OKY x β d cb C o η κ₀ γ ε) (Y : Finset P) (hY : Y.Nonempty) :
    ∃ E : ℝ, 0 ≤ E ∧ (∀ q ∈ cu x.sp Y, s.NB q (fun ω => zeta (JJ d x.sp D) (Fm x C ω) Y) (MM d A γ (cu x.sp Y) * E)) ∧
      ∀ p₀ ∈ Y, ∀ N : ℕ, Fintype.card (Finset P) ≤ N + 1 → MM d A γ (cu x.sp Y) ^ 2 * E ≤
        (∏ p ∈ Y, (2 : ℝ) ^ (n₀ * (x.sp p).card) * x.a p) * (∏ c ∈ OnP.cl (JJ d x.sp D) Y, Wc d x.sp D A γ x.len c) *
          PolymerGas.rtp (fun a b => far d (K₁ * A ^ 2) (ν / 4) (cu x.sp a) (cu x.sp b)) N (OnP.cl (JJ d x.sp D) Y) (clus (JJ d x.sp D) Y p₀) := by
  have hs : ∀ a b, JJ d x.sp D a b → JJ d x.sp D b a := JJ_symm hd
  set J := JJ d x.sp D with hJ
  set n := (OnP.cl J Y).card with hn
  set e : Fin n ≃ ↥(OnP.cl J Y) := (OnP.cl J Y).equivFin.symm with he
  set c : Fin n → Finset P := fun i => (e i : Finset P) with hc
  have hinj : Function.Injective c := fun i j h => e.injective (Subtype.ext h)
  have hmem : ∀ i, c i ∈ OnP.cl J Y := fun i => (e i).2
  have hsurj : ∀ b ∈ OnP.cl J Y, ∃ i, c i = b := fun b hb => ⟨e.symm ⟨b, hb⟩, by simp [hc]⟩
  have hmap : univ.map ⟨c, hinj⟩ = OnP.cl J Y := by
    ext b
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨i, hi⟩ => hi ▸ hmem i, hsurj b⟩
  have hne : ∀ i, (c i).Nonempty := fun i => (cl_part hs Y).1 _ (hmem i)
  have hn1 : 1 ≤ n := by
    obtain ⟨p, hp⟩ := hY
    exact Finset.card_pos.2 ⟨_, clus_mem hp⟩
  have hcune : ∀ i, (cu x.sp (c i)).Nonempty := by
    intro i
    obtain ⟨p, hp⟩ := hne i
    obtain ⟨q, hq⟩ := hx.ne p
    exact ⟨q, Finset.mem_biUnion.2 ⟨p, hp, hq⟩⟩
  choose zz hz1 hz2 hz3 using fun i j => min_dist d (hcune i) (hcune j)
  have hsep : ∀ i j, i ≠ j → ∀ p ∈ c i, ∀ p' ∈ c j, ¬ JJ d x.sp D p p' := fun i j hij p hp p' hp' =>
    cl_sep hs (hmem i) (hmem j) (fun h => hij (hinj h)) hp hp'
  have hprod : ∀ f : Finset P → ℝ, ∏ i, f (c i) = ∏ b ∈ OnP.cl J Y, f b := fun f => by rw [← hmap, Finset.prod_map]; rfl
  have hprod2 : ∀ f : P → ℝ, ∏ i, ∏ p ∈ c i, f p = ∏ p ∈ Y, f p := by
    intro f
    rw [hprod fun b => ∏ p ∈ b, f p]
    conv_rhs => rw [← cl_union hs Y]
    rw [Finset.prod_biUnion]
    · rfl
    · intro b hb b' hb' h
      exact (cl_part hs Y).2.1 b hb b' hb' h
  set tr := RecB.GenP1663.BprimeT.treeSum fun i j => K₁ * Real.exp (-(ν / 2) * (d (zz i j).1 (zz i j).2 : ℝ)) with htr
  have htr0 : 0 ≤ tr := RecB.GenPK112.GTiG4.treeSum_nonneg fun _ _ => mul_nonneg hK (Real.exp_pos _).le
  have ha0 : 0 ≤ ∏ p ∈ Y, (2 : ℝ) ^ (n₀ * (x.sp p).card) * x.a p := Finset.prod_nonneg fun p _ => mul_nonneg (by positivity) (hx.a_nonneg p)
  refine ⟨(∏ p ∈ Y, (2 : ℝ) ^ (n₀ * (x.sp p).card) * x.a p) * tr, mul_nonneg ha0 htr0, fun q hq => ?_, fun p₀ hp₀ N hN => ?_⟩
  · have hG0 : ∀ i (τ : (c i) → Finset s.I), 0 ≤ gMass C (labs cb (cu x.sp (c i))) (1 + η) fun y => ∏ p : c i, β p (τ p) y := fun i τ =>
      gMass_nonneg hC _ (by linarith) fun y => Finset.prod_nonneg fun p _ => hx.β_nonneg _ _ _
    have h20 : 0 ≤ ∏ p ∈ Y, (2 : ℝ) ^ (n₀ * (x.sp p).card) := Finset.prod_nonneg fun p _ => by positivity
    have h1 := Sys.NB.sum (s := s) (q := q) (univ : Finset (∀ i, (c i) → Finset s.I)) (F := fun σ => tm x C c σ)
      (B := fun σ => s.wt q ((univ : Finset (Σ i, c i)).biUnion fun q => σ q.1 q.2) * ((∏ i, gMass C (labs cb (cu x.sp (c i))) (1 + η) fun y => ∏ p : c i, β p (σ i p) y) *
        ((∏ p ∈ Y, (2 : ℝ) ^ (n₀ * (x.sp p).card)) * tr))) (by
        intro σ _
        refine Sys.NB.of_reads q _ ?_ (tm_reads hx c σ) fun ω => ?_
        · exact mul_nonneg (Finset.prod_nonneg fun i _ => hG0 i _) (mul_nonneg h20 htr0)
        · rw [← hprod2]
          exact tm_le hTB hK hη hC hd hcard hx hn1 c hne hsep (fun i j => (zz i j).1) (fun i j => (zz i j).2) hz1 hz2 hz3 σ ω)
    refine (h1.congr fun ω => zeta_eq hL hC hx J hs hn1 c hinj hmap ω).mono ?_
    simp only [← mul_assoc]
    rw [← Finset.sum_mul, ← Finset.sum_mul]
    have h2 := sum_wt hA hγ hη hC hlip hd hx c (fun i => cl_subset (hmem i)) hq
    rw [hprod2] at h2
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 h20) htr0).trans (le_of_eq ?_)
    rw [Finset.prod_mul_distrib]
    ring
  · obtain ⟨j₀, hj₀⟩ := hsurj _ (clus_mem (J := J) hp₀)
    have hcN : n ≤ N + 1 := (Finset.card_le_univ _).trans hN
    have h3 := tree_polymer (D := D) hd hA hγ x.len hx.graph hx.ne c hinj hne (fun i p hp q hq => cl_conn hs (hmem i) hp hq) (Y := Y)
      (fun p hp => by
        obtain ⟨i, hi⟩ := hsurj _ (clus_mem (J := J) hp)
        exact ⟨i, by rw [hi]; exact self_mem_clus hp⟩) (fun i j => (zz i j).1) (fun i j => (zz i j).2) hz1 hz2 hK hν N hcN j₀
    rw [hmap, hprod (Wc d x.sp D A γ x.len), hj₀] at h3
    calc _ = (∏ p ∈ Y, (2 : ℝ) ^ (n₀ * (x.sp p).card) * x.a p) * (MM d A γ (cu x.sp Y) ^ 2 * tr) := by ring
      _ ≤ _ := by
          refine (mul_le_mul_of_nonneg_left h3 ha0).trans (le_of_eq ?_)
          ring

/-- the expansion of the product over a set of pieces. -/
theorem expand (hC : C.PosDef) (hx : OKY x β d cb C o η κ₀ γ ε) {J : P → P → Prop} (hr : ∀ a, J a a) (hs : ∀ a b, J a b → J b a) (Λ : Finset P) (ω : s.Om) :
    gE C (fun y => ∏ p ∈ Λ, (1 + x.F p y ω)) = polyZ (inc J) (fun Y ω => zeta J (Fm x C ω) Y) (Λ.powerset.erase ∅) ω := by
  rw [NmP.polyZ_eq, ← regroup hr hs (Fm x C ω) (Fm_empty hC ω) Λ]
  have e : (fun y => ∏ p ∈ Λ, (1 + x.F p y ω)) = fun y => ∑ X ∈ Λ.powerset, ∏ p ∈ X, x.F p y ω := by
    funext y; exact Finset.prod_one_add Λ
  rw [e, gE_sum hC Λ.powerset fun X => Bd.prod X fun p => F_bd hx p ω]
  rfl

/-- the numerator: the polymers that contain `o`. -/
theorem num_eq (hC : C.PosDef) (hx : OKY x β d cb C o η κ₀ γ ε) {J : P → P → Prop} (hr : ∀ a, J a a) (hs : ∀ a b, J a b → J b a) (ω : s.Om) :
    x.N C o ω = ∑ Y ∈ univ.filter (fun Y : Finset P => o ∈ Y), zeta J (Fm x C ω) Y *
      polyZ (inc J) (fun Y ω => zeta J (Fm x C ω) Y) (((univ.erase o).powerset.erase ∅).filter fun X => ¬ inc J Y X) ω := by
  have h1 : x.N C o ω + x.Z C o ω = gE C fun y => ∏ p, (1 + x.F p y ω) := by
    have hb : Bd fun y => ∏ p ∈ univ.erase o, (1 + x.F p y ω) := by
      refine Bd.prod _ fun p => ?_
      obtain ⟨hm, B, hB⟩ := F_bd hx p ω
      exact ⟨measurable_const.add hm, 1 + B, fun y => (norm_add_le _ _).trans (by rw [norm_one]; linarith [hB y])⟩
    have hb2 : Bd fun y => x.F o y ω * ∏ p ∈ univ.erase o, (1 + x.F p y ω) := by
      obtain ⟨hm, B, hB⟩ := F_bd hx o ω
      obtain ⟨hm', B', hB'⟩ := hb
      refine ⟨hm.mul hm', B * B', fun y => ?_⟩
      rw [norm_mul]
      exact mul_le_mul (hB y) (hB' y) (norm_nonneg _) ((norm_nonneg _).trans (hB y))
    unfold PData.N PData.Z gE
    rw [← integral_add (hb2.integrable hC) (hb.integrable hC)]
    congr 1
    funext y
    show _ = (PRF1P.pdens C y : ℂ) * ∏ p, (1 + x.F p y ω)
    rw [← Finset.mul_prod_erase univ (fun p => 1 + x.F p y ω) (Finset.mem_univ o)]
    ring
  have h2 : x.Z C o ω = polyZ (inc J) (fun Y ω => zeta J (Fm x C ω) Y) ((univ.erase o).powerset.erase ∅) ω := expand hC hx hr hs _ ω
  rw [expand hC hx hr hs univ ω, h2] at h1
  have h3 : (univ : Finset P).powerset.erase ∅ = (univ.erase o).powerset.erase ∅ ∪ univ.filter (fun Y : Finset P => o ∈ Y) := by
    ext Y
    simp only [Finset.mem_erase, Finset.mem_powerset, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Finset.subset_univ, and_true]
    constructor
    · intro hY
      by_cases ho : o ∈ Y
      · exact Or.inr ho
      · exact Or.inl ⟨hY, fun p hp => Finset.mem_erase.2 ⟨fun h => ho (h ▸ hp), Finset.mem_univ _⟩⟩
    · rintro (h | h)
      · exact h.1
      · exact Finset.ne_empty_of_mem h
  have h4 : Disjoint ((univ.erase o).powerset.erase ∅) (univ.filter fun Y : Finset P => o ∈ Y) := by
    rw [Finset.disjoint_left]
    intro Y hY hY'
    exact (Finset.mem_erase.1 (Finset.mem_powerset.1 (Finset.mem_erase.1 hY).2 (Finset.mem_filter.1 hY').2)).1 rfl
  have h5 := polyZ_add (inc J) (inc_symm hs) (fun Y ω => zeta J (Fm x C ω) Y) _ _ h4 (fun X hX Y hY =>
    Or.inr ⟨o, (Finset.mem_filter.1 hX).2, o, (Finset.mem_filter.1 hY).2, hr o⟩) ω
  have h6 := Eq.trans (show polyZ (inc J) (fun Y ω => zeta J (Fm x C ω) Y) ((univ : Finset P).powerset.erase ∅) ω = _ by
    rw [h3]
    congr! 1
    ext Y
    simp only [Finset.mem_union]) h5
  rw [h6] at h1
  linear_combination h1

theorem vh_nonneg {κ₀ : ℝ} (hx : OKY x β d cb C o η κ₀ γ ε) (n₀ : ℕ) (A : ℝ) (p : P) : 0 ≤ vh x n₀ A γ p :=
  mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (hx.a_nonneg p)) (sq_nonneg _)) (Real.exp_pos _).le

theorem v0_nonneg {κ₀ : ℝ} (hx : OKY x β d cb C o η κ₀ γ ε) (n₀ : ℕ) (A : ℝ) (p : P) : 0 ≤ v0 x o n₀ A γ p := by
  unfold v0; split_ifs; exacts [le_rfl, vh_nonneg hx n₀ A p]

theorem v0_sum (n₀ : ℕ) {A : ℝ} (hA : 1 ≤ A) (hx : OKY x β d cb C o η (kap n₀ A) γ ε) (q : Q) :
    ∑ p ∈ univ.filter (fun p => q ∈ x.sp p), v0 x o n₀ A γ p * Real.exp (2 * ((x.sp p).card : ℝ)) ≤ ε := by
  refine le_trans (le_of_eq ?_) (hx.sums q)
  rw [Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases h : p = o
  · simp [v0, h]
  · by_cases h' : q ∈ x.sp p
    · rw [ite_eq_left h', ite_eq_left ⟨h, h'⟩, ← vh_eq n₀ hA]
      simp [v0, h]
    · rw [ite_eq_right h', ite_eq_right fun h2 => h' h2.2]

/-- the activity against the majorant. -/
theorem act_le_maj {κ₀ : ℝ} (hx : OKY x β d cb C o η κ₀ γ ε) {n₀ D N : ℕ} {A K μ E a : ℝ} (hK : 0 ≤ K) (ha : a ≤ 1) {Y : Finset P} {p₀ : P} (hp₀ : p₀ ∈ Y)
    (ho : o ∉ Y ∨ p₀ = o)
    (hE : MM d A γ (cu x.sp Y) ^ 2 * E ≤ (∏ p ∈ Y, (2 : ℝ) ^ (n₀ * (x.sp p).card) * x.a p) * (∏ c ∈ OnP.cl (JJ d x.sp D) Y, Wc d x.sp D A γ x.len c) *
          PolymerGas.rtp (fun a b => far d K μ (cu x.sp a) (cu x.sp b)) N (OnP.cl (JJ d x.sp D) Y) (clus (JJ d x.sp D) Y p₀)) (hd : Cubes Q d) :
    MM d A γ (cu x.sp Y) ^ 2 * E * Real.exp (a * ((cu x.sp Y).card : ℝ)) ≤ vh x n₀ A γ p₀ *
      maj (JJ d x.sp D) (kj d x.sp D ((A * Real.exp (γ * (D : ℝ))) ^ 2)) (fun a b => far d K μ (cu x.sp a) (cu x.sp b)) (v0 x o n₀ A γ) N p₀ Y := by
  have hs : ∀ a b, JJ d x.sp D a b → JJ d x.sp D b a := JJ_symm hd
  set J := JJ d x.sp D with hJ
  set R := PolymerGas.rtp (fun a b => far d K μ (cu x.sp a) (cu x.sp b)) N (OnP.cl J Y) (clus J Y p₀) with hR
  have hR0 : 0 ≤ R := PolymerGas.rtp_nonneg _ (fun _ _ => far_nonneg hK _ _) _ _ _
  set T := ∏ c ∈ OnP.cl J Y, PolymerGas.tps (kj d x.sp D ((A * Real.exp (γ * (D : ℝ))) ^ 2)) c with hT
  have hW : ∏ c ∈ OnP.cl J Y, Wc d x.sp D A γ x.len c = (∏ p ∈ Y, (A ^ (x.sp p).card * Real.exp (γ * (x.len p : ℝ))) ^ 2) * T := by
    unfold Wc
    rw [Finset.prod_mul_distrib]
    congr 1
    conv_rhs => rw [← cl_union hs Y]
    rw [Finset.prod_biUnion]
    · rfl
    · intro b hb b' hb' h
      exact (cl_part hs Y).2.1 b hb b' hb' h
  have hW0 : 0 ≤ ∏ c ∈ OnP.cl J Y, Wc d x.sp D A γ x.len c := Finset.prod_nonneg fun c _ => Wc_nonneg _ _
  have h1 : Real.exp (a * ((cu x.sp Y).card : ℝ)) ≤ ∏ p ∈ Y, Real.exp ((x.sp p).card : ℝ) := by
    rw [← Real.exp_sum]
    refine Real.exp_le_exp.2 (le_trans ?_ (cu_card x.sp Y))
    have h2 : (0 : ℝ) ≤ ((cu x.sp Y).card : ℝ) := Nat.cast_nonneg _
    nlinarith
  have ha0 : 0 ≤ ∏ p ∈ Y, (2 : ℝ) ^ (n₀ * (x.sp p).card) * x.a p := Finset.prod_nonneg fun p _ => mul_nonneg (by positivity) (hx.a_nonneg p)
  refine (mul_le_mul hE h1 (Real.exp_pos _).le (mul_nonneg (mul_nonneg ha0 hW0) hR0)).trans (le_of_eq ?_)
  have h3 : vh x n₀ A γ p₀ * ∏ p ∈ Y.erase p₀, v0 x o n₀ A γ p = ∏ p ∈ Y, vh x n₀ A γ p := by
    rw [← Finset.mul_prod_erase Y (vh x n₀ A γ) hp₀]
    congr 1
    refine Finset.prod_congr rfl fun p hp => ?_
    have hpo : p ≠ o := by
      rintro rfl
      rcases ho with h | h
      · exact h (Finset.mem_of_mem_erase hp)
      · exact Finset.ne_of_mem_erase hp h.symm
    simp [v0, hpo]
  unfold maj
  rw [← hR, ← hT, ← mul_assoc, ← mul_assoc, h3, hW]
  have h4 : ∏ p ∈ Y, vh x n₀ A γ p = (∏ p ∈ Y, (2 : ℝ) ^ (n₀ * (x.sp p).card) * x.a p) *
      (∏ p ∈ Y, (A ^ (x.sp p).card * Real.exp (γ * (x.len p : ℝ))) ^ 2) * ∏ p ∈ Y, Real.exp ((x.sp p).card : ℝ) := by
    unfold vh
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  rw [h4]
  ring


/-- the bound for one system of pieces, with the explicit constants. -/
theorem one_aux {A ν K₁ : ℝ} {n₀ D : ℕ} (hTB : TB d cb C ν η D K₁) (hL : TruncLinear) (hK : 0 ≤ K₁) (hη : 0 < η) (hC : C.PosDef) (hA : 1 ≤ A)
    (hγ : 0 ≤ γ) (hν0 : 0 < ν) (hν : 8 * γ ≤ ν) (hlip : s.Lip d A γ) (hd : Cubes Q d)
    (hcard : ∀ q, (univ.filter fun u => cb u = q).card ≤ n₀ ∧ ∃ u, cb u = q) (hε : 0 ≤ ε) (hx : OKY x β d cb C o η (kap n₀ A) γ ε)
    {t Δ δ₁ δ₂ a : ℝ} (ht : t = A * Real.exp (γ * (D : ℝ))) (hΔ : Δ = (2 * (D : ℝ) + 1) ^ 3) (hδ₁ : δ₁ = t ^ 2 * Δ * ε) (hδ₂ : δ₂ = K₁ * A ^ 2 * S0 (ν / 4) * ε)
    (ha : a = 2 * (t * Δ * ε)) (h1 : δ₁ + δ₂ ≤ 1) (h2 : a ≤ 1) :
    (∀ ω, x.Z C o ω ≠ 0) ∧ ∀ q₀ ∈ x.sp o,
      s.NB q₀ (x.Ex C o) (x.a o * Real.exp (kap n₀ A * ((x.sp o).card : ℝ) + 2 * γ * (x.len o : ℝ))) ∧
      s.NB q₀ (fun ω => x.Ex C o ω - gE C fun y => x.F o y ω)
        ((a + (δ₁ + δ₂)) * (x.a o * Real.exp (kap n₀ A * ((x.sp o).card : ℝ) + 2 * γ * (x.len o : ℝ)))) := by
  -- the constants
  have hA0 : 0 ≤ A := zero_le_one.trans hA
  have ht1 : 1 ≤ t := by rw [ht]; exact one_le_ef (d := fun _ _ : Unit => D) hA hγ ((), ())
  have ht0 : 0 ≤ t := zero_le_one.trans ht1
  have hΔ1 : 1 ≤ Δ := by rw [hΔ]; exact one_le_pow₀ (by have : (0 : ℝ) ≤ D := Nat.cast_nonneg _; linarith)
  have hKA : 0 ≤ K₁ * A ^ 2 := mul_nonneg hK (sq_nonneg _)
  have hδ₁0 : 0 ≤ δ₁ := by rw [hδ₁]; positivity
  have hδ₂0 : 0 ≤ δ₂ := by rw [hδ₂]; exact mul_nonneg (mul_nonneg hKA (S0_nonneg _)) hε
  have ha0 : 0 ≤ a := by rw [ha]; positivity
  -- the polymers and their activities
  have hJr : ∀ p, JJ d x.sp D p p := JJ_refl hd hx.ne
  have hJs : ∀ p p', JJ d x.sp D p p' → JJ d x.sp D p' p := JJ_symm hd
  set J := JJ d x.sp D with hJ
  set ζ : Finset P → s.Om → ℂ := fun Y ω => zeta J (Fm x C ω) Y with hζ
  choose! E hE0 hENB hEm using fun Y (hY : Y.Nonempty) => zeta_bound hTB hL hK hη hC hA hγ hν hlip hd hcard hx Y hY
  set M0 : Finset P → ℝ := fun Y => MM d A γ (cu x.sp Y) with hM0
  have hM01 : ∀ Y, 1 ≤ M0 Y := fun Y => one_le_MM hA hγ _
  set N := Fintype.card (Finset P) with hN
  set mj : P → Finset P → ℝ := fun p₀ Y => maj J (kj d x.sp D (t ^ 2)) (fun a b => far d (K₁ * A ^ 2) (ν / 4) (cu x.sp a) (cu x.sp b)) (v0 x o n₀ A γ) N p₀ Y
    with hmj
  set g : Finset P → ℝ := fun Y => M0 Y ^ 2 * E Y * Real.exp (a * ((cu x.sp Y).card : ℝ)) with hg
  have hg0 : ∀ Y, Y.Nonempty → 0 ≤ g Y := fun Y hY => mul_nonneg (mul_nonneg (sq_nonneg _) (hE0 Y hY)) (Real.exp_pos _).le
  have hgm : ∀ (Y : Finset P) (p₀ : P), p₀ ∈ Y → (o ∉ Y ∨ p₀ = o) → g Y ≤ vh x n₀ A γ p₀ * mj p₀ Y := by
    intro Y p₀ hp₀ ho
    have h := act_le_maj (N := N) (a := a) hx hKA h2 hp₀ ho (hEm Y ⟨p₀, hp₀⟩ p₀ hp₀ N (Nat.le_succ _)) hd
    rw [← ht] at h
    exact h
  have hv0 := v0_nonneg hx n₀ A
  have hvs := v0_sum n₀ hA hx
  have hmj0 : ∀ p₀ Y, 0 ≤ mj p₀ Y := fun p₀ Y => maj_nonneg (kj_nonneg (sq_nonneg _)) (fun _ _ => far_nonneg hKA _ _) hv0 N p₀ Y
  have hmjs : ∀ p₀, ∑ Y ∈ univ.filter (fun Y : Finset P => p₀ ∈ Y), mj p₀ Y ≤ Real.exp ((δ₁ + δ₂) * ((x.sp p₀).card : ℝ)) := by
    intro p₀
    have h := maj_sum2 (D := D) (U := t ^ 2) (K := K₁ * A ^ 2) (μ := ν / 4) hd hv0 (sq_nonneg _) hKA (by linarith) hε hvs
      (by rw [← hΔ, ← hδ₁]; linarith) (by rw [← hδ₂]; linarith) N p₀
    rw [← hΔ, ← hδ₁, ← hδ₂] at h
    exact h
  -- the activities without `o`
  set h : Finset P → ℝ := fun Y => if Y.Nonempty ∧ o ∉ Y then g Y else 0 with hh
  have hh0 : ∀ Y, 0 ≤ h Y := fun Y => by
    simp only [hh]; split_ifs with h3; exacts [hg0 Y h3.1, le_rfl]
  have hhq : ∀ q, ∑ Y ∈ univ.filter (fun Y : Finset P => q ∈ cu x.sp Y), h Y ≤ ε := by
    intro q
    refine (union_sum h hh0 q).trans (le_trans (Finset.sum_le_sum fun p₀ _ => ?_) (hvs q))
    have h3 : ∀ Y ∈ univ.filter (fun Y : Finset P => p₀ ∈ Y), h Y ≤ v0 x o n₀ A γ p₀ * mj p₀ Y := by
      intro Y hY
      have hY := (Finset.mem_filter.1 hY).2
      simp only [hh]
      split_ifs with h4
      · have hpo : p₀ ≠ o := fun e => h4.2 (e ▸ hY)
        have h5 := hgm Y p₀ hY (Or.inl h4.2)
        simpa [v0, hpo] using h5
      · exact mul_nonneg (hv0 _) (hmj0 _ _)
    refine (Finset.sum_le_sum h3).trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ((hmjs p₀).trans (Real.exp_le_exp.2 ?_)) (hv0 _)
    exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  -- the ratio of partition functions
  obtain ⟨qs, hqs⟩ := hx.ne o
  set z : Finset P → s.Om → ℂ := fun Y ω => if Y.Nonempty ∧ o ∉ Y then ζ Y ω else 0 with hz
  set c : Finset P → Finset Q := fun Y => if Y.Nonempty then cu x.sp Y else {qs} with hc
  have hcY : ∀ Y : Finset P, Y.Nonempty → c Y = cu x.sp Y := fun Y hY => by simp only [hc]; rw [ite_eq_left hY]
  have hcne : ∀ Y, (c Y).Nonempty := by
    intro Y
    by_cases hY : Y.Nonempty
    · rw [hcY Y hY]
      obtain ⟨p, hp⟩ := hY
      obtain ⟨q, hq⟩ := hx.ne p
      exact ⟨q, Finset.mem_biUnion.2 ⟨p, hp, hq⟩⟩
    · simp only [hc]; rw [ite_eq_right hY]; exact Finset.singleton_nonempty _
  set ρ : Finset P → ℝ := fun Y => if Y.Nonempty ∧ o ∉ Y then M0 Y * E Y else 0 with hρ
  have hterm : ∀ Y, t * ρ Y * MM d A γ (c Y) * Real.exp (a * ((c Y).card : ℝ)) = t * h Y := by
    intro Y
    simp only [hρ, hh]
    split_ifs with h3
    · rw [hcY Y h3.1]; simp only [hg, hM0]; ring
    · ring
  have hsingle : ∀ Y, h Y ≤ ε := by
    intro Y
    by_cases hY : Y.Nonempty
    · obtain ⟨q, hq⟩ := hcne Y
      rw [hcY Y hY] at hq
      exact (Finset.single_le_sum (f := h) (fun Y _ => hh0 Y) (Finset.mem_filter.2 ⟨Finset.mem_univ Y, hq⟩)).trans (hhq q)
    · simp only [hh]; rw [ite_eq_right fun h3 => hY h3.1]; exact hε
  have hR := ratioBound (Q := Q) (P := Finset P) s (inc J) z c (fun q Y => ∃ q' ∈ c Y, d q q' ≤ D) ρ (fun Y => MM d A γ (c Y)) t a
    inc_refl (inc_symm hJs)
    (fun Y => by simp only [hρ]; split_ifs with h3; exacts [mul_nonneg (zero_le_one.trans (hM01 Y)) (hE0 Y h3.1), le_rfl])
    (fun Y => one_le_MM hA hγ _) ht1 ha0
    (fun Y q hq => by
      simp only [hρ, hz]
      by_cases h3 : Y.Nonempty ∧ o ∉ Y
      · simp only [h3, not_false_eq_true, and_self, ite_true]
        rw [hcY Y h3.1] at hq
        exact hENB Y h3.1 q hq
      · simp only [h3, ite_false]
        simpa using Sys.NB.const (s := s) q 0)
    (fun X Y hXY => by
      rcases hXY with rfl | ⟨p, hp, p', hp', q, hq, q', hq', hdq⟩
      · obtain ⟨q, hq⟩ := hcne X
        exact ⟨q, hq, q, hq, by rw [hd.self]; exact Nat.zero_le _⟩
      · refine ⟨q, ?_, q', ?_, hdq⟩
        · rw [hcY X ⟨p, hp⟩]; exact Finset.mem_biUnion.2 ⟨p, hp, hq⟩
        · rw [hcY Y ⟨p', hp'⟩]; exact Finset.mem_biUnion.2 ⟨p', hp', hq'⟩)
    (fun q Y hqY => by
      obtain ⟨q', hq', hdq⟩ := hqY
      refine ⟨q', hq', fun F B hF => (Sys.NB.move hlip q q' hA0 hF).mono ?_⟩
      refine mul_le_mul_of_nonneg_right ?_ hF.nonneg
      rw [ht]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hγ)) hA0
      exact_mod_cast hdq)
    (fun X H B hHB q₀ hq₀ => by
      obtain ⟨G, hG, hM⟩ := MM_exists d A γ (c X)
      rw [hM]
      exact merge s d A γ hA hγ hlip hd.symm (c X) G hG H B hHB q₀ hq₀)
    (fun Y => by
      rw [hterm]
      have h3 : t * h Y ≤ t * ε := mul_le_mul_of_nonneg_left (hsingle Y) ht0
      have h4 : t * ε ≤ t * Δ * ε := by
        have : t * ε * 1 ≤ t * ε * Δ := mul_le_mul_of_nonneg_left hΔ1 (mul_nonneg ht0 hε)
        linarith
      linarith)
    (fun q => by
      simp only [hterm]
      rw [← Finset.mul_sum, ha]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ ht0
      have h3 := near_sum hd (cu x.sp) h hh0 ε hhq hε {q} D
      rw [Finset.card_singleton, Nat.cast_one, one_mul, ← hΔ] at h3
      refine le_trans ?_ h3
      rw [Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_le_sum fun Y _ => ?_
      by_cases hY : Y.Nonempty
      · rw [hcY Y hY]
        split_ifs with h6 h7 h7
        · exact le_rfl
        · exact absurd ⟨q, Finset.mem_singleton_self q, h6⟩ h7
        · exact hh0 Y
        · exact le_rfl
      · have h5 : h Y = 0 := by simp only [hh]; rw [ite_eq_right fun h3 => hY h3.1]
        rw [h5]; simp)
    ((univ.erase o).powerset.erase ∅)
  have hzζ : ∀ (Λ : Finset (Finset P)), Λ ⊆ (univ.erase o).powerset.erase ∅ → ∀ ω, polyZ (inc J) z Λ ω = polyZ (inc J) ζ Λ ω := by
    intro Λ hΛ ω
    refine polyZ_congr (inc J) fun Y hY => ?_
    have h3 := Finset.mem_erase.1 (hΛ hY)
    have h4 : Y.Nonempty ∧ o ∉ Y := ⟨Finset.nonempty_iff_ne_empty.2 h3.1, fun ho => (Finset.mem_erase.1 (Finset.mem_powerset.1 h3.2 ho)).1 rfl⟩
    simp only [hz]
    rw [ite_eq_left h4]
  have hZ : ∀ ω, x.Z C o ω = polyZ (inc J) z ((univ.erase o).powerset.erase ∅) ω := fun ω => by
    rw [hzζ _ (Finset.Subset.refl _) ω]
    exact expand hC hx hJr hJs _ ω
  have hZ0 : ∀ ω, x.Z C o ω ≠ 0 := fun ω => by rw [hZ]; exact hR.1 ω
  refine ⟨hZ0, fun q₀ hq₀ => ?_⟩
  -- the ratios
  set r : Finset P → s.Om → ℂ := fun Y ω => polyZ (inc J) z (((univ.erase o).powerset.erase ∅).filter fun X => ¬ inc J Y X) ω /
    polyZ (inc J) z ((univ.erase o).powerset.erase ∅) ω with hr
  set So := univ.filter (fun Y : Finset P => o ∈ Y) with hSo
  have hEx : ∀ ω, x.Ex C o ω = ∑ Y ∈ So, ζ Y ω * r Y ω := by
    intro ω
    unfold PData.Ex
    rw [num_eq hC hx hJr hJs ω, hZ ω, Finset.sum_div]
    refine Finset.sum_congr rfl fun Y _ => ?_
    simp only [hr]
    rw [hzζ (((univ.erase o).powerset.erase ∅).filter fun X => ¬ inc J Y X) (Finset.filter_subset _ _) ω, mul_div_assoc]
  have hoq : ∀ Y ∈ So, q₀ ∈ cu x.sp Y := fun Y hY => Finset.mem_biUnion.2 ⟨o, (Finset.mem_filter.1 hY).2, hq₀⟩
  have hYne : ∀ Y ∈ So, Y.Nonempty := fun Y hY => ⟨o, (Finset.mem_filter.1 hY).2⟩
  have hrY : ∀ Y ∈ So, s.NB q₀ (r Y) (M0 Y * Real.exp (a * ((cu x.sp Y).card : ℝ))) ∧
      s.NB q₀ (fun ω => r Y ω - 1) (M0 Y * (Real.exp (a * ((cu x.sp Y).card : ℝ)) - 1)) := by
    intro Y hY
    have h3 := hR.2 Y q₀ (by rw [hcY Y (hYne Y hY)]; exact hoq Y hY)
    rw [hcY Y (hYne Y hY)] at h3
    exact h3
  have hterms : ∀ Y ∈ So, s.NB q₀ (fun ω => ζ Y ω * r Y ω) (g Y) := by
    intro Y hY
    refine ((hENB Y (hYne Y hY) q₀ (hoq Y hY)).mul (hrY Y hY).1).mono (le_of_eq ?_)
    simp only [hg, hM0]; ring
  have hvo : 0 ≤ vh x n₀ A γ o := vh_nonneg hx n₀ A o
  have hgo : ∀ Y ∈ So, g Y ≤ vh x n₀ A γ o * mj o Y := fun Y hY => hgm Y o (Finset.mem_filter.1 hY).2 (Or.inr rfl)
  have hvoe := vh_eq (x := x) n₀ hA γ o
  have hk : (0 : ℝ) ≤ ((x.sp o).card : ℝ) := Nat.cast_nonneg _
  constructor
  · refine ((Sys.NB.sum So hterms).congr hEx).mono ?_
    refine (Finset.sum_le_sum hgo).trans ?_
    rw [← Finset.mul_sum, ← hvoe]
    refine mul_le_mul_of_nonneg_left ((hmjs o).trans (Real.exp_le_exp.2 ?_)) hvo
    exact mul_le_mul_of_nonneg_right (by linarith) hk
  · have hoS : ({o} : Finset P) ∈ So := Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_singleton_self o⟩
    have hcuo : cu x.sp {o} = x.sp o := Finset.singleton_biUnion
    have h3 := ((hENB {o} (hYne _ hoS) q₀ (hoq _ hoS)).mul (hrY _ hoS).2).add
      (Sys.NB.sum (So.erase {o}) fun Y hY => hterms Y (Finset.mem_of_mem_erase hY))
    refine (h3.congr fun ω => ?_).mono ?_
    · rw [hEx ω, ← Finset.add_sum_erase So _ hoS]
      have h4 : ζ {o} ω = gE C fun y => x.F o y ω := zeta_single ω
      rw [← h4]
      simp only [hζ]
      ring
    · have h5 : mj o {o} = 1 := maj_single _ _ _ _
      have h6 := hgo _ hoS
      rw [h5, mul_one] at h6
      have h7 : M0 {o} ^ 2 * E {o} ≤ vh x n₀ A γ o := by
        refine le_trans ?_ h6
        simp only [hg]
        exact le_mul_of_one_le_right (mul_nonneg (sq_nonneg _) (hE0 _ (hYne _ hoS))) (Real.one_le_exp (mul_nonneg ha0 (Nat.cast_nonneg _)))
      have h8 := exp_sub_one_le ha0 h2 (x.sp o).card
      have h9 := exp_sub_one_le (add_nonneg hδ₁0 hδ₂0) h1 (x.sp o).card
      have h10 : 0 ≤ Real.exp (a * ((x.sp o).card : ℝ)) - 1 := sub_nonneg.2 (Real.one_le_exp (mul_nonneg ha0 hk))
      have h11 : M0 {o} * E {o} * (M0 {o} * (Real.exp (a * ((cu x.sp {o}).card : ℝ)) - 1)) ≤ vh x n₀ A γ o * (a * Real.exp (2 * ((x.sp o).card : ℝ))) := by
        rw [hcuo]
        calc _ = M0 {o} ^ 2 * E {o} * (Real.exp (a * ((x.sp o).card : ℝ)) - 1) := by ring
          _ ≤ _ := mul_le_mul h7 h8 h10 hvo
      have h12 : ∑ Y ∈ So.erase {o}, g Y ≤ vh x n₀ A γ o * ((δ₁ + δ₂) * Real.exp (2 * ((x.sp o).card : ℝ))) := by
        refine (Finset.sum_le_sum fun Y hY => hgo Y (Finset.mem_of_mem_erase hY)).trans ?_
        rw [← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left (le_trans ?_ h9) hvo
        have h13 := Finset.add_sum_erase So (mj o) hoS
        rw [h5] at h13
        have h14 := hmjs o
        linarith
      refine (add_le_add h11 h12).trans (le_of_eq ?_)
      rw [← hvoe]
      ring

/-- the one-point theorem for pieces whose parts have bounds that depend on the field: statement as `OnePoint`. -/
def OnePointY : Prop := ∀ (c₁ c₂ K ν η A γ : ℝ) (n₀ : ℕ), 0 < c₁ → c₁ ≤ c₂ → 0 ≤ K → 0 < ν → 0 < η → η ≤ 1 → 1 ≤ A → 0 ≤ γ → 8 * γ ≤ ν →
  ∃ κ₀ ε₀ C₀ : ℝ, 0 < κ₀ ∧ 0 < ε₀ ∧ 0 < C₀ ∧
    ∀ (Q L : Type) [Fintype Q] [Fintype L] (d : Q → Q → ℕ) (cb : L → Q) (C : Matrix L L ℝ), Cubes Q d →
      (∀ q, (univ.filter fun u => cb u = q).card ≤ n₀ ∧ ∃ u, cb u = q) → CovClass d cb C c₁ c₂ K ν →
      ∀ s : Sys Q, s.Lip d A γ → ∀ (P : Type) [Fintype P] (x : PData s L P) (β : P → Finset s.I → (L → ℝ) → ℝ) (o : P) (ε : ℝ), 0 ≤ ε → ε ≤ ε₀ → OKY x β d cb C o η κ₀ γ ε →
        (∀ ω, x.Z C o ω ≠ 0) ∧ ∀ q₀ ∈ x.sp o,
          s.NB q₀ (x.Ex C o) (C₀ * x.a o * Real.exp (κ₀ * ((x.sp o).card : ℝ) + 2 * γ * (x.len o : ℝ))) ∧
          s.NB q₀ (fun ω => x.Ex C o ω - gE C fun y => x.F o y ω) (C₀ * ε * x.a o * Real.exp (κ₀ * ((x.sp o).card : ℝ) + 2 * γ * (x.len o : ℝ)))

/-- **The one-point theorem** for parts with bounds that depend on the field. -/
theorem onePointY (hT : TruncBound) (hL : TruncLinear) : OnePointY := by
  intro c₁ c₂ K ν η A γ n₀ hc₁ hc₂ hK hν hη hη1 hA hγ hγν
  obtain ⟨D, K₁, hK₁, hTB⟩ := hT c₁ c₂ K ν η n₀ hc₁ hc₂ hK hν hη hη1
  set t : ℝ := A * Real.exp (γ * (D : ℝ)) with ht
  set Δ : ℝ := (2 * (D : ℝ) + 1) ^ 3 with hΔ
  set S : ℝ := K₁ * A ^ 2 * S0 (ν / 4) with hS
  have hA0 : 0 ≤ A := zero_le_one.trans hA
  have ht0 : 0 ≤ t := mul_nonneg hA0 (Real.exp_pos _).le
  have hΔ0 : 0 ≤ Δ := by positivity
  have hS0 : 0 ≤ S := mul_nonneg (mul_nonneg hK₁.le (sq_nonneg _)) (S0_nonneg _)
  set c : ℝ := 2 * (t * Δ) + (t ^ 2 * Δ + S) with hc
  have hc0 : 0 ≤ c := by positivity
  refine ⟨kap n₀ A, 1 / (1 + c), 1 + c, kap_pos n₀ hA, by positivity, by positivity, ?_⟩
  intro Q L _ _ d cb C hd hcard hC s hlip P _ x β o ε hε hε1 hx
  have h1 : c * ε ≤ 1 := by
    have h2 : (1 + c) * ε ≤ (1 + c) * (1 / (1 + c)) := mul_le_mul_of_nonneg_left hε1 (by positivity)
    rw [mul_one_div_cancel (by positivity)] at h2
    linarith
  have h3 : 0 ≤ t * Δ * ε := by positivity
  have h4 : 0 ≤ t ^ 2 * Δ * ε := by positivity
  have h5 : 0 ≤ S * ε := mul_nonneg hS0 hε
  have h6 : c * ε = 2 * (t * Δ * ε) + (t ^ 2 * Δ * ε + S * ε) := by rw [hc]; ring
  have key := one_aux (o := o) (hTB Q L d cb C hd (fun q => (hcard q).1) hC) hL hK₁.le hη (pd_of_cov hc₁ hC) hA hγ hν hγν hlip hd hcard hε hx
    ht hΔ rfl rfl rfl (by linarith) (by linarith)
  refine ⟨key.1, fun q₀ hq₀ => ⟨(key.2 q₀ hq₀).1.mono ?_, (key.2 q₀ hq₀).2.mono ?_⟩⟩
  · have h7 : 0 ≤ x.a o * Real.exp (kap n₀ A * ((x.sp o).card : ℝ) + 2 * γ * (x.len o : ℝ)) := mul_nonneg (hx.a_nonneg o) (Real.exp_pos _).le
    nlinarith
  · have h7 : 0 ≤ x.a o * Real.exp (kap n₀ A * ((x.sp o).card : ℝ) + 2 * γ * (x.len o : ℝ)) := mul_nonneg (hx.a_nonneg o) (Real.exp_pos _).le
    have h8 : 2 * (t * Δ * ε) + (t ^ 2 * Δ * ε + K₁ * A ^ 2 * S0 (ν / 4) * ε) ≤ (1 + c) * ε := by
      have h9 : K₁ * A ^ 2 * S0 (ν / 4) * ε = S * ε := rfl
      rw [h9]; linarith
    refine (mul_le_mul_of_nonneg_right h8 h7).trans (le_of_eq ?_)
    ring

end

end StY
end PaperLean

/-! Part B: the parts of `exp h - 1` with bounds that depend on the field, and the pieces of the vertices -/

open Finset MeasureTheory Matrix
open scoped BigOperators Classical

namespace PaperLean
namespace StY

open StepP

noncomputable section

section Parts

variable {I : Type} [Fintype I]

theorem pw_measR {Y : Type} [MeasurableSpace Y] {h : Finset I → Y → ℝ} (hm : ∀ T, Measurable (h T)) (n : ℕ) (T : Finset I) :
    Measurable fun y => pw (fun T => h T y) n T := by
  induction n generalizing T with
  | zero => exact measurable_const
  | succ n ih =>
    show Measurable fun y => cv _ _ T
    unfold cv
    refine Finset.measurable_fun_sum _ fun p _ => ?_
    split_ifs
    · exact (ih _).mul (hm _)
    · exact measurable_const

/-- **the parts of `exp h - 1`**, with bounds that depend on the field. -/
theorem exp_parts {Q : Type} (s : Sys Q) (q : Q) {Y : Type} [MeasurableSpace Y] (h : Finset s.I → Y → s.Om → ℂ) (v : Finset s.I → Y → ℝ)
    (hv : ∀ T y, 0 ≤ v T y) (hvm : ∀ T, Measurable (v T)) (hh : ∀ T y ω, ‖h T y ω‖ ≤ v T y) (hr : ∀ T y, s.Reads T (h T y))
    (hm : ∀ T ω, Measurable fun y => h T y ω) :
    ∃ (e : Finset s.I → Y → s.Om → ℂ) (β : Finset s.I → Y → ℝ), (∀ T y, 0 ≤ β T y) ∧ (∀ T, Measurable (β T)) ∧
      (∀ y, ∑ T, s.wt q T * β T y ≤ Real.exp (∑ T, s.wt q T * v T y) - 1) ∧ (∀ T y, s.Reads T (e T y)) ∧
      (∀ T ω, Measurable fun y => e T y ω) ∧ (∀ T y ω, ‖e T y ω‖ ≤ β T y) ∧
      (∀ y ω, ∑ T, e T y ω = Complex.exp (∑ T, h T y ω) - 1) ∧ ∀ ω y y', (∀ T, h T y ω = h T y' ω) → ∀ T, e T y ω = e T y' ω := by
  have hw : ∀ T, 0 ≤ s.wt q T := fun T => zero_le_one.trans (s.one_le q T)
  set S : Y → ℝ := fun y => ∑ T, s.wt q T * v T y with hS
  have hS0 : ∀ y, 0 ≤ S y := fun y => Finset.sum_nonneg fun T _ => mul_nonneg (hw T) (hv T y)
  have hp0 : ∀ n T y, 0 ≤ pw (fun T => v T y) n T := fun n T y => pw_nonneg (fun T => hv T y) n T
  set c : ℕ → Finset s.I → Y → ℝ := fun n T y => pw (fun T => v T y) (n + 1) T / ((n + 1).factorial : ℝ) with hc
  have hc0 : ∀ n T y, 0 ≤ c n T y := fun n T y => div_nonneg (hp0 _ _ _) (by positivity)
  have hcs : ∀ n y, ∑ T, s.wt q T * c n T y ≤ S y ^ (n + 1) / ((n + 1).factorial : ℝ) := by
    intro n y
    have e : ∑ T, s.wt q T * c n T y = (∑ T, s.wt q T * pw (fun T => v T y) (n + 1) T) / ((n + 1).factorial : ℝ) := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun T _ => by simp only [hc]; ring
    rw [e]
    exact div_le_div_of_nonneg_right (wt_pw s q (fun T => hv T y) (n + 1)) (by positivity)
  have hgs : ∀ y, HasSum (fun n : ℕ => S y ^ (n + 1) / ((n + 1).factorial : ℝ)) (Real.exp (S y) - 1) := fun y => hasSum_exp_sub_one (S y)
  have hcT : ∀ T y, Summable fun n => c n T y := fun T y => Summable.of_nonneg_of_le (fun n => hc0 n T y)
    (fun n => (le_mul_of_one_le_left (hc0 n T y) (s.one_le q T)).trans
      ((Finset.single_le_sum (f := fun T => s.wt q T * c n T y) (fun U _ => mul_nonneg (hw U) (hc0 n U y)) (Finset.mem_univ T)).trans (hcs n y))) (hgs y).summable
  have hterm : ∀ T y ω n, ‖pw (fun T => h T y ω) (n + 1) T / ((n + 1).factorial : ℂ)‖ ≤ c n T y := by
    intro T y ω n
    rw [norm_div, Complex.norm_natCast]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have h1 := norm_pw (h := fun T => h T y ω) (b := fun T => v T y) (φ := 1) (fun T => hv T y) zero_le_one (fun T => by rw [mul_one]; exact hh T y ω) (n + 1) T
    rwa [one_pow, mul_one] at h1
  have hsum : ∀ T y ω, Summable fun n : ℕ => pw (fun T => h T y ω) (n + 1) T / ((n + 1).factorial : ℂ) := fun T y ω =>
    Summable.of_norm_bounded (hcT T y) (hterm T y ω)
  refine ⟨fun T y ω => ∑' n : ℕ, pw (fun T => h T y ω) (n + 1) T / ((n + 1).factorial : ℂ), fun T y => ∑' n, c n T y, fun T y => tsum_nonneg fun n => hc0 n T y,
    fun T => ?_, fun y => ?_, fun T y => ?_, fun T ω => ?_, fun T y ω => ?_, fun y ω => ?_, fun ω y y' hy T => ?_⟩
  · have h1 : ∀ N : ℕ, Measurable fun y => ∑ n ∈ Finset.range N, c n T y := fun N =>
      Finset.measurable_fun_sum _ fun n _ => (pw_measR hvm (n + 1) T).div_const _
    refine measurable_of_tendsto_metrizable h1 ?_
    rw [tendsto_pi_nhds]
    exact fun y => (hcT T y).hasSum.tendsto_sum_nat
  · have e1 : ∑ T, s.wt q T * ∑' n, c n T y = ∑' n, ∑ T, s.wt q T * c n T y := by
      rw [Summable.tsum_finsetSum fun T _ => (hcT T y).mul_left _]
      exact Finset.sum_congr rfl fun T _ => tsum_mul_left.symm
    show ∑ T, s.wt q T * ∑' n, c n T y ≤ Real.exp (S y) - 1
    rw [e1, ← (hgs y).tsum_eq]
    exact Summable.tsum_le_tsum (fun n => hcs n y) (summable_sum fun T _ => (hcT T y).mul_left _) (hgs y).summable
  · intro ω ω' hω
    refine tsum_congr fun n => ?_
    exact congrArg (· / ((n + 1).factorial : ℂ)) (pw_reads s (fun T => hr T y) (n + 1) T ω ω' hω)
  · have h1 : ∀ N : ℕ, Measurable fun y => ∑ n ∈ Finset.range N, pw (fun T => h T y ω) (n + 1) T / ((n + 1).factorial : ℂ) := fun N =>
      Finset.measurable_fun_sum _ fun n _ => (pw_meas (fun T => hm T ω) (n + 1) T).div_const _
    refine measurable_of_tendsto_metrizable h1 ?_
    rw [tendsto_pi_nhds]
    exact fun y => (hsum T y ω).hasSum.tendsto_sum_nat
  · exact tsum_of_norm_bounded (hcT T y).hasSum (hterm T y ω)
  · dsimp only
    rw [← Summable.tsum_finsetSum fun T _ => hsum T y ω, ← (hasSum_cexp_sub_one _).tsum_eq]
    refine tsum_congr fun n => ?_
    rw [← Finset.sum_div, sum_pw]
  · have : (fun T => h T y ω) = fun T => h T y' ω := funext hy
    simp only [this]

end Parts

variable {Q L : Type} [Fintype Q] [Fintype L]

/-- the conditions `Pc1.OK` with bounds `β` of the parts that depend on the field; the numbers `p.β` are not used. -/
structure OK1 {S : Sys Q} (p : Pc1 S L) (β : Finset S.I → (L → ℝ) → ℝ) (d : Q → Q → ℕ) (cb : L → Q) : Prop where
  ne : p.sp.Nonempty
  graph : ∃ G : Finset (Q × Q), (∀ q ∈ p.sp, ∀ q' ∈ p.sp, Relation.ReflTransGen (fun u v => (u, v) ∈ G ∨ (v, u) ∈ G) q q') ∧
    ∑ e ∈ G, d e.1 e.2 ≤ p.len ∧ G.card ≤ p.sp.card
  β_nonneg : ∀ T y, 0 ≤ β T y
  β_meas : ∀ T, Measurable (β T)
  a_nonneg : 0 ≤ p.a
  θ_nonneg : ∀ u, 0 ≤ p.θ u
  g_nonneg : ∀ y, 0 ≤ p.g y
  f_reads : ∀ T y, S.Reads T (p.f T y)
  f_local : ∀ T ω, ReadsL (labs cb p.sp) fun y => p.f T y ω
  f_meas : ∀ T ω, Measurable fun y => p.f T y ω
  f_le : ∀ T y ω, ‖p.f T y ω‖ ≤ β T y
  g_meas : Measurable p.g
  g_bdd : ∃ B : ℝ, ∀ y, p.g y ≤ B
  weight : ∃ q ∈ p.sp, ∀ y, ∑ T, S.wt q T * β T y ≤ p.g y
  g_le : ∀ y, p.g y ≤ p.a * Real.exp (∑ u ∈ labs cb p.sp, p.θ u * y u ^ 2)

/-- a piece with bounds `β T * g y`. -/
theorem ok1_of {S : Sys Q} {p : Pc1 S L} {d : Q → Q → ℕ} {cb : L → Q} (h : p.OK d cb) : OK1 p (fun T y => p.β T * p.g y) d cb where
  ne := h.ne
  graph := h.graph
  β_nonneg := fun T y => mul_nonneg (h.β_nonneg T) (h.g_nonneg y)
  β_meas := fun T => h.g_meas.const_mul _
  a_nonneg := h.a_nonneg
  θ_nonneg := h.θ_nonneg
  g_nonneg := h.g_nonneg
  f_reads := h.f_reads
  f_local := h.f_local
  f_meas := h.f_meas
  f_le := h.f_le
  g_meas := h.g_meas
  g_bdd := h.g_bdd
  weight := by
    obtain ⟨q, hq, hw⟩ := h.weight
    refine ⟨q, hq, fun y => ?_⟩
    have e : ∑ T, S.wt q T * (p.β T * p.g y) = (∑ T, S.wt q T * p.β T) * p.g y := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun T _ => by ring
    rw [e]; exact mul_le_of_le_one_left (h.g_nonneg y) hw
  g_le := h.g_le

theorem toPD_ok {S : Sys Q} {P : Type} [Fintype P] {n₀ : ℕ} {p : P → Pc1 S L} {β : P → Finset S.I → (L → ℝ) → ℝ} {d : Q → Q → ℕ} {cb : L → Q} (hp : ∀ i, OK1 (p i) (β i) d cb)
    {C : Matrix L L ℝ} {c₁ c₂ K ν : ℝ} (hc : CovClass d cb C c₁ c₂ K ν) (h1 : 0 < c₁) (h2 : 0 < c₂) {κ : ℝ} (hκ : 0 ≤ κ) (hκ1 : 4 * κ * c₂ ≤ 3 / 4)
    (hn₀ : ∀ q, (univ.filter fun u => cb u = q).card ≤ n₀) (hθ : ∀ u, ∑ i, (p i).θ u ≤ κ) (o : P) {κ₀ γ ε : ℝ}
    (hs : ∀ q, ∑ i ∈ univ.filter (fun i => i ≠ o ∧ q ∈ (p i).sp), (p i).a * 2 ^ (n₀ * (p i).sp.card) *
      Real.exp (κ₀ * ((p i).sp.card : ℝ) + 2 * γ * ((p i).len : ℝ)) ≤ ε) : OKY (toPD n₀ p) β d cb C o 1 κ₀ γ ε where
  ne := fun i => (hp i).ne
  graph := fun i => (hp i).graph
  β_nonneg := fun i => (hp i).β_nonneg
  β_meas := fun i => (hp i).β_meas
  a_nonneg := fun i => mul_nonneg (hp i).a_nonneg (by positivity)
  g_nonneg := fun i => (hp i).g_nonneg
  f_reads := fun i => (hp i).f_reads
  f_local := fun i => (hp i).f_local
  f_meas := fun i => (hp i).f_meas
  f_le := fun i => (hp i).f_le
  g_meas := fun i => (hp i).g_meas
  g_bdd := fun i => (hp i).g_bdd
  weight := fun i => (hp i).weight
  mass := fun b => mass_prod hc h1 h2 hκ hκ1 hn₀ (fun i => (p i).sp) (fun i => (p i).g) (fun i => (p i).a) (fun i => (p i).θ)
    (fun i => (hp i).g_nonneg) (fun i => (hp i).a_nonneg) (fun i => (hp i).θ_nonneg) (fun i => (hp i).g_le) hθ b
  sums := hs

/-- one set of cubes; the switch acts on the small fields only -/
theorem pc_set (s : Sys Q) (W : ℝ) (hW : 1 ≤ W) (d : Q → Q → ℕ) (cb : L → Q) (A : Finset Q) (hA : A.Nonempty) (len : ℕ) {r B m vb N : ℝ}
    (hr : 0 < r) (hB : 0 ≤ B) (hm : 0 ≤ m) (hWm : W * m ≤ B) (hvb : 0 ≤ vb)
    (V : Finset s.I → (L → ℝ) → s.Om → ℂ) (v : Finset s.I → (L → ℝ) → ℝ) (hVr : ∀ T y, s.Reads T (V T y))
    (hVl : ∀ T ω, ReadsL (labs cb A) fun y => V T y ω) (hVm : ∀ T ω, Measurable fun y => V T y ω) (hv0 : ∀ T y, 0 ≤ v T y) (hvm : ∀ T, Measurable (v T))
    (hVv : ∀ T y ω, (∀ u ∈ labs cb A, |y u| ≤ B) → ‖V T y ω‖ ≤ v T y)
    (hw : ∃ q ∈ A, ∀ y : L → ℝ, (∀ u ∈ labs cb A, |y u| ≤ B) → ∑ T, s.wt q T * v T y ≤ vb * ∑ u ∈ labs cb A, |y u|)
    (hN : ((labs cb A).card : ℝ) ≤ N) (hx1 : 2 * vb * (N * B) ≤ 1)
    (hG : ∃ G : Finset (Q × Q), (∀ q ∈ A, ∀ q' ∈ A, Relation.ReflTransGen (fun u v => (u, v) ∈ G ∨ (v, u) ∈ G) q q') ∧
      ∑ e ∈ G, d e.1 e.2 ≤ len ∧ G.card ≤ A.card) :
    ∃ (p : Pc1 (xs s W hW) L) (βY : Finset (xs s W hW).I → (L → ℝ) → ℝ), OK1 p βY d cb ∧ p.sp = A ∧ p.len = len ∧
      (∀ y ω', p.F y ω' = if bx r (labs cb A) B y ∧ (bx r (labs cb A) m y → sgx s W hW ω' = true) then
        Complex.exp (-∑ T, V T (fun u => r * y u) (prx s W hW ω')) - 1 else 0) ∧
      p.a = 12 * (vb * (N * B)) ∧ p.θ = fun _ => 0 := by
  have hW0 : 0 < W := by linarith
  obtain ⟨q, hqA, hw⟩ := hw
  have hN0 : 0 ≤ N := (Nat.cast_nonneg _).trans hN
  set D : Finset L := labs cb A with hD
  set φ : (L → ℝ) → ℝ := fun y => if bx r D B y then ∑ u ∈ D, |r * y u| else 0 with hφ
  have hφ0 : ∀ y, 0 ≤ φ y := fun y => by
    simp only [hφ]; split_ifs <;> [exact Finset.sum_nonneg fun _ _ => abs_nonneg _; exact le_rfl]
  have hφm : Measurable φ := Measurable.ite (bx_meas r _ B) (by fun_prop) measurable_const
  have hsc : ∀ {y y' : L → ℝ}, (∀ u ∈ D, y u = y' u) → ∀ u ∈ D, r * y u = r * y' u := fun h u hu => by rw [h u hu]
  have hφB : ∀ y, φ y ≤ N * B := fun y => by
    simp only [hφ]; split_ifs with hb
    · refine (Finset.sum_le_card_nsmul _ _ B hb).trans ?_
      rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hN hB
    · positivity
  have hφs : ∀ y, bx r D m y → φ y ≤ N * m := fun y hs => by
    simp only [hφ]; split_ifs with hb
    · refine (Finset.sum_le_card_nsmul _ _ m hs).trans ?_
      rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hN hm
    · positivity
  set v' : Finset s.I → (L → ℝ) → ℝ := fun T y => if bx r D B y then v T (fun u => r * y u) else 0 with hv'
  have hv's : ∀ y, ∑ T, s.wt q T * v' T y ≤ vb * φ y := fun y => by
    simp only [hv', hφ]; split_ifs with hb
    · exact hw (fun u => r * y u) hb
    · simp
  obtain ⟨e, β, hβ0, hβm, hβ1, her, hem, hel, hes, hec⟩ := exp_parts s q (Y := L → ℝ)
    (fun T y ω => if bx r D B y then -V T (fun u => r * y u) ω else 0) v' (fun T y => by simp only [hv']; split_ifs <;> [exact hv0 _ _; exact le_rfl])
    (fun T => Measurable.ite (bx_meas r _ B) ((hvm T).comp (by fun_prop)) measurable_const) (fun T y ω => by
      simp only [hv']; split_ifs with hb
      · rw [norm_neg]; exact hVv T _ ω hb
      · simp)
    (fun T y ω ω' hω => by dsimp only; rw [hVr T _ ω ω' hω])
    (fun T ω => Measurable.ite (bx_meas r _ B) ((hVm T ω).comp (by fun_prop)).neg measurable_const)
  set G : (L → ℝ) → ℝ := fun y => Real.exp (2 * vb * φ y) - 1 with hGd
  have hx0 : ∀ y, 0 ≤ 2 * vb * φ y := fun y => mul_nonneg (by positivity) (hφ0 y)
  have hG0 : ∀ y, 0 ≤ G y := fun y => by simp only [hGd]; linarith [Real.one_le_exp (hx0 y)]
  have hG3 : ∀ y, G y ≤ 3 * (2 * vb * φ y) := fun y => by
    have h1 : 2 * vb * φ y ≤ 1 := (mul_le_mul_of_nonneg_left (hφB y) (by positivity)).trans hx1
    have h2 : Real.exp (2 * vb * φ y) ≤ 3 := (Real.exp_le_exp.2 h1).trans (by linarith [Real.exp_one_lt_d9])
    refine (exp_sub_one_le_mul _).trans ?_
    rw [mul_comm]; exact mul_le_mul_of_nonneg_right h2 (hx0 y)
  have hβG : ∀ y, ∑ T, s.wt q T * β T y ≤ G y := fun y => by
    refine (hβ1 y).trans (sub_le_sub_right (Real.exp_le_exp.2 ((hv's y).trans ?_)) 1)
    have := mul_nonneg hvb (hφ0 y)
    linarith
  set K : (L → ℝ) → ℝ := fun y => 2 * if bx r D m y then W * G y else G y with hK
  have hK0 : ∀ y, 0 ≤ K y := fun y => by
    simp only [hK]; split_ifs
    · exact mul_nonneg (by norm_num) (mul_nonneg hW0.le (hG0 y))
    · exact mul_nonneg (by norm_num) (hG0 y)
  have hGm : Measurable G := by simp only [hGd]; fun_prop
  have hKm : Measurable K := (Measurable.ite (bx_meas r _ m) (hGm.const_mul W) hGm).const_mul 2
  have hKB : ∀ y, K y ≤ 12 * (vb * (N * B)) := fun y => by
    simp only [hK]; split_ifs with hs
    · have h1 := (hG3 y).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hφs y hs) (show 0 ≤ 2 * vb by positivity)) (by norm_num))
      have h2 := mul_le_mul_of_nonneg_left h1 hW0.le
      have h3 : W * (3 * (2 * vb * (N * m))) = 6 * vb * N * (W * m) := by ring
      have h4 : 6 * vb * N * (W * m) ≤ 6 * vb * N * B := mul_le_mul_of_nonneg_left hWm (by positivity)
      linarith
    · have h1 := (hG3 y).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hφB y) (show 0 ≤ 2 * vb by positivity)) (by norm_num))
      linarith
  have hGs : ∀ y ω, ∑ T, e T y ω = if bx r D B y then Complex.exp (-∑ T, V T (fun u => r * y u) ω) - 1 else 0 := fun y ω => by
    rw [hes]
    split_ifs with hb
    · rw [Finset.sum_neg_distrib]
    · simp
  set fu : (L → ℝ) → Finset s.I → s.Om → ℂ := fun y T ω => if bx r D m y then 0 else e T y ω with hfu
  set fb : (L → ℝ) → Finset s.I → s.Om → ℂ := fun y T ω => if bx r D m y then e T y ω else 0 with hfb
  set bu : (L → ℝ) → Finset s.I → ℝ := fun y T => if bx r D m y then 0 else β T y with hbu
  set bb : (L → ℝ) → Finset s.I → ℝ := fun y T => if bx r D m y then β T y else 0 with hbb
  have hbu0 : ∀ y T, 0 ≤ bu y T := fun y T => by simp only [hbu]; split_ifs <;> [exact le_rfl; exact hβ0 _ _]
  have hbb0 : ∀ y T, 0 ≤ bb y T := fun y T => by simp only [hbb]; split_ifs <;> [exact hβ0 _ _; exact le_rfl]
  have hle : ∀ y T ω', ‖lf s W hW (fu y) (fb y) T ω'‖ ≤ lb s W hW (bu y) (bb y) T := fun y T ω' => by
    have h1 := lf_le s W hW (fu := fu y) (fb := fb y) (bu := bu y) (bb := bb y) (g := 1) (fun T ω => ?_) (fun T ω => ?_) T ω'
    · rwa [mul_one] at h1
    · simp only [hfu, hbu]; split_ifs
      · simp
      · rw [mul_one]; exact hel T y ω
    · simp only [hfb, hbb]; split_ifs
      · rw [mul_one]; exact hel T y ω
      · simp
  refine ⟨⟨A, len, fun T y => lf s W hW (fu y) (fb y) T, fun _ => 0, K, 12 * (vb * (N * B)), fun _ => 0⟩, fun T y => lb s W hW (bu y) (bb y) T, ?_, rfl, rfl, fun y ω' => ?_, rfl, rfl⟩
  · refine ⟨hA, hG, fun T y => ?_, fun T => ?_, by positivity, fun _ => le_rfl, hK0, fun T y => ?_, fun T ω' y y' h => ?_, fun T ω' => ?_, fun T y ω' => hle y T ω', hKm,
      ⟨_, hKB⟩, ⟨q, hqA, fun y => ?_⟩, fun y => ?_⟩
    · show 0 ≤ lb s W hW (bu y) (bb y) T
      unfold lb; split_ifs
      · exact hbb0 _ _
      · exact hbu0 _ _
    · show Measurable fun y => lb s W hW (bu y) (bb y) T
      unfold lb
      split_ifs
      · exact Measurable.ite (bx_meas r _ m) (hβm _) measurable_const
      · exact Measurable.ite (bx_meas r _ m) measurable_const (hβm _)
    · refine lf_reads s W hW (fun T ω ω' hω => ?_) (fun T ω ω' hω => ?_) T
      · simp only [hfu]; rw [her T y ω ω' hω]
      · simp only [hfb]; rw [her T y ω ω' hω]
    · have h' : ∀ v ∈ D, y v = y' v := h
      have e2 : ∀ T ω, e T y ω = e T y' ω := fun T ω => by
        refine hec ω y y' (fun T => ?_) T
        simp only [bx_congr h']
        rw [show V T (fun u => r * y u) ω = V T (fun u => r * y' u) ω from hVl T ω _ _ (hsc h')]
      have e3 : fu y = fu y' := by funext T ω; simp only [hfu, bx_congr h', e2]
      have e4 : fb y = fb y' := by funext T ω; simp only [hfb, bx_congr h', e2]
      show lf s W hW (fu y) (fb y) T ω' = lf s W hW (fu y') (fb y') T ω'
      rw [e3, e4]
    · show Measurable fun y => lf s W hW (fu y) (fb y) T ω'
      unfold lf
      split_ifs
      · exact Measurable.ite (bx_meas r _ m) (hem _ _) measurable_const
      · exact measurable_const
      · exact Measurable.ite (bx_meas r _ m) measurable_const (hem _ _)
    · show ∑ T, (xs s W hW).wt q T * lb s W hW (bu y) (bb y) T ≤ K y
      rw [lb_wt]
      simp only [hbu, hbb, hK]
      split_ifs with hs
      · have h1 := mul_le_mul_of_nonneg_left (hβG y) hW0.le
        have h2 := mul_nonneg hW0.le (hG0 y)
        simp only [mul_zero, Finset.sum_const_zero, zero_add]
        linarith
      · have h1 := hβG y
        have h2 := hG0 y
        simp only [mul_zero, Finset.sum_const_zero, add_zero]
        linarith
    · show K y ≤ 12 * (vb * (N * B)) * Real.exp (∑ v ∈ D, 0 * y v ^ 2)
      simp only [zero_mul, Finset.sum_const_zero, Real.exp_zero, mul_one]
      exact hKB y
  · show ∑ T, lf s W hW (fu y) (fb y) T ω' = _
    rw [lf_sum]
    simp only [hfu, hfb]
    have hz : ∑ T : Finset s.I, (0 : ℂ) = 0 := Finset.sum_const_zero
    by_cases hb : bx r D B y <;> by_cases hs : bx r D m y <;> by_cases h1 : sgx s W hW ω' = true <;> simp [hb, hs, h1, hGs]

end

end StY
end PaperLean

/-! Part C: the data as `SDat`; at one value of the parameters the conditions of `StepIntegralW` hold -/

open Finset MeasureTheory Matrix
open scoped BigOperators Classical

namespace PaperLean
namespace StY

open StepP

noncomputable section

variable {Q L : Type} [Fintype Q] [Fintype L]

/-- the same integrand as `SDat` (the bounds of the parts of the vertices are not used). -/
def toW {s : Sys Q} (x : SDatY s L) : SDat s L where
  H := x.H
  H1 := x.H1
  h1 := x.h1
  V := x.V
  v := fun _ _ => 0
  vb := x.vb
  len := x.len
  X := x.X
  xb := x.xb

/-- the data at one value `ω` of the parameters: everything is one part, the part of `∅`. -/
def frz {s : Sys Q} (x : SDatY s L) (ω : s.Om) : SDat s L where
  H := x.H
  H1 := fun T u u' _ => if T = ∅ then ∑ T', x.H1 T' u u' ω else 0
  h1 := fun T u u' => if T = ∅ then ∑ T', x.h1 T' u u' else 0
  V := fun A T y _ => if T = ∅ then ∑ T', x.V A T' y ω else 0
  v := fun A T => if T = ∅ then x.vb A else 0
  vb := x.vb
  len := x.len
  X := fun q T y _ => if T = ∅ then ∑ T', x.X q T' y ω else 0
  xb := fun q T => if T = ∅ then ∑ T', x.xb q T' else 0

theorem sum_empty_part {s : Sys Q} (q : Q) (a : ℝ) : ∑ T : Finset s.I, s.wt q T * (if T = ∅ then a else 0) = a := by
  simp [s.wt_empty]

theorem frz_ok {s : Sys Q} {x : SDatY s L} {d : Q → Q → ℕ} {cb : L → Q} {cH CH ν₀ γ κ₁ P₀ P ε : ℝ} (hx : x.OK d cb cH CH ν₀ γ κ₁ P₀ P ε) (ω : s.Om) :
    (frz x ω).OK d cb cH CH ν₀ γ κ₁ P₀ P ε := by
  have h10 : ∀ T u u', 0 ≤ x.h1 T u u' := fun T u u' => (norm_nonneg _).trans (hx.base.H1_le T u u' ω)
  have hle : ∀ (q : Q) (a : Finset s.I → ℝ), (∀ T, 0 ≤ a T) → ∑ T, a T ≤ ∑ T, s.wt q T * a T := fun q a ha =>
    Finset.sum_le_sum fun T _ => le_mul_of_one_le_left (ha T) (s.one_le q T)
  refine ⟨hx.base.symm, hx.base.floor, hx.base.ceil, hx.base.decay, fun T u u' ω₁ ω₂ _ => rfl, fun T u u' ω' => ?_, fun u u' => ?_, fun A T y ω₁ ω₂ _ => rfl,
    fun A T ω' y y' h => ?_, fun A T ω' => ?_, fun A T => ?_, fun A T y ω' h => ?_, fun A hA => ?_, hx.net.graph, hx.net.V_sum, fun q T y ω₁ ω₂ _ => rfl,
    fun q T ω' y y' h => ?_, fun q T ω' => ?_, fun q T y ω' h => ?_, fun q T y ω' h => ?_, fun q T => ?_, fun q T y ω' => ?_, fun q => ?_⟩
  · dsimp only [frz]; split_ifs
    · exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun T' _ => hx.base.H1_le T' u u' ω)
    · simp
  · dsimp only [frz]
    rw [sum_empty_part]
    exact (hle (cb u) _ fun T => h10 T u u').trans (hx.base.h1_sum u u')
  · dsimp only [frz]; split_ifs
    · exact Finset.sum_congr rfl fun T' _ => hx.V_local A T' ω y y' h
    · rfl
  · dsimp only [frz]; split_ifs
    · exact Finset.measurable_fun_sum _ fun T' _ => hx.V_meas A T' ω
    · exact measurable_const
  · dsimp only [frz]; split_ifs
    · exact hx.net.vb_nonneg A
    · exact le_rfl
  · dsimp only [frz]; split_ifs
    · rcases A.eq_empty_or_nonempty with rfl | hA
      · simp only [hx.V_empty, Finset.sum_const_zero, norm_zero]
        exact mul_nonneg (hx.net.vb_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
      · obtain ⟨q, -, hq⟩ := hx.V_weight A hA
        exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun T' _ => hx.V_le A T' y ω h).trans ((hle q _ fun T => hx.v_nonneg A T y).trans (hq y h)))
    · simp
  · obtain ⟨q, hq, -⟩ := hx.V_weight A hA
    refine ⟨q, hq, ?_⟩
    dsimp only [frz]
    rw [sum_empty_part]
  · dsimp only [frz]; split_ifs
    · exact Finset.sum_congr rfl fun T' _ => hx.base.X_local q T' ω y y' h
    · rfl
  · dsimp only [frz]; split_ifs
    · exact Finset.measurable_fun_sum _ fun T' _ => hx.base.X_meas q T' ω
    · exact measurable_const
  · dsimp only [frz]; split_ifs
    · simp [hx.base.X_one q _ y ω h]
    · rfl
  · dsimp only [frz]; split_ifs
    · exact Finset.sum_eq_zero fun T' _ => hx.base.X_zero q T' y ω h
    · rfl
  · dsimp only [frz]; split_ifs
    · exact Finset.sum_nonneg fun T' _ => hx.base.xb_nonneg q T'
    · exact le_rfl
  · dsimp only [frz]; split_ifs
    · exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun T' _ => hx.base.X_le q T' y ω)
    · simp
  · dsimp only [frz]
    rw [sum_empty_part]
    exact (hle q _ fun T => hx.base.xb_nonneg q T).trans (hx.base.X_weight q)

theorem frz_wgt {s : Sys Q} (x : SDatY s L) (ω ω' : s.Om) (t : ℝ) (y : L → ℝ) : (frz x ω).wgt t y ω' = (toW x).wgt t y ω := by
  unfold SDat.wgt SDat.act frz toW
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem frz_Z {s : Sys Q} (x : SDatY s L) (ω ω' : s.Om) (t : ℝ) : (frz x ω).Z t ω' = (toW x).Z t ω := by
  unfold SDat.Z; simp only [frz_wgt x ω]

theorem frz_sq {s : Sys Q} (x : SDatY s L) (cb : L → Q) (ω ω' : s.Om) (q : Q) (t : ℝ) : (frz x ω).sq cb q t ω' = (toW x).sq cb q t ω := by
  unfold SDat.sq; simp only [frz_wgt x ω, frz_Z x ω]

theorem frz_dens {s : Sys Q} (x : SDatY s L) (cb : L → Q) (ω ω' : s.Om) (q : Q) : (frz x ω).dens cb q ω' = (toW x).dens cb q ω := by
  unfold SDat.dens; simp only [frz_sq x cb ω]

theorem SI_eq {s : Sys Q} (x : SDatY s L) (r : ℝ) (y : L → ℝ) (ω : s.Om) : SI (toW x) r y ω =
    (∏ q, ∑ T, x.X q T (fun u => r * y u) ω) * Complex.exp (-(1 / 2 * ∑ u, ∑ u', (∑ T, x.H1 T u u' ω) * ((r * y u * (r * y u') : ℝ) : ℂ) +
      ∑ A, ∑ T, x.V A T (fun u => r * y u) ω)) := rfl

theorem frz_SI {s : Sys Q} (x : SDatY s L) (ω ω' : s.Om) (r : ℝ) (y : L → ℝ) : SI (frz x ω) r y ω' = SI (toW x) r y ω := by
  unfold SI frz toW
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-! Part D: the family of pieces -/

/-- **the family of pieces.** -/
theorem family {s : Sys Q} [hne : Nonempty s.Om] (x : SDatY s L) {d : Q → Q → ℕ} {cb : L → Q} {cH CH ν₀ γ κ₁ P₀ P ε : ℝ} (hd : Cubes Q d) {n₀ : ℕ}
    (hn₀ : ∀ q, (univ.filter fun u => cb u = q).card ≤ n₀) (hx : x.OK d cb cH CH ν₀ γ κ₁ P₀ P ε) (hγ : 0 < γ) (hκ₁ : 1 ≤ κ₁) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hε2 : 2 * n₀ * ε ≤ 1) (hP0 : 0 < P₀) (hPP : P₀ ≤ P) {κ' : ℝ} (hκ' : 0 < κ') {w : ℝ} (hw : 1 ≤ w) (q₀ : Q) :
    ∃ (p : Pcs Q L → Pc1 (xs s w hw) L) (βY : Pcs Q L → Finset (xs s w hw).I → (L → ℝ) → ℝ), (∀ i, OK1 (p i) (βY i) d cb) ∧ (p none).OK d cb ∧
      ((p none).sp = {q₀} ∧ (p none).len = 0 ∧ (p none).a = κ'⁻¹ ∧ (p none).θ = fun u => if cb u = q₀ then κ' else 0) ∧
      (∀ e : L × L, (p (some (.inl e))).sp = {cb e.1, cb e.2} ∧ (p (some (.inl e))).len = d (cb e.1) (cb e.2) ∧
        (p (some (.inl e))).a = Real.sqrt ε * Real.exp (-(3 * γ) * (d (cb e.1) (cb e.2) : ℝ)) ∧
        (p (some (.inl e))).θ = fun v => Real.sqrt ε * Real.exp (-(3 * γ) * (d (cb e.1) (cb e.2) : ℝ)) * ((if v = e.1 then 1 else 0) + if v = e.2 then 1 else 0)) ∧
      (∀ A : {A : Finset Q // A.Nonempty}, (p (some (.inr (.inl A)))).sp = A.1 ∧ (p (some (.inr (.inl A)))).len = x.len A.1 ∧
        (p (some (.inr (.inl A)))).a = 12 * (x.vb A.1 * (n₀ * (A.1.card : ℝ) * P)) ∧ (p (some (.inr (.inl A)))).θ = fun _ => 0) ∧
      (∀ q : Q, (p (some (.inr (.inr q)))).sp = {q} ∧ (p (some (.inr (.inr q)))).len = 0 ∧
        (p (some (.inr (.inr q)))).a = (1 + w * Real.exp P₀) * Real.exp (-(κ' * (P₀ * w) ^ 2)) ∧
        (p (some (.inr (.inr q)))).θ = fun u => if cb u = q then κ' else 0) ∧
      (∀ y ω', (p none).F y ω' = Fo cb (w ^ 2)⁻¹ P q₀ y) ∧
      (∀ y ω, ∏ i, (1 + (p (some i)).F y (mkx s w hw ω true)) = SI (toW x) (w ^ 2)⁻¹ y ω) ∧
      ∀ y ω, ∏ i, (1 + (p (some i)).F y (mkx s w hw ω false)) = sm cb (w ^ 2)⁻¹ (P₀ / w) y := by
  obtain ⟨ω₀⟩ := hne
  have hw0 : 0 < w := by linarith
  have hP : 0 < P := lt_of_lt_of_le hP0 hPP
  set r : ℝ := (w ^ 2)⁻¹ with hr
  have hr0 : 0 < r := by positivity
  set m : ℝ := P₀ / w with hm
  have hm0 : 0 ≤ m := by positivity
  have hmP0 : m ≤ P₀ := div_le_self hP0.le hw
  have hmr : m / r = P₀ * w := by rw [hm, hr]; field_simp
  have hwr : w * r ^ 2 ≤ 1 := by
    have : w * r ^ 2 = (w ^ 3)⁻¹ := by rw [hr]; field_simp
    rw [this]; exact inv_le_one_of_one_le₀ (one_le_pow₀ hw)
  have hwm : w * m ≤ P := by
    have : w * m = P₀ := by rw [hm]; field_simp
    rw [this]; exact hPP
  have h10 : ∀ T u u', 0 ≤ x.h1 T u u' := fun T u u' => (norm_nonneg _).trans (hx.base.H1_le T u u' ω₀)
  -- the observable
  obtain ⟨po, ho1, ho2, ho3, ho4, ho5, ho6⟩ := pc_obs (xs s w hw) d cb q₀ (κ := κ') (r := r) (B := P) hκ' hr0
  -- the pairs
  have hpair := fun e : L × L => pc_pair s w hw hd cb e.1 e.2 (r := r) (B := P) (σ := Real.sqrt ε * Real.exp (-(3 * γ) * (d (cb e.1) (cb e.2) : ℝ)))
    hr0 hP.le hwr (by positivity) (by
      have h1 : Real.sqrt ε ≤ 1 := Real.sqrt_le_one.2 hε1
      have h2 : Real.exp (-(3 * γ) * (d (cb e.1) (cb e.2) : ℝ)) ≤ 1 := Real.exp_le_one_iff.2 (by
        have : 0 ≤ 3 * γ * (d (cb e.1) (cb e.2) : ℝ) := by positivity
        linarith)
      exact mul_le_one₀ h1 (Real.exp_pos _).le h2)
    (fun T => x.H1 T e.1 e.2) (fun T => x.h1 T e.1 e.2) (fun T => hx.base.H1_reads T e.1 e.2) (fun T => h10 T _ _) (fun T ω => hx.base.H1_le T _ _ ω) (by
      refine (hx.base.h1_sum e.1 e.2).trans (le_of_eq ?_)
      rw [mul_pow, Real.sq_sqrt hε0, sq (Real.exp _), ← Real.exp_add]; congr 2; ring)
  choose pp hp1 hp2 hp3 hp4 hp5 hp6 using hpair
  -- the vertices
  have hvb : ∀ A : Finset Q, A.Nonempty → 0 ≤ x.vb A := fun A _ => hx.net.vb_nonneg A
  have hvb2 : ∀ A : Finset Q, A.Nonempty → P * x.vb A * (A.card : ℝ) ≤ ε := fun A hA => by
    obtain ⟨q, hq⟩ := id hA
    have h1 := Finset.single_le_sum (f := fun A : Finset Q => P * x.vb A * Real.exp (κ₁ * (A.card : ℝ) + 2 * γ * (x.len A : ℝ)))
      (s := univ.filter fun A : Finset Q => q ∈ A) (fun B hB => mul_nonneg (mul_nonneg hP.le (hvb B ⟨q, (Finset.mem_filter.1 hB).2⟩)) (Real.exp_pos _).le)
      (Finset.mem_filter.2 ⟨Finset.mem_univ A, hq⟩)
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hP.le (hvb A hA))) (h1.trans (hx.net.V_sum q))
    have h2 := Real.add_one_le_exp (κ₁ * (A.card : ℝ) + 2 * γ * (x.len A : ℝ))
    have h3 : 0 ≤ 2 * γ * (x.len A : ℝ) := by positivity
    have h4 : (A.card : ℝ) ≤ κ₁ * A.card := le_mul_of_one_le_left (Nat.cast_nonneg _) hκ₁
    linarith
  have hset := fun A : {A : Finset Q // A.Nonempty} => pc_set s w hw d cb A.1 A.2 (x.len A.1) (r := r) (B := P) (m := m) (vb := x.vb A.1) (N := n₀ * (A.1.card : ℝ))
    hr0 hP.le hm0 hwm (hvb A.1 A.2) (x.V A.1) (x.v A.1) (hx.V_reads A.1) (hx.V_local A.1) (hx.V_meas A.1) (hx.v_nonneg A.1) (hx.v_meas A.1) (hx.V_le A.1) (hx.V_weight A.1 A.2)
    (by exact_mod_cast OnP.labs_card cb n₀ hn₀ A.1) (by
      have h1 := hvb2 A.1 A.2
      have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 2 * n₀ by positivity)
      linarith) (hx.net.graph A.1 A.2)
  choose pv βv hv1 hv2 hv3 hv4 hv5 hv6 using hset
  -- the windows
  have hwin := fun q : Q => pc_win s w hw d cb q (κ := κ') (r := r) (B := m) hκ'.le hr0 hm0 (x.X q) (x.xb q) (E := Real.exp P₀) (Real.exp_pos _)
    (hx.base.X_reads q) (hx.base.X_local q) (hx.base.X_meas q) (hx.base.xb_nonneg q) (hx.base.X_le q) (hx.base.X_weight q)
  choose pw hw1 hw2 hw3 hw4 hw5 hw6 using hwin
  have hV0 := hx.V_empty
  refine ⟨fun i => match i with
    | none => po
    | some (.inl e) => pp e
    | some (.inr (.inl A)) => pv A
    | some (.inr (.inr q)) => pw q, fun i => match i with
    | none => fun T y => po.β T * po.g y
    | some (.inl e) => fun T y => (pp e).β T * (pp e).g y
    | some (.inr (.inl A)) => βv A
    | some (.inr (.inr q)) => fun T y => (pw q).β T * (pw q).g y, ?_, ho1, ⟨ho2, ho3, ho5, ho6⟩, fun e => ⟨hp2 e, hp3 e, hp5 e, hp6 e⟩, fun A => ⟨hv2 A, hv3 A, hv5 A, hv6 A⟩,
    fun q => ⟨hw2 q, hw3 q, by rw [← hmr]; exact hw5 q, hw6 q⟩, ho4, fun y ω => ?_, fun y ω => ?_⟩
  · rintro (_ | e | A | q)
    · exact ok1_of ho1
    · exact ok1_of (hp1 e)
    · exact hv1 A
    · exact ok1_of (hw1 q)
  · rw [Fintype.prod_sum_type, Fintype.prod_sum_type]
    simp only [hp4, hv4, hw4, sgx_mkx, prx_mkx, true_and, imp_true_iff, and_true, ite_true]
    by_cases hall : ∀ u, |r * y u| ≤ P
    · have hb : ∀ W : Finset L, bx r W P y := fun W u _ => hall u
      simp only [hb, ite_true, add_sub_cancel]
      rw [SI_eq]
      have e1 : ∏ q, (1 + if bx r (labs cb {q}) m y then 0 else ∑ T, x.X q T (fun u => r * y u) ω - 1) = ∏ q, ∑ T, x.X q T (fun u => r * y u) ω := by
        refine Finset.prod_congr rfl fun q _ => ?_
        split_ifs with hs
        · have : ∀ T, x.X q T (fun u => r * y u) ω = if T = ∅ then 1 else 0 := fun T => hx.base.X_one q T _ ω fun u hu => (hs u hu).trans hmP0
          simp [this]
        · ring
      have e2 : ∏ A : {A : Finset Q // A.Nonempty}, Complex.exp (-∑ T, x.V A.1 T (fun u => r * y u) ω) = Complex.exp (-∑ A, ∑ T, x.V A T (fun u => r * y u) ω) := by
        rw [← Complex.exp_sum]
        congr 1
        rw [Finset.sum_neg_distrib, neg_inj, ← Finset.sum_subtype (univ.filter fun A : Finset Q => A.Nonempty) (by simp)
          (fun A => ∑ T, x.V A T (fun u => r * y u) ω), Finset.sum_filter]
        refine Finset.sum_congr rfl fun A _ => ?_
        split_ifs with hA
        · rfl
        · rw [Finset.not_nonempty_iff_eq_empty.1 hA]; simp [hV0]
      have e3 : ∏ e : L × L, Complex.exp (-(1 / 2 * (∑ T, x.H1 T e.1 e.2 ω) * ((r * y e.1 * (r * y e.2) : ℝ) : ℂ))) =
          Complex.exp (-(1 / 2 * ∑ u, ∑ u', (∑ T, x.H1 T u u' ω) * ((r * y u * (r * y u') : ℝ) : ℂ))) := by
        rw [← Complex.exp_sum, Finset.sum_neg_distrib]
        congr 2
        rw [Finset.mul_sum, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun u' _ => by ring
      rw [e1, e2, e3, neg_add, Complex.exp_add]; ring
    · push Not at hall
      obtain ⟨u, hu⟩ := hall
      have hz : ∀ T, x.X (cb u) T (fun u => r * y u) ω = 0 := fun T => hx.base.X_zero (cb u) T _ ω ⟨u, mem_labs1.2 rfl, hu⟩
      have hnb : ¬ bx r (labs cb {cb u}) m y := fun h => by linarith [h u (mem_labs1.2 rfl), hmP0.trans hPP]
      have e1 : ∏ q, (1 + if bx r (labs cb {q}) m y then 0 else ∑ T, x.X q T (fun u => r * y u) ω - 1) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ (cb u)) ?_
        rw [ite_eq_right hnb]; simp [hz]
      have e2 : ∏ q, ∑ T, x.X q T (fun u => r * y u) ω = 0 := Finset.prod_eq_zero (Finset.mem_univ (cb u)) (by simp [hz])
      rw [SI_eq]
      rw [e1, e2]; ring
  · rw [Fintype.prod_sum_type, Fintype.prod_sum_type]
    simp only [hp4, hv4, hw4, sgx_mkx, prx_mkx, false_and, Bool.false_eq_true, ite_false, add_zero, Finset.prod_const_one, one_mul, zero_sub]
    unfold sm
    have e1 : ∏ q, (1 + if bx r (labs cb {q}) m y then 0 else (-1 : ℂ)) = ∏ q, if bx r (labs cb {q}) m y then 1 else 0 := by
      refine Finset.prod_congr rfl fun q _ => ?_
      split_ifs <;> ring
    rw [e1]
    by_cases hall : ∀ u, |r * y u| ≤ m
    · have hb : ∀ W : Finset L, bx r W m y := fun W u _ => hall u
      simp [hb]
    · push Not at hall
      obtain ⟨u, hu⟩ := hall
      have hnb : ¬ bx r (labs cb {cb u}) m y := fun h => by linarith [h u (mem_labs1.2 rfl)]
      have : ∏ q, (if bx r (labs cb {q}) m y then (1 : ℂ) else 0) = 0 := Finset.prod_eq_zero (Finset.mem_univ (cb u)) (by rw [ite_eq_right hnb])
      rw [this, mul_zero]


/-! Part E: the bound at a fixed mass -/

/-- the conclusion of the one-point theorem for fixed constants (`η = 1`), parts with bounds that depend on the field. -/
def OPatY (c₁ c₂ K ν A γ : ℝ) (n₀ : ℕ) (κ₀ ε₀ C₀ : ℝ) : Prop :=
    ∀ (Q L : Type) [Fintype Q] [Fintype L] (d : Q → Q → ℕ) (cb : L → Q) (C : Matrix L L ℝ), Cubes Q d →
      (∀ q, (univ.filter fun u => cb u = q).card ≤ n₀ ∧ ∃ u, cb u = q) → CovClass d cb C c₁ c₂ K ν →
      ∀ s : Sys Q, s.Lip d A γ → ∀ (P : Type) [Fintype P] (x : PData s L P) (β : P → Finset s.I → (L → ℝ) → ℝ) (o : P) (ε : ℝ), 0 ≤ ε → ε ≤ ε₀ → OKY x β d cb C o 1 κ₀ γ ε →
        (∀ ω, x.Z C o ω ≠ 0) ∧ ∀ q₀ ∈ x.sp o,
          s.NB q₀ (x.Ex C o) (C₀ * x.a o * Real.exp (κ₀ * ((x.sp o).card : ℝ) + 2 * γ * (x.len o : ℝ))) ∧
          s.NB q₀ (fun ω => x.Ex C o ω - gE C fun y => x.F o y ω) (C₀ * ε * x.a o * Real.exp (κ₀ * ((x.sp o).card : ℝ) + 2 * γ * (x.len o : ℝ)))

/-- the conditions `PData.OK` are a special case. -/
theorem okY_of {s : Sys Q} {P : Type} [Fintype P] {x : PData s L P} {d : Q → Q → ℕ} {cb : L → Q} {C : Matrix L L ℝ} {o : P} {η κ₀ γ ε : ℝ} (h : x.OK d cb C o η κ₀ γ ε) :
    OKY x (fun p T y => x.β p T * x.g p y) d cb C o η κ₀ γ ε where
  ne := h.ne
  graph := h.graph
  β_nonneg := fun p T y => mul_nonneg (h.β_nonneg p T) (h.g_nonneg p y)
  β_meas := fun p T => (h.g_meas p).const_mul _
  a_nonneg := h.a_nonneg
  g_nonneg := h.g_nonneg
  f_reads := h.f_reads
  f_local := h.f_local
  f_meas := h.f_meas
  f_le := h.f_le
  g_meas := h.g_meas
  g_bdd := h.g_bdd
  weight := fun p => by
    obtain ⟨q, hq, hw⟩ := h.weight p
    refine ⟨q, hq, fun y => ?_⟩
    have e : ∑ T, s.wt q T * (x.β p T * x.g p y) = (∑ T, s.wt q T * x.β p T) * x.g p y := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun T _ => by ring
    rw [e]; exact mul_le_of_le_one_left (h.g_nonneg p y) hw
  mass := h.mass
  sums := h.sums

theorem opat_of {c₁ c₂ K ν A γ : ℝ} {n₀ : ℕ} {κ₀ ε₀ C₀ : ℝ} (h : OPatY c₁ c₂ K ν A γ n₀ κ₀ ε₀ C₀) : OPat c₁ c₂ K ν A γ n₀ κ₀ ε₀ C₀ :=
  fun Q L _ _ d cb C hd hn hc s hs P _ x o ε h0 h1 hx => h Q L d cb C hd hn hc s hs P x _ o ε h0 h1 (okY_of hx)

theorem Fo_SI {s : Sys Q} (x : SDatY s L) {d : Q → Q → ℕ} {cb : L → Q} {cH CH ν₀ γ κ₁ P₀ P ε : ℝ} (hx : x.OK d cb cH CH ν₀ γ κ₁ P₀ P ε) (r : ℝ) (q₀ : Q) (y : L → ℝ)
    (ω : s.Om) : Fo cb r P q₀ y * SI (toW x) r y ω = Sq cb q₀ y * SI (toW x) r y ω := by
  have h := StepP.Fo_SI (frz x ω) (frz_ok hx ω) r q₀ y ω
  rwa [frz_SI] at h

set_option maxHeartbeats 1600000 in
theorem bound_t {s : Sys Q} [Nonempty s.Om] (x : SDatY s L) {d : Q → Q → ℕ} {cb : L → Q} {cH CH ν₀ ν₁ γ A₀ κ₀ e1 C1 P₀ P ε : ℝ} (hd : Cubes Q d) {n₀ : ℕ}
    (hn₀ : ∀ q, (univ.filter fun u => cb u = q).card ≤ n₀ ∧ ∃ u, cb u = q) (hs : s.Lip d A₀ γ) (hcH : 0 < cH) (hcH1 : cH ≤ 1) (hCH : 1 ≤ CH) (hγ : 0 < γ)
    (hcov : ∀ t : ℝ, 0 ≤ t → CovClass d cb (Ct x.H t) CH⁻¹ cH⁻¹ (2 / cH) ν₁) (hOPY : OPatY CH⁻¹ cH⁻¹ (2 / cH) ν₁ A₀ γ n₀ κ₀ e1 C1) (hκ₀ : 0 < κ₀) (he1 : 0 < e1)
    (hC1 : 0 < C1) (hx : x.OK d cb cH CH ν₀ γ (κ₀ + n₀ + 1) P₀ P ε) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hε2 : 2 * n₀ * ε ≤ 1) (hε3 : 12 * n₀ * ε ≤ e1 / 3)
    (hε4 : Real.sqrt ε * (2 * (n₀ * TrP.Ssh (3 * γ))) ≤ cH / 16)
    (hε5 : Real.sqrt ε * (2 * (n₀ * (2 ^ (n₀ * 2) * Real.exp (κ₀ * 2) * (n₀ * TrP.Ssh γ)))) ≤ e1 / 3)
    (hP1 : 1 ≤ P₀) (hP2 : 2 / (cH / 16) ≤ P₀) (hP3 : 4 / (cH / 16 * P₀) * (2 ^ n₀ * Real.exp κ₀) ≤ e1 / 3) (hPP : P₀ ≤ P)
    {t : ℝ} (ht : 0 ≤ t) {w : ℝ} (hw : 1 ≤ w) (hwt : w ^ 4 = 1 + t) :
    (∀ ω, gE (Ct x.H t) (fun y => SI (toW x) (w ^ 2)⁻¹ y ω) ≠ 0) ∧ ∀ q₀, s.NB q₀ (fun ω => gE (Ct x.H t) (fun y => Sq cb q₀ y * SI (toW x) (w ^ 2)⁻¹ y ω) /
      gE (Ct x.H t) (fun y => SI (toW x) (w ^ 2)⁻¹ y ω) - ((labs cb {q₀}).card : ℂ)) (K5 cH CH κ₀ e1 C1 n₀ / w) := by
  have hOP := opat_of hOPY
  have hxf : ∀ ω, (frz x ω).OK d cb cH CH ν₀ γ (κ₀ + n₀ + 1) P₀ P ε := frz_ok hx
  have hn₀' := fun q => (hn₀ q).1
  have hw0 : 0 < w := by linarith
  have hP0 : 0 < P₀ := by linarith
  have hP00 : 0 < P := lt_of_lt_of_le hP0 hPP
  set κ' : ℝ := cH / 16 with hκ'
  have hκ'0 : 0 < κ' := by positivity
  have hc := hcov t ht
  set C := Ct x.H t with hC
  set r : ℝ := (w ^ 2)⁻¹ with hr
  have hr0 : 0 < r := by positivity
  have hκc : 4 * (3 * κ') * cH⁻¹ ≤ 3 / 4 := le_of_eq (by rw [hκ']; field_simp; norm_num)
  have hwin := s_win hκ'0 hP1 hP2 hw
  have hexw : Real.exp (-(κ' * (P₀ * w) ^ 2)) * w ≤ 4 / (κ' * P₀) := by
    refine le_trans ?_ hwin
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    nlinarith [Real.one_le_exp hP0.le]
  have hex : Real.exp (-(κ' * (P₀ * w) ^ 2)) ≤ 4 / (κ' * P₀) / w := by rw [le_div_iff₀ hw0]; exact hexw
  -- the result for one cube
  have main : ∀ q₀, (∀ ω, gE C (fun y => SI (toW x) r y ω) ≠ 0) ∧ s.NB q₀ (fun ω => gE C (fun y => Sq cb q₀ y * SI (toW x) r y ω) / gE C (fun y => SI (toW x) r y ω) -
      ((labs cb {q₀}).card : ℂ)) (K5 cH CH κ₀ e1 C1 n₀ / w) := by
    intro q₀
    obtain ⟨p, βY, hp, hpn, ⟨o1, o2, o3, o4⟩, hpe, hpA, hpq, hF, hT, hFa⟩ := family x hd hn₀' hx hγ (by linarith [Nat.cast_nonneg (α := ℝ) n₀]) hε0 hε1 hε2 hP0 hPP hκ'0 hw q₀
    -- first application
    have hth : ∀ u, ∑ i, (p i).θ u ≤ 3 * κ' := fun u => by
      rw [Fintype.sum_option, Fintype.sum_sum_type, Fintype.sum_sum_type]
      have a1 : (p none).θ u ≤ κ' := by rw [o4]; dsimp only; split_ifs <;> linarith
      have a2 : ∑ e : L × L, (p (some (.inl e))).θ u ≤ κ' := by
        refine le_trans (le_of_eq (Finset.sum_congr rfl fun e _ => ?_)) ((th_pair hd hn₀' (ε := ε) hγ u).trans hε4)
        rw [(hpe e).2.2.2]; rfl
      have a3 : ∑ A : {A : Finset Q // A.Nonempty}, (p (some (.inr (.inl A)))).θ u = 0 := Finset.sum_eq_zero fun A _ => by rw [(hpA A).2.2.2]
      have a4 : ∑ q : Q, (p (some (.inr (.inr q)))).θ u = κ' := by
        rw [Finset.sum_congr rfl fun q _ => by rw [(hpq q).2.2.2]]; simp
      rw [a3, a4]; linarith
    have hsum : ∀ q, ∑ i ∈ univ.filter (fun i => i ≠ none ∧ q ∈ (p i).sp), (p i).a * 2 ^ (n₀ * (p i).sp.card) *
        Real.exp (κ₀ * ((p i).sp.card : ℝ) + 2 * γ * ((p i).len : ℝ)) ≤ e1 := fun q => by
      rw [Finset.sum_filter, Fintype.sum_option, Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp only [ne_eq, not_true_eq_false, false_and, ite_false, reduceCtorEq, not_false_eq_true, true_and, zero_add]
      have a2 : ∑ e : L × L, (if q ∈ (p (some (.inl e))).sp then (p (some (.inl e))).a * 2 ^ (n₀ * (p (some (.inl e))).sp.card) *
          Real.exp (κ₀ * ((p (some (.inl e))).sp.card : ℝ) + 2 * γ * ((p (some (.inl e))).len : ℝ)) else 0) ≤ e1 / 3 := by
        refine le_trans (le_of_eq (Finset.sum_congr rfl fun e _ => ?_)) ((s_pair hd hn₀' (ε := ε) hγ hκ₀.le q).trans hε5)
        rw [(hpe e).1, (hpe e).2.1, (hpe e).2.2.1]; rfl
      have a3 : ∑ A : {A : Finset Q // A.Nonempty}, (if q ∈ (p (some (.inr (.inl A)))).sp then (p (some (.inr (.inl A)))).a *
          2 ^ (n₀ * (p (some (.inr (.inl A)))).sp.card) * Real.exp (κ₀ * ((p (some (.inr (.inl A)))).sp.card : ℝ) +
            2 * γ * ((p (some (.inr (.inl A)))).len : ℝ)) else 0) ≤ e1 / 3 := by
        refine le_trans (le_of_eq (Finset.sum_congr rfl fun A _ => ?_)) ((s_set n₀ hκ₀.le hP00.le (hxf (Classical.arbitrary s.Om)) q).trans hε3)
        rw [(hpA A).1, (hpA A).2.1, (hpA A).2.2.1]; rfl
      have a4 : ∑ q' : Q, (if q ∈ (p (some (.inr (.inr q')))).sp then (p (some (.inr (.inr q')))).a *
          2 ^ (n₀ * (p (some (.inr (.inr q')))).sp.card) * Real.exp (κ₀ * ((p (some (.inr (.inr q')))).sp.card : ℝ) +
            2 * γ * ((p (some (.inr (.inr q')))).len : ℝ)) else 0) ≤ e1 / 3 := by
        have e : ∀ q' : Q, (if q ∈ (p (some (.inr (.inr q')))).sp then (p (some (.inr (.inr q')))).a *
          2 ^ (n₀ * (p (some (.inr (.inr q')))).sp.card) * Real.exp (κ₀ * ((p (some (.inr (.inr q')))).sp.card : ℝ) +
            2 * γ * ((p (some (.inr (.inr q')))).len : ℝ)) else 0) =
            if q = q' then (1 + w * Real.exp P₀) * Real.exp (-(κ' * (P₀ * w) ^ 2)) * (2 ^ n₀ * Real.exp κ₀) else 0 := fun q' => by
          rw [(hpq q').1, (hpq q').2.1, (hpq q').2.2.1]
          simp only [Finset.mem_singleton, Finset.card_singleton, mul_one, Nat.cast_one, Nat.cast_zero, mul_zero, add_zero, mul_assoc]
        rw [Finset.sum_congr rfl fun q' _ => e q', Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ q)]
        exact (mul_le_mul_of_nonneg_right hwin (by positivity)).trans hP3
      linarith
    have hok := toPD_ok (n₀ := n₀) (κ₀ := κ₀) (γ := γ) (ε := e1) hp hc (by positivity) (by positivity) (by positivity) hκc hn₀' hth none (fun q => by convert hsum q)
    obtain ⟨hZ, hN⟩ := hOPY Q L d cb C hd hn₀ hc (xs s w hw) (xs_lip s w hw hs) _ (toPD n₀ p) βY none e1 he1.le le_rfl hok
    obtain ⟨hN1, -⟩ := hN q₀ (by show q₀ ∈ (p none).sp; rw [o1]; exact Finset.mem_singleton_self _)
    have hsw := nb_switch hN1
    have eo : (toPD n₀ p).a none * Real.exp (κ₀ * (((toPD n₀ p).sp none).card : ℝ) + 2 * γ * (((toPD n₀ p).len none : ℕ) : ℝ)) = κ'⁻¹ * 2 ^ n₀ * Real.exp κ₀ := by
      show (p none).a * 2 ^ (n₀ * (p none).sp.card) * Real.exp (κ₀ * ((p none).sp.card : ℝ) + 2 * γ * ((p none).len : ℝ)) = _
      rw [o1, o2, o3]; simp
    -- the values of the two switches
    have eZ : ∀ ω, (toPD n₀ p).Z C none (mkx s w hw ω true) = gE C (fun y => SI (toW x) r y ω) := fun ω => by
      unfold PData.Z
      congr 1; funext y
      rw [prod_nc]; exact hT y ω
    have eN : ∀ ω, (toPD n₀ p).N C none (mkx s w hw ω true) = gE C (fun y => Sq cb q₀ y * SI (toW x) r y ω) := fun ω => by
      unfold PData.N
      congr 1; funext y
      rw [prod_nc, ← Fo_SI x hx]
      exact congrArg₂ (· * ·) (hF y _) (hT y ω)
    have eZ0 : ∀ ω, (toPD n₀ p).Z C none (mkx s w hw ω false) = gE C (sm cb r (P₀ / w)) := fun ω => by
      unfold PData.Z
      congr 1; funext y
      rw [prod_nc]; exact hFa y ω
    have eN0 : ∀ ω, (toPD n₀ p).N C none (mkx s w hw ω false) = gE C (fun y => Fo cb r P q₀ y * sm cb r (P₀ / w) y) := fun ω => by
      unfold PData.N
      congr 1; funext y
      rw [prod_nc]
      exact congrArg₂ (· * ·) (hF y _) (hFa y ω)
    -- second application
    have hsmall := fun q : Q => pc_small (xs s w hw) d cb q (κ := κ') (r := r) (B := P₀ / w) hκ'0.le hr0 (by positivity)
    choose ps q1 q2 q3 q4 q5 q6 using hsmall
    have hmr : P₀ / w / r = P₀ * w := by rw [hr]; field_simp
    set p2 : Option Q → Pc1 (xs s w hw) L := fun i => match i with
      | none => p none
      | some q => ps q with hp2
    set ε2 : ℝ := Real.exp (-(κ' * (P₀ * w) ^ 2)) * (2 ^ n₀ * Real.exp κ₀) with hε2'
    have hε2w : ε2 ≤ e1 / 3 / w := by
      rw [hε2']
      refine (mul_le_mul_of_nonneg_right hex (by positivity)).trans ?_
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right hP3 hw0.le
    have hth2 : ∀ u, ∑ i, (p2 i).θ u ≤ 3 * κ' := fun u => by
      rw [Fintype.sum_option]
      have a1 : (p2 none).θ u ≤ κ' := by show (p none).θ u ≤ κ'; rw [o4]; dsimp only; split_ifs <;> linarith
      have a4 : ∑ q : Q, (p2 (some q)).θ u = κ' := by
        rw [Finset.sum_congr rfl fun q _ => show (p2 (some q)).θ u = if cb u = q then κ' else 0 by show (ps q).θ u = _; rw [q6 q]]; simp
      rw [a4]; linarith
    have hsum2 : ∀ q, ∑ i ∈ univ.filter (fun i => i ≠ none ∧ q ∈ (p2 i).sp), (p2 i).a * 2 ^ (n₀ * (p2 i).sp.card) *
        Real.exp (κ₀ * ((p2 i).sp.card : ℝ) + 2 * γ * ((p2 i).len : ℝ)) ≤ ε2 := fun q => by
      rw [Finset.sum_filter, Fintype.sum_option]
      simp only [ne_eq, not_true_eq_false, false_and, ite_false, reduceCtorEq, not_false_eq_true, true_and, zero_add]
      have e : ∀ q' : Q, (if q ∈ (p2 (some q')).sp then (p2 (some q')).a * 2 ^ (n₀ * (p2 (some q')).sp.card) *
          Real.exp (κ₀ * ((p2 (some q')).sp.card : ℝ) + 2 * γ * ((p2 (some q')).len : ℝ)) else 0) = if q = q' then ε2 else 0 := fun q' => by
        show (if q ∈ (ps q').sp then (ps q').a * 2 ^ (n₀ * (ps q').sp.card) * Real.exp (κ₀ * ((ps q').sp.card : ℝ) + 2 * γ * ((ps q').len : ℝ)) else 0) = _
        rw [q2, q3, q5, hmr]
        simp only [Finset.mem_singleton, Finset.card_singleton, mul_one, Nat.cast_one, Nat.cast_zero, mul_zero, add_zero, mul_assoc, hε2']
      rw [Finset.sum_congr rfl fun q' _ => e q', Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ q)]
    have hp2ok : ∀ i, (p2 i).OK d cb := by
      rintro (_ | q)
      · exact hpn
      · exact q1 q
    have hok2 := StepP.toPD_ok (n₀ := n₀) (κ₀ := κ₀) (γ := γ) (ε := ε2) hp2ok hc (by positivity) (by positivity) (by positivity) hκc hn₀' hth2 none (fun q => by convert hsum2 q)
    have hε2e : ε2 ≤ e1 := by
      refine hε2w.trans ((div_le_self (by positivity) hw).trans (by linarith))
    obtain ⟨hZ2, hN2⟩ := hOP Q L d cb C hd hn₀ hc (xs s w hw) (xs_lip s w hw hs) _ (toPD n₀ p2) none ε2 (by positivity) hε2e hok2
    obtain ⟨-, hN2'⟩ := hN2 q₀ (by show q₀ ∈ (p none).sp; rw [o1]; exact Finset.mem_singleton_self _)
    have e2prod : ∀ y ω', ∏ i ∈ @Finset.erase (Option Q) (fun a b => Classical.propDecidable (a = b)) univ none, (1 + (toPD n₀ p2).F i y ω') = sm cb r (P₀ / w) y := fun y ω' => by
      rw [prod_nc]
      refine Finset.prod_congr rfl fun q _ => ?_
      show 1 + (ps q).F y ω' = _
      rw [q4]; split_ifs <;> simp
    have eZ2 : ∀ ω', (toPD n₀ p2).Z C none ω' = gE C (sm cb r (P₀ / w)) := fun ω' => by
      unfold PData.Z
      congr 1; funext y; exact e2prod y ω'
    have eN2 : ∀ ω', (toPD n₀ p2).N C none ω' = gE C (fun y => Fo cb r P q₀ y * sm cb r (P₀ / w) y) := fun ω' => by
      unfold PData.N
      congr 1; funext y; exact congrArg₂ (· * ·) (hF y _) (e2prod y ω')
    refine ⟨fun ω => by rw [← eZ]; exact hZ _, ?_⟩
    obtain ⟨ω₀⟩ := ‹Nonempty s.Om›
    -- the number at the switch 0
    set z : ℂ := gE C (fun y => Fo cb r P q₀ y * sm cb r (P₀ / w) y) / gE C (sm cb r (P₀ / w)) with hz
    have h5 : ‖z - gE C (Fo cb r P q₀)‖ ≤ C1 * ε2 * (κ'⁻¹ * 2 ^ n₀ * Real.exp κ₀) := by
      have h6 := hN2'.norm_le (mkx s w hw ω₀ true)
      have e6 : (toPD n₀ p2).a none * Real.exp (κ₀ * (((toPD n₀ p2).sp none).card : ℝ) + 2 * γ * (((toPD n₀ p2).len none : ℕ) : ℝ)) = κ'⁻¹ * 2 ^ n₀ * Real.exp κ₀ := eo
      rw [mul_assoc _ ((toPD n₀ p2).a none), e6] at h6
      unfold PData.Ex at h6
      rw [eZ2, eN2] at h6
      refine le_trans (le_of_eq ?_) h6
      congr 2
      congr 1; funext y; exact (hF y _).symm
    have h7 : ‖gE C (Fo cb r P q₀) - ((labs cb {q₀}).card : ℂ)‖ ≤ κ'⁻¹ * 2 ^ n₀ * Real.exp (-(κ' * (P / r) ^ 2)) + n₀ * ((CH + cH⁻¹) / (1 + t)) :=
      obs_gauss hc (by positivity) (by positivity) hκ'0 (by linarith [hκc, show 0 ≤ κ' * cH⁻¹ by positivity]) hn₀' hr0 hP00.le q₀ (by positivity)
        fun u => Ct_diag hx.base.symm hcH hcH1 hCH hx.base.floor hx.base.ceil ht u
    have h8 : Real.exp (-(κ' * (P / r) ^ 2)) ≤ e1 / w := by
      have a1 : P₀ * w ≤ P / r := by
        have : P / r = P * w ^ 2 := by rw [hr]; field_simp
        rw [this]
        have : w ≤ w ^ 2 := by nlinarith
        exact mul_le_mul hPP this hw0.le hP00.le
      have a2 : Real.exp (-(κ' * (P / r) ^ 2)) ≤ Real.exp (-(κ' * (P₀ * w) ^ 2)) := by
        apply Real.exp_le_exp.2
        have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) a1 2) hκ'0.le
        linarith
      have a3 : Real.exp (-(κ' * (P₀ * w) ^ 2)) ≤ ε2 := by
        rw [hε2']
        refine le_mul_of_one_le_right (Real.exp_pos _).le ?_
        have := one_le_pow₀ (n := n₀) (show (1 : ℝ) ≤ 2 by norm_num)
        have := Real.one_le_exp hκ₀.le
        nlinarith
      refine a2.trans (a3.trans (hε2w.trans (div_le_div_of_nonneg_right (by linarith) hw0.le)))
    have h9 : (CH + cH⁻¹) / (1 + t) ≤ (CH + cH⁻¹) / w := by
      refine div_le_div_of_nonneg_left (by positivity) hw0 ?_
      rw [← hwt]; exact le_self_pow₀ hw (by norm_num)
    have h10 : ‖z - ((labs cb {q₀}).card : ℂ)‖ ≤ (C1 * e1 * (κ'⁻¹ * 2 ^ n₀ * Real.exp κ₀) + κ'⁻¹ * 2 ^ n₀ * e1 + n₀ * (CH + cH⁻¹)) / w := by
      have a1 : z - ((labs cb {q₀}).card : ℂ) = (z - gE C (Fo cb r P q₀)) + (gE C (Fo cb r P q₀) - ((labs cb {q₀}).card : ℂ)) := by ring
      rw [a1]
      refine (norm_add_le _ _).trans ((add_le_add h5 h7).trans ?_)
      have b1 : C1 * ε2 * (κ'⁻¹ * 2 ^ n₀ * Real.exp κ₀) ≤ C1 * (e1 / w) * (κ'⁻¹ * 2 ^ n₀ * Real.exp κ₀) := by
        have : ε2 ≤ e1 / w := hε2w.trans (div_le_div_of_nonneg_right (by linarith) hw0.le)
        gcongr
      have b2 : κ'⁻¹ * 2 ^ n₀ * Real.exp (-(κ' * (P / r) ^ 2)) ≤ κ'⁻¹ * 2 ^ n₀ * (e1 / w) := mul_le_mul_of_nonneg_left h8 (by positivity)
      have b3 : (n₀ : ℝ) * ((CH + cH⁻¹) / (1 + t)) ≤ n₀ * ((CH + cH⁻¹) / w) := mul_le_mul_of_nonneg_left h9 (Nat.cast_nonneg _)
      refine (add_le_add b1 (add_le_add b2 b3)).trans (le_of_eq ?_)
      ring
    have h11 := hsw.add ((Sys.NB.const (s := s) q₀ (z - ((labs cb {q₀}).card : ℂ))).mono h10)
    refine (h11.congr fun ω => ?_).mono (le_of_eq ?_)
    · unfold PData.Ex
      rw [eZ, eN, eZ0, eN0, ← hz]; ring
    · rw [mul_assoc C1, eo, K5]; ring
  constructor
  · intro ω
    by_cases hQ : Nonempty Q
    · exact (main hQ.some).1 ω
    · -- no labels
      have : IsEmpty Q := not_nonempty_iff.1 hQ
      have : IsEmpty L := ⟨fun u => IsEmpty.false (cb u)⟩
      have e : ∀ y, SI (toW x) r y ω = 1 := fun y => by
        have hV : ∀ A : Finset Q, ∀ T, x.V A T (fun u => r * y u) ω = 0 := fun A T => by
          have hA : A = ∅ := by ext q; exact isEmptyElim q
          rw [hA]; exact hx.V_empty T _ ω
        rw [SI_eq]; simp [hV]
      simp only [e]
      rw [OnP.gE_one (OnP.pd_of_cov (by positivity) hc)]
      exact one_ne_zero
  · exact fun q₀ => (main q₀).2

end

end StY
end PaperLean

/-! Part F: the integral of one step -/

open Finset MeasureTheory Matrix
open scoped BigOperators Classical

namespace PaperLean

/-- the integrand with the additional mass. -/
theorem StY.wgt_eq {Q L : Type} [Fintype Q] [Fintype L] {s : Sys Q} (x : SDatY s L) (t : ℝ) (y : L → ℝ) (ω : s.Om) :
    (StY.toW x).wgt t y ω = x.wgt y ω * Complex.exp (-(t / 2 * ∑ u, y u ^ 2 : ℝ)) := by
  have h0 : (StY.toW x).wgt 0 y ω = x.wgt y ω := by
    unfold SDat.wgt SDat.act SDatY.wgt StY.toW
    simp only [Complex.ofReal_zero, ite_self, add_zero]
  have h1 : y ⬝ᵥ y = ∑ u, y u ^ 2 := Finset.sum_congr rfl fun u _ => (sq (y u)).symm
  rw [StepP.wgt_mass, h0, h1, Complex.ofReal_exp, Complex.ofReal_neg]

/-- **The integral of one step** for vertices whose parts have bounds that depend on the field. -/
theorem stepIntegralY : StepIntegralY := by
  intro cH CH ν₀ n₀ hcH hcH1 hCH hν₀
  obtain ⟨ν₁, hν₁, hcov⟩ := StepP.cov_class cH CH ν₀ n₀ hcH hcH1 hCH hν₀
  refine ⟨ν₁, hν₁, fun A₀ γ hA hγ h8 => ?_⟩
  obtain ⟨κ₀, e1, C1, hκ₀, he1, hC1, hOP⟩ := StY.onePointY truncBound truncLinear CH⁻¹ cH⁻¹ (2 / cH) ν₁ 1 A₀ γ n₀ (by positivity)
    (inv_anti₀ hcH (hcH1.trans hCH)) (by positivity) hν₁ one_pos le_rfl hA hγ.le h8
  have hκ' : 0 < cH / 16 := by positivity
  have hS3 := TrP.Ssh_nonneg (3 * γ)
  have hS1 := TrP.Ssh_nonneg γ
  obtain ⟨ε₀, hε₀, hch⟩ := StepP.choose_eps (2 * (n₀ * TrP.Ssh (3 * γ))) (2 * (n₀ * (2 ^ (n₀ * 2) * Real.exp (κ₀ * 2) * (n₀ * TrP.Ssh γ)))) (e1 / 3) n₀ (κ' := cH / 16)
    (by positivity) (by positivity) (by positivity) hκ'
  set K : ℝ := StepP.K5 cH CH κ₀ e1 C1 n₀ with hK
  have hK0 : 0 ≤ K := by rw [hK]; unfold StepP.K5; positivity
  set I : ℝ := ∫ t in Set.Ioi (0 : ℝ), StepP.bdt K t with hI
  have hb0 : ∀ t : ℝ, 0 ≤ t → 0 ≤ StepP.bdt K t := fun t ht => mul_nonneg hK0 (Real.rpow_nonneg (by linarith) _)
  have hI0 : 0 ≤ I := setIntegral_nonneg measurableSet_Ioi fun t ht => hb0 t (le_of_lt ht)
  set Pm : ℝ := max 1 (max (2 / (cH / 16)) (4 / (cH / 16) * (2 ^ n₀ * Real.exp κ₀) / (e1 / 3))) with hPm
  refine ⟨κ₀ + n₀ + 1, ε₀, Pm, 1 / 2 * (StepP.bdt K 0 + I) + 1, by positivity, hε₀, lt_of_lt_of_le one_pos (le_max_left _ _), by
    have := hb0 0 le_rfl; positivity, ?_⟩
  intro Q L _ _ d cb hd hn₀ s hs x P₀ P ε hP₀ hPP hε0 hε hx
  have hP1 : 1 ≤ P₀ := (le_max_left _ _).trans hP₀
  have hP00 : 0 < P₀ := by linarith
  have hP2 : 2 / (cH / 16) ≤ P₀ := ((le_max_left _ _).trans (le_max_right _ _)).trans hP₀
  have hP3 : 4 / (cH / 16 * P₀) * (2 ^ n₀ * Real.exp κ₀) ≤ e1 / 3 := by
    have h1 : 4 / (cH / 16) * (2 ^ n₀ * Real.exp κ₀) / (e1 / 3) ≤ P₀ := ((le_max_right _ _).trans (le_max_right _ _)).trans hP₀
    rw [div_le_iff₀ (by positivity)] at h1
    rw [← div_div, div_mul_eq_mul_div, div_le_iff₀ hP00]
    linarith
  have hP : 0 ≤ P := hP00.le.trans hPP
  obtain ⟨hε1, hε2, hε3, hε4, hε5⟩ := hch ε hε0 hε
  by_cases hne : Nonempty s.Om
  swap
  · have : IsEmpty s.Om := not_nonempty_iff.1 hne
    refine ⟨fun t _ ω => isEmptyElim ω, fun ω => isEmptyElim ω, fun q => ?_⟩
    refine ⟨fun _ _ => 0, fun _ => 0, fun T => ⟨le_rfl, fun _ _ _ => rfl⟩, fun T ω => isEmptyElim ω, fun ω => isEmptyElim ω, ?_⟩
    have := hb0 0 le_rfl
    simp only [mul_zero, Finset.sum_const_zero]
    positivity
  have hcov' : ∀ t : ℝ, 0 ≤ t → CovClass d cb (StepP.Ct x.H t) CH⁻¹ cH⁻¹ (2 / cH) ν₁ :=
    hcov Q L d cb hd (fun q => (hn₀ q).1) x.H hx.base.symm hx.base.floor hx.base.ceil hx.base.decay
  -- the bound at every mass
  have hall : ∀ t : ℝ, 0 ≤ t → (∀ ω, (StY.toW x).Z t ω ≠ 0) ∧ ∀ q, s.NB q (StepP.itg (StY.toW x) cb q t) (StepP.bdt K t) := by
    intro t ht
    have h1t : 0 < 1 + t := by linarith
    set w : ℝ := (1 + t) ^ (1 / 4 : ℝ) with hw
    have hw1 : 1 ≤ w := Real.one_le_rpow (by linarith) (by norm_num)
    have hw4 : w ^ 4 = 1 + t := by rw [hw, ← Real.rpow_natCast, ← Real.rpow_mul h1t.le]; norm_num
    obtain ⟨h1, h2⟩ := StY.bound_t x hd hn₀ hs hcH hcH1 hCH hγ hcov' hOP hκ₀ he1 hC1 hx hε0 hε1 hε2 hε3 hε4 hε5 hP1 hP2 hP3 hPP ht hw1 hw4
    have hPD : (StepP.Bt x.H t).PosDef := TrP.pd_of_floor (StepP.Bt_symm hx.base.symm t) (a := (cH + t) / (1 + t)) (by positivity) (StepP.Bt_floor hx.base.floor ht)
    constructor
    · intro ω
      by_cases hQ : Nonempty Q
      · exact (StepP.nb_itg (StY.toW x) cb hQ.some ht hw1 hw hw4 hPD h1 (h2 hQ.some)).1 ω
      · obtain ⟨k, hk, hk1, -⟩ := StepP.scale (StY.toW x) cb hPD (by linarith) hw4
        rw [hk1]; exact mul_ne_zero (by exact_mod_cast hk.ne') (h1 ω)
    · exact fun q => (StepP.nb_itg (StY.toW x) cb q ht hw1 hw hw4 hPD h1 (h2 q)).2
  have hZ : ∀ t : ℝ, 0 ≤ t → ∀ ω, (StY.toW x).Z t ω ≠ 0 := fun t ht => (hall t ht).1
  have hZf : ∀ ω, ∀ t : ℝ, 0 ≤ t → (StY.frz x ω).Z t ω ≠ 0 := fun ω t ht => by rw [StY.frz_Z]; exact hZ t ht ω
  have hxf := StY.frz_ok hx
  have hcont : ∀ q ω, ContinuousOn (fun t => StepP.itg (StY.toW x) cb q t ω) (Set.Ici 0) := fun q ω => by
    have h := StepP.inte_cont (StY.frz x ω) (hxf ω) hP ω (hZf ω) q
    simp only [StY.frz_sq] at h
    exact h
  have hint := fun q => StepP.nb_int (q := q) (StepP.itg (StY.toW x) cb q) (StepP.bdt K) hb0 (StepP.bdt_anti hK0) (StepP.bdt_int K) (fun t ht => (hall t ht).2 q) (hcont q)
  have hw0 : ∀ y ω, (StY.toW x).wgt 0 y ω = x.wgt y ω := fun y ω => by rw [StY.wgt_eq]; simp
  have hdens : ∀ q ω, (StY.toW x).dens cb q ω = densF cb (fun y => x.wgt y ω) q := fun q ω => by
    rw [densEq s (StY.toW x) cb q ω]; simp only [hw0]
  refine ⟨fun t ht ω => ?_, fun ω => ?_, fun q => ?_⟩
  · have h1 := StepP.wgt_int (StY.frz x ω) (hxf ω) hP ht ω
    have h2 := hZ t ht ω
    simp only [StY.frz_wgt, StY.wgt_eq] at h1
    unfold SDat.Z at h2
    simp only [StY.wgt_eq] at h2
    exact ⟨h1, h2⟩
  · have h1 := StepP.formula (StY.frz x ω) (hxf ω) hP00 hPP ω (hZf ω) fun q => by
      simp only [StY.frz_sq]; exact (hint q).1 ω
    rw [StY.frz_Z] at h1
    simp only [StY.frz_dens, hdens] at h1
    unfold SDat.Z at h1
    simp only [hw0] at h1
    exact h1
  · refine (((hint q).2.const_mul (1 / 2 : ℂ)).congr fun ω => (hdens q ω).symm).mono ?_
    have e : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by simp
    rw [e]; linarith

end PaperLean

#print axioms PaperLean.stepIntegralY
