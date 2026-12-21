import PaperStepV
import PaperPolyProof
import PaperStepWProof
import PaperStepYProof

/-!
# Proofs of `PartsMeas`, `NBFin`, `StepIntegralV` (prover L38, 12-21)

`PartsMeas` : a dense sequence in the unit ball of the norm (finitely many values of the parameters), for every element fixed parts; for `y` the first element of the sequence that is close to `F y / b y`; the remainder reads all
parameters and is small against the largest weight. `NBFin` : compactness, with an ultrafilter on the finite sets of values. `StepIntegralV` from `StepIntegralY` : for systems with finitely many values by measurable parts of every
vertex, cut off at the edge of the windows and composed with the restriction to the labels of the vertex; in general by restriction to finitely many values of every parameter.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Finset MeasureTheory Matrix
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

namespace StV

/-! ## A. measurable parts -/

/-- every member of a ball is close to a multiple of a member of the sequence. -/
theorem close {Q : Type} (s : Sys Q) [Finite s.Om] (q : Q) : ∃ G : ℕ → s.Om → ℂ, (∀ n, s.NB q (G n) 1) ∧
    ∀ (F : s.Om → ℂ) (B δ : ℝ), s.NB q F B → 0 < δ → ∃ n, ∀ ω, ‖F ω - (B : ℂ) * G n ω‖ ≤ B * δ := by
  have := Fintype.ofFinite s.Om
  let K : Set (s.Om → ℂ) := {G | s.NB q G 1}
  have h0 : (fun _ : s.Om => (1 : ℂ)) ∈ K := Sys.NB.one q
  have : Nonempty K := ⟨⟨_, h0⟩⟩
  obtain ⟨G, hG⟩ := TopologicalSpace.exists_dense_seq K
  refine ⟨fun n => (G n).1, fun n => (G n).2, fun F B δ hF hδ => ?_⟩
  rcases hF.nonneg.eq_or_lt with hB | hB
  · refine ⟨0, fun ω => ?_⟩
    have := hF.norm_le ω
    rw [← hB] at this ⊢
    simpa using this
  · have h1 : s.NB q (fun ω => ((B⁻¹ : ℝ) : ℂ) * F ω) 1 := by
      refine (hF.const_mul ((B⁻¹ : ℝ) : ℂ)).mono (le_of_eq ?_)
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), inv_mul_cancel₀ hB.ne']
    obtain ⟨n, hn⟩ := hG.exists_dist_lt (⟨_, h1⟩ : K) hδ
    refine ⟨n, fun ω => ?_⟩
    have h2 : dist (((B⁻¹ : ℝ) : ℂ) * F ω) ((G n).1 ω) ≤ δ := (dist_le_pi_dist (fun ω => ((B⁻¹ : ℝ) : ℂ) * F ω) (G n).1 ω).trans hn.le
    have hB' : (B : ℂ) ≠ 0 := by exact_mod_cast hB.ne'
    have h3 : F ω - (B : ℂ) * (G n).1 ω = (B : ℂ) * (((B⁻¹ : ℝ) : ℂ) * F ω - (G n).1 ω) := by
      push_cast
      rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hB', one_mul]
    rw [h3, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hB, ← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left h2 hB.le

end StV

theorem partsMeas : PartsMeas := by
  intro Q α _ s _ q F b hF hb hN
  have := Fintype.ofFinite s.Om
  obtain ⟨G, hG1, hG2⟩ := StV.close s q
  choose g β h1 h2 h3 h4 using hG1
  set W : ℝ := s.wt q univ with hW
  have hW0 : 0 < W := zero_lt_one.trans_le (s.one_le q univ)
  have hb0 : ∀ y, 0 ≤ b y := fun y => (hN y).nonneg
  have hp : ∀ y, ∃ n, ∀ ω, ‖F y ω - (b y : ℂ) * G n ω‖ ≤ b y * W⁻¹ := fun y => hG2 (F y) (b y) W⁻¹ (hN y) (by positivity)
  have hbC : Measurable fun y => (b y : ℂ) := Complex.measurable_ofReal.comp hb
  let n : α → ℕ := fun y => Nat.find (hp y)
  have hn : Measurable n := by
    refine measurable_find hp fun k => ?_
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun ω => measurableSet_le ((hF ω).sub (hbC.mul_const _)).norm (hb.mul_const _)
  have hns : ∀ y ω, ‖F y ω - (b y : ℂ) * G (n y) ω‖ ≤ b y * W⁻¹ := fun y => Nat.find_spec (hp y)
  refine ⟨fun T y ω => (b y : ℂ) * g (n y) T ω + if T = univ then F y ω - (b y : ℂ) * G (n y) ω else 0,
    fun T y => b y * β (n y) T + if T = univ then b y * W⁻¹ else 0, fun T y ω ω' h => ?_, fun T ω => ?_, fun T => ?_, fun T y => ?_, fun T y ω => ?_, fun y ω => ?_, fun y => ?_⟩
  · by_cases hT : T = univ
    · have : ω = ω' := funext fun i => h i (hT ▸ mem_univ i)
      rw [this]
    · simp only [hT, ite_false, add_zero]
      rw [(h1 (n y) T).2 ω ω' h]
  · have e1 : Measurable fun y => g (n y) T ω := (measurable_from_nat (f := fun k => g k T ω)).comp hn
    have e2 : Measurable fun y => G (n y) ω := (measurable_from_nat (f := fun k => G k ω)).comp hn
    refine (hbC.mul e1).add ?_
    by_cases hT : T = univ
    · simp only [hT, ite_true]; exact (hF ω).sub (hbC.mul e2)
    · simp only [hT, ite_false]; exact measurable_const
  · have e1 : Measurable fun y => β (n y) T := (measurable_from_nat (f := fun k => β k T)).comp hn
    refine (hb.mul e1).add ?_
    by_cases hT : T = univ
    · simp only [hT, ite_true]; exact hb.mul_const _
    · simp only [hT, ite_false]; exact measurable_const
  · refine add_nonneg (mul_nonneg (hb0 y) (h1 _ T).1) ?_
    split_ifs
    · exact mul_nonneg (hb0 y) (by positivity)
    · exact le_rfl
  · refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hb0 y)]
      exact mul_le_mul_of_nonneg_left (h2 _ T ω) (hb0 y)
    · split_ifs
      · exact hns y ω
      · simp
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← h3 (n y) ω]
    simp
  · have e1 : ∑ T, s.wt q T * (b y * β (n y) T + if T = univ then b y * W⁻¹ else 0) = b y * ∑ T, s.wt q T * β (n y) T + b y := by
      simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [Finset.mul_sum]
      congr 1
      · exact Finset.sum_congr rfl fun T _ => by ring
      · rw [← hW]; field_simp
    rw [e1]
    have := mul_le_mul_of_nonneg_left (h4 (n y)) (hb0 y)
    linarith

/-! ## B. norms from finite sets of values -/

theorem nbFin : NBFin := by
  intro Q s q F B h
  choose G hG hGF using h
  choose f b h1 h2 h3 h4 using hG
  have hw : ∀ T, 0 ≤ s.wt q T := fun T => zero_le_one.trans (s.one_le q T)
  have hbB : ∀ T S, b S T ≤ B := fun T S =>
    (le_mul_of_one_le_left (h1 S T).1 (s.one_le q T)).trans
      ((Finset.single_le_sum (f := fun T => s.wt q T * b S T) (fun U _ => mul_nonneg (hw U) (h1 S U).1) (Finset.mem_univ T)).trans (h4 S))
  let U : Ultrafilter (Finset s.Om) := Ultrafilter.of Filter.atTop
  have hU : (U : Filter (Finset s.Om)) ≤ Filter.atTop := Ultrafilter.of_le _
  have hb' : ∀ T, ∃ x, Filter.Tendsto (fun S => b S T) U (nhds x) := fun T => by
    obtain ⟨x, -, hx⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := B)).ultrafilter_le_nhds (U.map fun S => b S T)
      (Filter.le_principal_iff.2 (Filter.mem_map.2 (Filter.Eventually.of_forall fun S => ⟨(h1 S T).1, hbB T S⟩)))
    exact ⟨x, hx⟩
  have hf' : ∀ T ω, ∃ x, Filter.Tendsto (fun S => f S T ω) U (nhds x) := fun T ω => by
    obtain ⟨x, -, hx⟩ := (isCompact_closedBall (0 : ℂ) B).ultrafilter_le_nhds (U.map fun S => f S T ω)
      (Filter.le_principal_iff.2 (Filter.mem_map.2 (Filter.Eventually.of_forall fun S => by
        show f S T ω ∈ Metric.closedBall (0 : ℂ) B
        rw [mem_closedBall_zero_iff]; exact (h2 S T ω).trans (hbB T S))))
    exact ⟨x, hx⟩
  choose b' hb'' using hb'
  choose f' hf'' using hf'
  refine ⟨f', b', fun T => ⟨ge_of_tendsto' (hb'' T) fun S => (h1 S T).1, fun ω ω' hω => ?_⟩, fun T ω => ?_, fun ω => ?_, ?_⟩
  · refine tendsto_nhds_unique (hf'' T ω) ((hf'' T ω').congr fun S => ?_)
    exact ((h1 S T).2 ω ω' hω).symm
  · exact le_of_tendsto_of_tendsto' (hf'' T ω).norm (hb'' T) fun S => h2 S T ω
  · have hl : Filter.Tendsto (fun S => G S ω) U (nhds (F ω)) := by
      refine (tendsto_const_nhds (x := F ω)).congr' ?_
      refine hU ?_
      filter_upwards [Filter.eventually_ge_atTop ({ω} : Finset s.Om)] with S hS
      exact (hGF S ω (hS (Finset.mem_singleton_self ω))).symm
    refine tendsto_nhds_unique hl ?_
    exact (tendsto_finsetSum _ fun T _ => hf'' T ω).congr fun S => (h3 S ω).symm
  · exact le_of_tendsto' (tendsto_finsetSum _ fun T _ => (hb'' T).const_mul _) h4

namespace StV

/-! ## C. systems with finitely many values: from vertices with norms to vertices with parts -/

variable {Q L : Type} [Fintype Q] [Fintype L]

/-- the restriction of the field to the labels of `A`. -/
def rst (cb : L → Q) (A : Finset Q) (y : L → ℝ) : L → ℝ := fun u => if u ∈ labs cb A then y u else 0

theorem rst_of (cb : L → Q) (A : Finset Q) (y : L → ℝ) {u : L} (hu : u ∈ labs cb A) : rst cb A y u = y u := ite_eq_left hu

theorem rst_congr (cb : L → Q) (A : Finset Q) {y y' : L → ℝ} (h : ∀ u ∈ labs cb A, y u = y' u) : rst cb A y = rst cb A y' := by
  funext u
  unfold rst
  split_ifs with hu
  · exact h u hu
  · rfl

theorem rst_meas (cb : L → Q) (A : Finset Q) : Measurable (rst cb A : (L → ℝ) → L → ℝ) := by
  refine Measurable.of_eval fun u => ?_
  by_cases hu : u ∈ labs cb A
  · exact (by simpa only [rst_of cb A _ hu] using measurable_pi_apply u)
  · exact (by simpa only [rst, hu, ite_false] using measurable_const)

theorem in_meas (cb : L → Q) (A : Finset Q) (P : ℝ) : MeasurableSet {y : L → ℝ | ∀ u ∈ labs cb A, |y u| ≤ P} := by
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun u => MeasurableSet.iInter fun _ => measurableSet_le (measurable_pi_apply u).abs measurable_const

/-- local measurable parts of one vertex, for fields inside of the windows. -/
theorem vtx {s : Sys Q} [Finite s.Om] (cb : L → Q) (A : Finset Q) (q : Q) (V : (L → ℝ) → s.Om → ℂ) (a P : ℝ) (hl : ∀ ω, ReadsL (labs cb A) fun y => V y ω) (hm : ∀ ω, Measurable fun y => V y ω)
    (hN : ∀ y : L → ℝ, (∀ u ∈ labs cb A, |y u| ≤ P) → s.NB q (V y) (a * ∑ u ∈ labs cb A, |y u|)) :
    ∃ (f : Finset s.I → (L → ℝ) → s.Om → ℂ) (v : Finset s.I → (L → ℝ) → ℝ), (∀ T y, s.Reads T (f T y)) ∧ (∀ T ω, ReadsL (labs cb A) fun y => f T y ω) ∧ (∀ T ω, Measurable fun y => f T y ω) ∧
      (∀ T y, 0 ≤ v T y) ∧ (∀ T, ReadsL (labs cb A) (v T)) ∧ (∀ T, Measurable (v T)) ∧ (∀ T y ω, ‖f T y ω‖ ≤ v T y) ∧
      (∀ y, (∀ u ∈ labs cb A, |y u| ≤ P) → ∀ ω, ∑ T, f T y ω = V y ω) ∧
      ∀ y : L → ℝ, (∀ u ∈ labs cb A, |y u| ≤ P) → ∑ T, s.wt q T * v T y ≤ 2 * a * ∑ u ∈ labs cb A, |y u| := by
  have hS := in_meas cb A P
  obtain ⟨f, v, f1, f2, f3, f4, f5, f6, f7⟩ := partsMeas s q (fun y ω => if ∀ u ∈ labs cb A, |y u| ≤ P then V y ω else 0) (fun y => if ∀ u ∈ labs cb A, |y u| ≤ P then a * ∑ u ∈ labs cb A, |y u| else 0)
    (fun ω => Measurable.ite hS (hm ω) measurable_const)
    (Measurable.ite hS (measurable_const.mul (Finset.measurable_fun_sum _ fun u _ => (measurable_pi_apply u).abs)) measurable_const)
    (fun y => by
      by_cases hy : ∀ u ∈ labs cb A, |y u| ≤ P
      · simp only [ite_eq_left hy]; exact hN y hy
      · simp only [ite_eq_right hy]; simpa using Sys.NB.const (s := s) q 0)
  have hr : ∀ y : L → ℝ, (∀ u ∈ labs cb A, |y u| ≤ P) → ∀ u ∈ labs cb A, |rst cb A y u| ≤ P := fun y hy u hu => by rw [rst_of cb A y hu]; exact hy u hu
  refine ⟨fun T y => f T (rst cb A y), fun T y => v T (rst cb A y), fun T y => f1 T _, fun T ω y y' h => ?_, fun T ω => (f2 T ω).comp (rst_meas cb A), fun T y => f4 T _, fun T y y' h => ?_, fun T => (f3 T).comp (rst_meas cb A),
    fun T y ω => f5 T _ ω, fun y hy ω => ?_, fun y hy => ?_⟩
  · show f T (rst cb A y) ω = f T (rst cb A y') ω
    rw [rst_congr cb A h]
  · show v T (rst cb A y) = v T (rst cb A y')
    rw [rst_congr cb A h]
  · rw [← f6, ite_eq_left (hr y hy)]
    exact hl ω _ _ fun u hu => rst_of cb A y hu
  · refine (f7 _).trans (le_of_eq ?_)
    rw [ite_eq_left (hr y hy), mul_assoc]
    congr 2
    exact Finset.sum_congr rfl fun u hu => by rw [rst_of cb A y hu]

theorem sok_mono {s : Sys Q} {H : Matrix L L ℝ} {H1 : Finset s.I → L → L → s.Om → ℂ} {h1 : Finset s.I → L → L → ℝ} {X : Q → Finset s.I → (L → ℝ) → s.Om → ℂ} {xb : Q → Finset s.I → ℝ}
    {d : Q → Q → ℕ} {cb : L → Q} {cH CH ν₀ γ P₀ P ε ε' : ℝ} (h : SOK s H H1 h1 X xb d cb cH CH ν₀ γ P₀ P ε) (he : ε ≤ ε') : SOK s H H1 h1 X xb d cb cH CH ν₀ γ P₀ P ε' where
  symm := h.symm
  floor := h.floor
  ceil := h.ceil
  decay := h.decay
  H1_reads := h.H1_reads
  H1_le := h.H1_le
  h1_sum u u' := (h.h1_sum u u').trans (mul_le_mul_of_nonneg_right he (Real.exp_pos _).le)
  X_reads := h.X_reads
  X_local := h.X_local
  X_meas := h.X_meas
  X_one := h.X_one
  X_zero := h.X_zero
  xb_nonneg := h.xb_nonneg
  X_le := h.X_le
  X_weight := h.X_weight

theorem gok_two {vb : Finset Q → ℝ} {len : Finset Q → ℕ} {d : Q → Q → ℕ} {γ κ₁ P ε : ℝ} (h : GOK vb len d γ κ₁ P ε) : GOK (fun A => 2 * vb A) len d γ κ₁ P (2 * ε) where
  vb_nonneg A := mul_nonneg zero_le_two (h.vb_nonneg A)
  graph := h.graph
  V_sum q := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (h.V_sum q) zero_le_two)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun A _ => by ring

/-- **finitely many values**: there are data with parts that have the same integrand. -/
theorem fin_data {s : Sys Q} [Finite s.Om] {d : Q → Q → ℕ} {cb : L → Q} {cH CH ν₀ γ κ₁ P₀ P ε : ℝ} (hε : 0 ≤ ε) (x : SDatV s L) (hx : x.OK d cb cH CH ν₀ γ κ₁ P₀ P ε) :
    ∃ x' : SDatY s L, x'.OK d cb cH CH ν₀ γ κ₁ P₀ P (2 * ε) ∧ x'.wgt = x.wgt := by
  have key : ∀ A : Finset Q, ∃ (f : Finset s.I → (L → ℝ) → s.Om → ℂ) (v : Finset s.I → (L → ℝ) → ℝ), (∀ T y, s.Reads T (f T y)) ∧ (∀ T ω, ReadsL (labs cb A) fun y => f T y ω) ∧ (∀ T ω, Measurable fun y => f T y ω) ∧
      (∀ T y, 0 ≤ v T y) ∧ (∀ T, ReadsL (labs cb A) (v T)) ∧ (∀ T, Measurable (v T)) ∧ (∀ T y ω, ‖f T y ω‖ ≤ v T y) ∧
      (∀ y, (∀ u ∈ labs cb A, |y u| ≤ P) → ∀ ω, ∑ T, f T y ω = x.V A y ω) ∧ (A = ∅ → ∀ T y ω, f T y ω = 0) ∧
      (A.Nonempty → ∃ q ∈ A, ∀ y : L → ℝ, (∀ u ∈ labs cb A, |y u| ≤ P) → ∑ T, s.wt q T * v T y ≤ 2 * x.vb A * ∑ u ∈ labs cb A, |y u|) := by
    intro A
    rcases A.eq_empty_or_nonempty with hA | hA
    · subst hA
      refine ⟨fun _ _ _ => 0, fun _ _ => 0, fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl, fun _ _ => measurable_const, fun _ _ => le_rfl, fun _ _ _ _ => rfl, fun _ => measurable_const, fun _ _ _ => by simp, fun y _ ω => ?_,
        fun _ _ _ _ => rfl, fun h => absurd h (by simp)⟩
      rw [hx.V_empty]; simp
    · obtain ⟨q, hq, hN⟩ := hx.V_NB A hA
      obtain ⟨f, v, f1, f2, f3, f4, f5, f6, f7, f8, f9⟩ := vtx cb A q (x.V A) (x.vb A) P (hx.V_local A) (hx.V_meas A) hN
      exact ⟨f, v, f1, f2, f3, f4, f5, f6, f7, f8, fun h => absurd h hA.ne_empty, fun _ => ⟨q, hq, f9⟩⟩
  choose f v f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 using key
  refine ⟨⟨x.H, x.H1, x.h1, f, v, fun A => 2 * x.vb A, x.len, x.X, x.xb⟩, ⟨sok_mono hx.base (by linarith), gok_two hx.net, f9 ∅ rfl, f1, f2, f3, f4, f5, f6, fun A T y ω _ => f7 A T y ω, f10⟩, ?_⟩
  funext y ω
  unfold SDatY.wgt SDatV.wgt
  by_cases hy : ∀ u, |y u| ≤ P
  · simp only [fun A => f8 A y (fun u _ => hy u) ω]
  · push Not at hy
    obtain ⟨u, hu⟩ := hy
    have h0 : ∏ q, ∑ T, x.X q T y ω = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ (cb u)) (Finset.sum_eq_zero fun T _ => ?_)
      exact hx.base.X_zero (cb u) T y ω ⟨u, by simp [labs], hu⟩
    simp only [h0, zero_mul]

/-! ## D. restriction to some of the values -/

/-- the system with the values `D' i` of the parameter `i`. -/
def subS (s : Sys Q) (D' : ∀ i, Set (s.D i)) : Sys Q where
  I := s.I
  fI := s.fI
  D i := ↥(D' i)
  wt := s.wt
  wt_empty := s.wt_empty
  one_le := s.one_le
  wt_mono := s.wt_mono
  wt_union := s.wt_union

/-- the values of the smaller system as values of the system. -/
def inc (s : Sys Q) (D' : ∀ i, Set (s.D i)) (ω : (subS s D').Om) : s.Om := fun i => (ω i).1

theorem nb_sub {s : Sys Q} (D' : ∀ i, Set (s.D i)) {q : Q} {F : s.Om → ℂ} {B : ℝ} (h : s.NB q F B) : (subS s D').NB q (fun ω => F (inc s D' ω)) B := by
  obtain ⟨f, b, h1, h2, h3, h4⟩ := h
  exact ⟨fun T ω => f T (inc s D' ω), b, fun T => ⟨(h1 T).1, fun ω ω' hω => (h1 T).2 _ _ fun i hi => congrArg Subtype.val (hω i hi)⟩, fun T ω => h2 T _, fun ω => h3 _, h4⟩

/-- the data for the smaller system. -/
def subV {s : Sys Q} (D' : ∀ i, Set (s.D i)) (x : SDatV s L) : SDatV (subS s D') L where
  H := x.H
  H1 := fun T u u' ω => x.H1 T u u' (inc s D' ω)
  h1 := x.h1
  V := fun A y ω => x.V A y (inc s D' ω)
  vb := x.vb
  len := x.len
  X := fun q T y ω => x.X q T y (inc s D' ω)
  xb := x.xb

theorem subV_ok {s : Sys Q} (D' : ∀ i, Set (s.D i)) {d : Q → Q → ℕ} {cb : L → Q} {cH CH ν₀ γ κ₁ P₀ P ε : ℝ} {x : SDatV s L} (h : x.OK d cb cH CH ν₀ γ κ₁ P₀ P ε) :
    (subV D' x).OK d cb cH CH ν₀ γ κ₁ P₀ P ε where
  base :=
    { symm := h.base.symm
      floor := h.base.floor
      ceil := h.base.ceil
      decay := h.base.decay
      H1_reads := fun T u u' ω ω' hω => h.base.H1_reads T u u' _ _ fun i hi => congrArg Subtype.val (hω i hi)
      H1_le := fun T u u' ω => h.base.H1_le T u u' _
      h1_sum := h.base.h1_sum
      X_reads := fun q T y ω ω' hω => h.base.X_reads q T y _ _ fun i hi => congrArg Subtype.val (hω i hi)
      X_local := fun q T ω => h.base.X_local q T _
      X_meas := fun q T ω => h.base.X_meas q T _
      X_one := fun q T y ω => h.base.X_one q T y _
      X_zero := fun q T y ω => h.base.X_zero q T y _
      xb_nonneg := h.base.xb_nonneg
      X_le := fun q T y ω => h.base.X_le q T y _
      X_weight := h.base.X_weight }
  net := h.net
  V_empty y ω := h.V_empty y _
  V_local A ω := h.V_local A _
  V_meas A ω := h.V_meas A _
  V_NB A hA := by
    obtain ⟨q, hq, hN⟩ := h.V_NB A hA
    exact ⟨q, hq, fun y hy => nb_sub D' (hN y hy)⟩

/-- the claims for a system follow from the claims for its restrictions to finitely many values. -/
theorem out_of_sub {s : Sys Q} {cb : L → Q} {w : (L → ℝ) → s.Om → ℂ} {C₀ : ℝ} (hC : 0 ≤ C₀) (h : ∀ D' : ∀ i, Set (s.D i), (∀ i, (D' i).Finite) → (∀ i, (D' i).Nonempty) → StepOut (subS s D') cb (fun y ω => w y (inc s D' ω)) C₀) :
    StepOut s cb w C₀ := by
  refine ⟨fun t ht ω => ?_, fun ω => ?_, fun q => ?_⟩
  · exact (h (fun i => {ω i}) (fun i => Set.finite_singleton _) (fun i => Set.singleton_nonempty _)).1 t ht fun i => ⟨ω i, rfl⟩
  · exact (h (fun i => {ω i}) (fun i => Set.finite_singleton _) (fun i => Set.singleton_nonempty _)).2.1 fun i => ⟨ω i, rfl⟩
  · refine nbFin s q _ C₀ fun S => ?_
    rcases S.eq_empty_or_nonempty with hS | ⟨ω₀, hω₀⟩
    · subst hS
      refine ⟨fun _ => 0, ?_, by simp⟩
      exact (by simpa using Sys.NB.const (s := s) q 0 : s.NB q (fun _ => (0 : ℂ)) 0).mono hC
    · let D' : ∀ i, Set (s.D i) := fun i => (fun ω : s.Om => ω i) '' (S : Set s.Om)
      have hD0 : ∀ i, ω₀ i ∈ D' i := fun i => ⟨ω₀, hω₀, rfl⟩
      obtain ⟨f, b, h1, h2, h3, h4⟩ := (h D' (fun i => S.finite_toSet.image _) (fun i => ⟨_, hD0 i⟩)).2.2 q
      have hr : ∀ i, ∃ r : s.D i → ↥(D' i), ∀ z ∈ D' i, (r z).1 = z := fun i =>
        ⟨fun z => if hz : z ∈ D' i then ⟨z, hz⟩ else ⟨ω₀ i, hD0 i⟩, fun z hz => by simp [hz]⟩
      choose r hr using hr
      let ρ : s.Om → (subS s D').Om := fun ω i => r i (ω i)
      refine ⟨fun ω => densF cb (fun y => w y (inc s D' (ρ ω))) q, ⟨fun T ω => f T (ρ ω), b, fun T => ⟨(h1 T).1, fun ω ω' hω => (h1 T).2 _ _ fun i hi => ?_⟩, fun T ω => h2 T _, fun ω => h3 _, h4⟩, fun ω hω => ?_⟩
      · exact congrArg (r i) (hω i hi)
      · have e : inc s D' (ρ ω) = ω := by
          funext i
          exact hr i (ω i) ⟨ω, hω, rfl⟩
        simp only [e]

end StV

/-! ## E. assembly -/

/-- **The integral of one step**, vertices given by norms at every field. -/
theorem stepIntegralV : StepIntegralV := by
  intro cH CH ν₀ n₀ hcH hcH1 hCH hν₀
  obtain ⟨ν₁, hν₁, hY⟩ := stepIntegralY cH CH ν₀ n₀ hcH hcH1 hCH hν₀
  refine ⟨ν₁, hν₁, fun A₀ γ hA hγ h8 => ?_⟩
  obtain ⟨κ₁, ε₀, Pm, C₀, hκ, hε₀, hPm, hC₀, hY⟩ := hY A₀ γ hA hγ h8
  refine ⟨κ₁, ε₀ / 2, Pm, C₀, hκ, by positivity, hPm, hC₀, fun Q L _ _ d cb hd hcb s hs x P₀ P ε hP₀ hP hε hε' hx => ?_⟩
  refine StV.out_of_sub hC₀.le fun D' hD' _ => ?_
  have : ∀ i, Finite (D' i) := fun i => (hD' i).to_subtype
  have : Finite (StV.subS s D').Om := (inferInstance : Finite (∀ i : s.I, ↥(D' i)))
  obtain ⟨x', hx', e⟩ := StV.fin_data hε (StV.subV D' x) (StV.subV_ok D' hx)
  have h1 := hY Q L d cb hd hcb (StV.subS s D') hs x' P₀ P (2 * ε) hP₀ hP (by linarith) (by linarith) hx'
  rw [e] at h1
  exact h1

end

end PaperLean

#print axioms PaperLean.partsMeas
#print axioms PaperLean.nbFin
#print axioms PaperLean.stepIntegralV
