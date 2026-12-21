import PaperSer
import PaperNetProof
import PaperPolyProof

/-!
# Proof of `SeriesStep`: from Taylor coefficients to the data of the step integral

The statement is that of the module `PaperSer`; `SteinerRed` is a hypothesis inside the statement. Steps:
1. exponents: support `sp`, order `dg`, monomials `mo` (linear bound `mo_lin`), the exponents of order 1 and 2 (`low`, `quad`), series with a geometric bound sorted by the supports (`sum_supp`);
2. `nets`: one network for every cube and every set of labels, one graph for every set of cubes;
3. the vertices `Vv` with the bounds `vv`, sorted by the set of cubes of the network: bound, measurability, locality, `Vv_total` (they add up to the series), `vv_sum` (the sum over the sets that contain a given cube);
4. `low_sum` (the terms of order 1 and 2), `core`, `termBd` (the numbers);
5. `seriesStep`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Finset MeasureTheory Matrix
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

namespace SeP

variable {Q L : Type} [Fintype Q] [Fintype L]

/-! ## exponents -/

/-- the support of an exponent. -/
abbrev sp (α : L → ℕ) : Finset L := univ.filter fun u => α u ≠ 0

/-- the order of an exponent. -/
abbrev dg (α : L → ℕ) : ℕ := ∑ u, α u

/-- the monomial. -/
def mo (y : L → ℝ) (α : L → ℕ) : ℝ := ∏ u, y u ^ α u

theorem mem_sp {α : L → ℕ} {u : L} : u ∈ sp α ↔ α u ≠ 0 := by simp [sp]

theorem sp_ne {α : L → ℕ} (h : α ≠ 0) : (sp α).Nonempty := by
  obtain ⟨u, hu⟩ := Function.ne_iff.1 h
  exact ⟨u, mem_sp.2 hu⟩

theorem sp_le (α : L → ℕ) : (sp α).card ≤ dg α := by
  rw [Finset.card_eq_sum_ones]
  calc ∑ u ∈ sp α, 1 ≤ ∑ u ∈ sp α, α u := Finset.sum_le_sum fun u hu => Nat.one_le_iff_ne_zero.2 (mem_sp.1 hu)
    _ ≤ dg α := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

theorem dg_pos {α : L → ℕ} (h : α ≠ 0) : 1 ≤ dg α := (Finset.card_pos.2 (sp_ne h)).trans_le (sp_le α)

/-- take one power out. -/
theorem peel {α : L → ℕ} {u : L} (hu : α u ≠ 0) : ∃ β : L → ℕ, α = Pi.single u 1 + β := by
  refine ⟨α - Pi.single u 1, ?_⟩
  funext v
  by_cases h : v = u
  · subst h; simp; omega
  · simp [h]

theorem dg_single (u : L) : dg (Pi.single u 1 : L → ℕ) = 1 := by
  simp [dg]

theorem dg_add (α β : L → ℕ) : dg (α + β) = dg α + dg β := by simp [dg, Finset.sum_add_distrib]

theorem dg_ex1 (u : L) : dg (ex1 u) = 1 := dg_single u
theorem dg_ex2 (u u' : L) : dg (ex2 u u') = 2 := by rw [ex2, dg_add, dg_single, dg_single]

theorem ne_of_dg {α : L → ℕ} (h : 1 ≤ dg α) : α ≠ 0 := by
  rintro rfl; simp [dg] at h

/-- the exponents of order 1 and 2. -/
theorem low {α : L → ℕ} (h : α ≠ 0) (h3 : ¬ 3 ≤ dg α) : (∃ u, α = ex1 u) ∨ ∃ u u', α = ex2 u u' := by
  obtain ⟨u, hu⟩ := Function.ne_iff.1 h
  obtain ⟨β, hβ⟩ := peel hu
  by_cases h0 : β = 0
  · exact Or.inl ⟨u, by rw [hβ, h0, add_zero]; rfl⟩
  · obtain ⟨u', hu'⟩ := Function.ne_iff.1 h0
    obtain ⟨γ, hγ⟩ := peel hu'
    by_cases h1 : γ = 0
    · exact Or.inr ⟨u, u', by rw [hβ, hγ, h1, add_zero]; rfl⟩
    · have h2 := dg_pos h1
      rw [hβ, dg_add, hγ, dg_add, dg_single, dg_single] at h3
      omega

theorem mo_add (y : L → ℝ) (α β : L → ℕ) : mo y (α + β) = mo y α * mo y β := by
  simp [mo, pow_add, Finset.prod_mul_distrib]

theorem mo_single (y : L → ℝ) (u : L) : mo y (Pi.single u 1) = y u := by
  rw [mo, Finset.prod_eq_single u]
  · simp
  · intro v _ hv; simp [hv]
  · intro h; exact absurd (Finset.mem_univ u) h

theorem mo_ex1 (y : L → ℝ) (u : L) : mo y (ex1 u) = y u := mo_single y u
theorem mo_ex2 (y : L → ℝ) (u u' : L) : mo y (ex2 u u') = y u * y u' := by rw [ex2, mo_add, mo_single, mo_single]

theorem mo_reads (α : L → ℕ) {y y' : L → ℝ} (h : ∀ u ∈ sp α, y u = y' u) : mo y α = mo y' α := by
  refine Finset.prod_congr rfl fun u _ => ?_
  by_cases hu : α u = 0
  · rw [hu, pow_zero, pow_zero]
  · rw [h u (mem_sp.2 hu)]

theorem mo_meas (α : L → ℕ) : Measurable fun y : L → ℝ => mo y α :=
  Finset.measurable_prod _ fun u _ => (measurable_pi_apply u).pow_const _

theorem mo_le {P : ℝ} {α : L → ℕ} {y : L → ℝ} (hy : ∀ u ∈ sp α, |y u| ≤ P) : |mo y α| ≤ P ^ dg α := by
  rw [mo, Finset.abs_prod, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun u _ => abs_nonneg _) fun u _ => ?_
  rw [abs_pow]
  by_cases hu : α u = 0
  · rw [hu, pow_zero, pow_zero]
  · exact pow_le_pow_left₀ (abs_nonneg _) (hy u (mem_sp.2 hu)) _

/-- a monomial vanishes at `0`: linear bound. -/
theorem mo_lin {P : ℝ} (hP : 0 ≤ P) {α : L → ℕ} (h : α ≠ 0) {y : L → ℝ} (hy : ∀ u ∈ sp α, |y u| ≤ P) :
    |mo y α| ≤ P ^ (dg α - 1) * ∑ u ∈ sp α, |y u| := by
  obtain ⟨u, hu⟩ := Function.ne_iff.1 h
  obtain ⟨β, hβ⟩ := peel hu
  have h1 : |mo y β| ≤ P ^ dg β := mo_le fun v hv => hy v <| mem_sp.2 <| by
    have := mem_sp.1 hv
    rw [hβ]; simp only [Pi.add_apply]; omega
  have h2 : dg α - 1 = dg β := by rw [hβ, dg_add, dg_single]; omega
  have h3 : mo y α = y u * mo y β := by rw [hβ, mo_add, mo_single]
  rw [h2, h3, abs_mul, mul_comm]
  exact mul_le_mul h1 (Finset.single_le_sum (f := fun u => |y u|) (fun v _ => abs_nonneg _) (mem_sp.2 hu)) (abs_nonneg _) (pow_nonneg hP _)

theorem ex1_inj : Function.Injective (ex1 : L → L → ℕ) := by
  intro u v h
  have := congrFun h u
  by_contra hn
  simp [ex1, hn] at this

theorem ex2_comm (u u' : L) : ex2 u u' = ex2 u' u := add_comm _ _

theorem ex2_iff {u u' a b : L} : ex2 u u' = ex2 a b ↔ (u = a ∧ u' = b) ∨ (u = b ∧ u' = a) := by
  constructor
  · intro h
    have h1 := congrFun h u
    have h2 := congrFun h u'
    have h3 := congrFun h a
    have h4 := congrFun h b
    simp only [ex2, Pi.add_apply, Pi.single_apply] at h1 h2 h3 h4
    by_cases e1 : u = a
    · subst e1
      by_cases e2 : u' = b
      · exact Or.inl ⟨rfl, e2⟩
      · exfalso
        by_cases e3 : u = b
        · subst e3
          simp [Ne.symm e2] at h1 h2 h3 h4
        · by_cases e4 : u = u'
          · subst e4
            simp [e3] at h1
          · simp [Ne.symm e4, e2] at h2
    · by_cases e2 : u = b
      · subst e2
        refine Or.inr ⟨rfl, ?_⟩
        by_contra e3
        by_cases e4 : u = u'
        · subst e4
          simp [e1] at h1
        · simp [Ne.symm e4, e3] at h2
      · exfalso
        simp [e1, e2] at h1
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact ex2_comm _ _

/-- a quadratic form as a sum over the exponents of order 2. -/
theorem quad (g : (L → ℕ) → ℂ) :
    1 / 2 * ∑ u, ∑ u', (if u = u' then (2 : ℂ) else 1) * g (ex2 u u') = ∑ α ∈ univ.image (fun p : L × L => ex2 p.1 p.2), g α := by
  rw [← Fintype.sum_prod_type' (f := fun u u' : L => (if u = u' then (2 : ℂ) else 1) * g (ex2 u u')),
    ← Finset.sum_fiberwise_of_maps_to (s := univ) (t := univ.image (fun p : L × L => ex2 p.1 p.2)) (g := fun p : L × L => ex2 p.1 p.2)
      fun p _ => Finset.mem_image_of_mem _ (Finset.mem_univ p), Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  obtain ⟨⟨a, b⟩, -, rfl⟩ := Finset.mem_image.1 hα
  have h1 : (univ.filter fun p : L × L => ex2 p.1 p.2 = ex2 a b) = {(a, b), (b, a)} := by
    ext ⟨u, u'⟩
    simp [ex2_iff]
  dsimp only
  rw [h1]
  by_cases h : a = b
  · subst h; simp
  · rw [Finset.sum_pair (by simp [h, Ne.symm h])]
    simp only [ite_eq_right h, ite_eq_right (Ne.symm h), ex2_comm b a]
    ring

/-- series with a geometric bound, sorted by the supports. -/
theorem sum_supp (K : Finset L → ℝ) :
    HasSum (fun α : L → ℕ => if α = 0 then 0 else K (sp α) * (1 / 2) ^ dg α) (∑ S ∈ univ.filter (fun S : Finset L => S.Nonempty), K S) := by
  have h1 : ∀ S : Finset L, HasSum (fun α : L → ℕ => K S * if ∀ u, α u ≠ 0 ↔ u ∈ S then (1 / 2 : ℝ) ^ ∑ u, α u else 0) (K S) := fun S => by
    have h := (NeP.supp_sum S (θ := 1 / 2) (by norm_num) (by norm_num)).mul_left (K S)
    norm_num at h ⊢
    exact h
  refine (hasSum_sum fun S (_ : S ∈ univ.filter (fun S : Finset L => S.Nonempty)) => h1 S).congr_fun fun α => ?_
  have h2 : ∀ S : Finset L, (∀ u, α u ≠ 0 ↔ u ∈ S) ↔ sp α = S := fun S => by
    constructor
    · intro h; ext u; rw [mem_sp, h]
    · rintro rfl u; exact mem_sp.symm
  simp_rw [h2, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq]
  by_cases h : α = 0
  · subst h
    simp [sp]
  · rw [ite_eq_right h, ite_eq_left (Finset.mem_filter.2 ⟨Finset.mem_univ _, sp_ne h⟩)]

/-! ## networks -/

/-- one network for every cube and every set of labels, one graph for every set of cubes. -/
theorem nets (hSt : SteinerRed) {d : Q → Q → ℕ} (cb : L → Q) (hQ : Cubes Q d) : ∃ (A : Q → Finset L → Finset Q) (G : Finset Q → Finset (Q × Q)),
    (∀ q S, q ∈ A q S ∧ (∀ u ∈ S, cb u ∈ A q S) ∧ (∀ a ∈ A q S, d q a ≤ netp d (fun u : L => {cb u}) q S) ∧ (A q S).card ≤ 2 * S.card + 1 ∧
      ∑ e ∈ G (A q S), d e.1 e.2 ≤ netp d (fun u : L => {cb u}) q S) ∧
    ∀ B : Finset Q, B.Nonempty → (∀ q ∈ B, ∀ q' ∈ B, Relation.ReflTransGen (fun u v => (u, v) ∈ G B ∨ (v, u) ∈ G B) q q') ∧ (G B).card ≤ B.card := by
  have h0 := fun q (S : Finset L) => hSt d (fun u : L => ({cb u} : Finset Q)) hQ (fun u => Finset.singleton_nonempty _) q S
  choose G A h1 h2 h3 h4 h5 h6 using h0
  have hG : ∀ B : Finset Q, B.Nonempty → ∃ G' : Finset (Q × Q), (∀ q ∈ B, ∀ q' ∈ B, Relation.ReflTransGen (fun u v => (u, v) ∈ G' ∨ (v, u) ∈ G') q q') ∧ G'.card ≤ B.card ∧
      ∀ q S, A q S = B → ∑ e ∈ G', d e.1 e.2 ≤ netp d (fun u : L => {cb u}) q S := by
    intro B hB
    by_cases h : ∃ p : Q × Finset L, A p.1 p.2 = B
    · have hne : (univ.filter fun p : Q × Finset L => A p.1 p.2 = B).Nonempty := by
        obtain ⟨p, hp⟩ := h
        exact ⟨p, Finset.mem_filter.2 ⟨Finset.mem_univ _, hp⟩⟩
      obtain ⟨p, hp, hmin⟩ := Finset.exists_min_image _ (fun p : Q × Finset L => netp d (fun u : L => {cb u}) p.1 p.2) hne
      have hp' := (Finset.mem_filter.1 hp).2
      refine ⟨G p.1 p.2, fun q hq q' hq' => ?_, hp' ▸ h5 p.1 p.2, fun q S hS => (h4 p.1 p.2).trans (hmin (q, S) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hS⟩))⟩
      rw [← hp'] at hq hq'
      exact (NmP.Conn.symm (h3 p.1 p.2 q hq)).trans (h3 p.1 p.2 q' hq')
    · obtain ⟨q₀, hq₀⟩ := hB
      have hs : ∀ q ∈ B, (q₀, q) ∈ B.image fun q => (q₀, q) := fun q hq => Finset.mem_image_of_mem _ hq
      refine ⟨B.image fun q => (q₀, q), fun q hq q' hq' => ?_, Finset.card_image_le, fun q S hS => absurd ⟨(q, S), hS⟩ h⟩
      exact Relation.ReflTransGen.trans (b := q₀) (Relation.ReflTransGen.single (Or.inr (hs q hq))) (Relation.ReflTransGen.single (Or.inl (hs q' hq')))
  choose! G' g1 g2 g3 using hG
  refine ⟨A, G', fun q S => ⟨h1 q S, fun u hu => ?_, fun a ha => (NeP.dist_le hQ _ _ le_rfl q a (h3 q S a ha)).trans (h4 q S), h6 q S, g3 _ ⟨q, h1 q S⟩ q S rfl⟩, fun B hB => ⟨g1 B hB, g2 B hB⟩⟩
  obtain ⟨z, hz, hz'⟩ := h2 q S u hu
  rwa [Finset.mem_singleton.1 hz] at hz'

/-! ## the vertices -/

/-- the window of a set of cubes. -/
def wd (cb : L → Q) (P : ℝ) (y : L → ℝ) (B : Finset Q) : ℝ := if ∀ u ∈ labs cb B, |y u| ≤ P then 1 else 0

variable {s : Sys Q}

/-- one term of a vertex, and its bound. -/
def Vt (A : Q → Finset L → Finset Q) (cb : L → Q) (P : ℝ) (c : Finset s.I → Q → (L → ℕ) → s.Om → ℂ) (B : Finset Q) (T : Finset s.I) (y : L → ℝ) (ω : s.Om) (q : Q) (α : L → ℕ) : ℂ :=
  if α ≠ 0 ∧ A q (sp α) = B then c T q α ω * ((wd cb P y B * mo y α : ℝ) : ℂ) else 0
def vt (A : Q → Finset L → Finset Q) (P : ℝ) (b : Finset s.I → Q → (L → ℕ) → ℝ) (B : Finset Q) (T : Finset s.I) (q : Q) (α : L → ℕ) : ℝ :=
  if α ≠ 0 ∧ A q (sp α) = B then b T q α * P ^ (dg α - 1) else 0

/-- the vertices, sorted by the networks, and their bounds. -/
def Vv (A : Q → Finset L → Finset Q) (cb : L → Q) (P : ℝ) (c : Finset s.I → Q → (L → ℕ) → s.Om → ℂ) (B : Finset Q) (T : Finset s.I) (y : L → ℝ) (ω : s.Om) : ℂ :=
  ∑ q, ∑' α, Vt A cb P c B T y ω q α
def vv (A : Q → Finset L → Finset Q) (P : ℝ) (b : Finset s.I → Q → (L → ℕ) → ℝ) (B : Finset Q) (T : Finset s.I) : ℝ := ∑ q, ∑' α, vt A P b B T q α

variable {A : Q → Finset L → Finset Q} {cb : L → Q} {P D : ℝ} {c : Finset s.I → Q → (L → ℕ) → s.Om → ℂ} {b : Finset s.I → Q → (L → ℕ) → ℝ}

theorem wd_nonneg (y : L → ℝ) (B : Finset Q) : 0 ≤ wd cb P y B := by unfold wd; split_ifs <;> norm_num
theorem wd_le (y : L → ℝ) (B : Finset Q) : wd cb P y B ≤ 1 := by unfold wd; split_ifs <;> norm_num

theorem mem_labs {B : Finset Q} {u : L} : u ∈ labs cb B ↔ cb u ∈ B := by simp [labs]

theorem sp_labs (hA : ∀ q S, ∀ u ∈ S, cb u ∈ A q S) {q : Q} {α : L → ℕ} {B : Finset Q} (h : A q (sp α) = B) : sp α ⊆ labs cb B := fun u hu => by
  rw [mem_labs, ← h]; exact hA q _ u hu

theorem vt_nonneg (hP : 1 ≤ P) (hb : ∀ T q α, 0 ≤ b T q α) (B : Finset Q) (T : Finset s.I) (q : Q) (α : L → ℕ) : 0 ≤ vt A P b B T q α := by
  unfold vt; split_ifs
  · exact mul_nonneg (hb _ _ _) (pow_nonneg (zero_le_one.trans hP) _)
  · exact le_rfl

theorem maj_sum (D : ℝ) : Summable fun α : L → ℕ => if α = 0 then 0 else D * (1 / 2 : ℝ) ^ dg α := (sum_supp fun _ : Finset L => D).summable

theorem vt_sum (hP : 1 ≤ P) (hb : ∀ T q α, 0 ≤ b T q α) (hs : ∀ T q α, α ≠ 0 → b T q α * P ^ dg α ≤ D * (1 / 2) ^ dg α) (B : Finset Q) (T : Finset s.I) (q : Q) :
    Summable (vt A P b B T q) := by
  refine Summable.of_nonneg_of_le (vt_nonneg hP hb B T q) (fun α => ?_) (maj_sum D)
  unfold vt
  by_cases h : α = 0
  · simp [h]
  · rw [ite_eq_right h]
    have h1 := hs T q α h
    have h2 : b T q α * P ^ (dg α - 1) ≤ b T q α * P ^ dg α := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hP (Nat.sub_le _ _)) (hb _ _ _)
    split_ifs
    · exact h2.trans h1
    · exact (mul_nonneg (hb _ _ _) (pow_nonneg (zero_le_one.trans hP) _)).trans h1

theorem Vt_le (hA : ∀ q S, ∀ u ∈ S, cb u ∈ A q S) (hP : 1 ≤ P) (hb : ∀ T q α, 0 ≤ b T q α) (hc : ∀ T q α ω, ‖c T q α ω‖ ≤ b T q α) (B : Finset Q) (T : Finset s.I) (y : L → ℝ) (ω : s.Om) (q : Q) (α : L → ℕ) :
    ‖Vt A cb P c B T y ω q α‖ ≤ vt A P b B T q α * ∑ u ∈ labs cb B, |y u| := by
  have hP0 : 0 ≤ P := zero_le_one.trans hP
  unfold Vt vt
  split_ifs with h
  · obtain ⟨h1, h2⟩ := h
    have hsum : 0 ≤ ∑ u ∈ labs cb B, |y u| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, mul_assoc]
    refine mul_le_mul (hc _ _ _ _) ?_ (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (hb _ _ _)
    by_cases hw : ∀ u ∈ labs cb B, |y u| ≤ P
    · have e1 : wd cb P y B = 1 := by unfold wd; rw [ite_eq_left hw]
      rw [e1, abs_one, one_mul]
      refine (mo_lin hP0 h1 fun u hu => hw u (sp_labs hA h2 hu)).trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hP0 _))
      exact Finset.sum_le_sum_of_subset_of_nonneg (sp_labs hA h2) fun _ _ _ => abs_nonneg _
    · have e1 : wd cb P y B = 0 := by unfold wd; rw [ite_eq_right hw]
      rw [e1, abs_zero, zero_mul]
      exact mul_nonneg (pow_nonneg hP0 _) hsum
  · rw [norm_zero, zero_mul]

section
variable (hA : ∀ q S, ∀ u ∈ S, cb u ∈ A q S) (hP : 1 ≤ P) (hb : ∀ T q α, 0 ≤ b T q α) (hc : ∀ T q α ω, ‖c T q α ω‖ ≤ b T q α)
  (hs : ∀ T q α, α ≠ 0 → b T q α * P ^ dg α ≤ D * (1 / 2) ^ dg α)
include hA hP hb hc hs

theorem Vt_norm_sum (B : Finset Q) (T : Finset s.I) (y : L → ℝ) (ω : s.Om) (q : Q) : Summable fun α => ‖Vt A cb P c B T y ω q α‖ :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (Vt_le hA hP hb hc B T y ω q) ((vt_sum hP hb hs B T q).mul_right _)

theorem Vt_sum (B : Finset Q) (T : Finset s.I) (y : L → ℝ) (ω : s.Om) (q : Q) : Summable fun α => Vt A cb P c B T y ω q α :=
  (Vt_norm_sum hA hP hb hc hs B T y ω q).of_norm

theorem Vv_le (B : Finset Q) (T : Finset s.I) (y : L → ℝ) (ω : s.Om) : ‖Vv A cb P c B T y ω‖ ≤ vv A P b B T * ∑ u ∈ labs cb B, |y u| := by
  unfold Vv vv
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ => ?_)
  rw [← tsum_mul_right]
  exact (norm_tsum_le_tsum_norm (Vt_norm_sum hA hP hb hc hs B T y ω q)).trans
    ((Vt_norm_sum hA hP hb hc hs B T y ω q).tsum_le_tsum (Vt_le hA hP hb hc B T y ω q) ((vt_sum hP hb hs B T q).mul_right _))

theorem Vv_meas (B : Finset Q) (T : Finset s.I) (ω : s.Om) : Measurable fun y => Vv A cb P c B T y ω := by
  refine Finset.measurable_sum _ fun q _ => ?_
  refine measurable_of_tendsto_metrizable' (Filter.atTop : Filter (Finset (L → ℕ))) (f := fun J y => ∑ α ∈ J, Vt A cb P c B T y ω q α) (fun J => ?_)
    (tendsto_pi_nhds.2 fun y => (Vt_sum hA hP hb hc hs B T y ω q).hasSum)
  refine Finset.measurable_sum _ fun α _ => ?_
  have hw : Measurable fun y : L → ℝ => wd cb P y B := by
    unfold wd
    refine Measurable.ite ?_ measurable_const measurable_const
    have e : {y : L → ℝ | ∀ u ∈ labs cb B, |y u| ≤ P} = ⋂ u ∈ labs cb B, {y : L → ℝ | |y u| ≤ P} := by ext y; simp
    rw [e]
    exact Finset.measurableSet_biInter _ fun u _ => measurableSet_le (measurable_pi_apply u).abs measurable_const
  unfold Vt
  split_ifs
  · exact (Complex.measurable_ofReal.comp (hw.mul (mo_meas α))).const_mul _
  · exact measurable_const

theorem Vv_nonneg (B : Finset Q) (T : Finset s.I) : 0 ≤ vv A P b B T :=
  Finset.sum_nonneg fun q _ => tsum_nonneg (vt_nonneg hP hb B T q)

/-- the vertices add up to the series. -/
theorem Vv_total {y : L → ℝ} (hy : ∀ u, |y u| ≤ P) (ω : s.Om) (q : Q) : HasSum (fun α : L → ℕ => if α = 0 then 0 else (∑ T, c T q α ω) * ((mo y α : ℝ) : ℂ))
    (∑ B, ∑ T, ∑' α, Vt A cb P c B T y ω q α) := by
  refine (hasSum_sum fun B (_ : B ∈ univ) => hasSum_sum fun T (_ : T ∈ univ) => (Vt_sum hA hP hb hc hs B T y ω q).hasSum).congr_fun fun α => ?_
  have e1 : ∀ B, wd cb P y B = 1 := fun B => by unfold wd; rw [ite_eq_left fun u _ => hy u]
  unfold Vt
  by_cases h : α = 0
  · simp [h]
  · simp only [e1, one_mul, h, ne_eq, not_false_eq_true, true_and, ite_false]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [Finset.sum_mul]

end

theorem Vv_local (hA : ∀ q S, ∀ u ∈ S, cb u ∈ A q S) (B : Finset Q) (T : Finset s.I) (ω : s.Om) : ReadsL (labs cb B) fun y => Vv A cb P c B T y ω := by
  intro y y' h
  have hw : wd cb P y B = wd cb P y' B := by
    unfold wd
    congr 1
    refine propext (forall₂_congr fun u hu => ?_)
    rw [h u hu]
  refine Finset.sum_congr rfl fun q _ => tsum_congr fun α => ?_
  unfold Vt
  split_ifs with h1
  · rw [hw, mo_reads α fun u hu => h u (sp_labs hA h1.2 hu)]
  · rfl

theorem Vv_reads (hr : ∀ T q α, s.Reads T (c T q α)) (B : Finset Q) (T : Finset s.I) (y : L → ℝ) : s.Reads T (Vv A cb P c B T y) := by
  intro ω ω' h
  refine Finset.sum_congr rfl fun q _ => tsum_congr fun α => ?_
  unfold Vt
  rw [hr T q α ω ω' h]

/-- the sum of the bounds of the vertices whose network passes through a given cube. -/
theorem vv_sum {d : Q → Q → ℕ} (hQ : Cubes Q d) {γ κ₁ lam J : ℝ} (hγ : 0 < γ) (hκ : 0 < κ₁) (hLip : s.Lip d 1 γ) {len : Finset Q → ℕ} {q₀ : Finset Q → Q}
    (hA : ∀ q S, q ∈ A q S ∧ (∀ u ∈ S, cb u ∈ A q S) ∧ (∀ a ∈ A q S, d q a ≤ netp d (fun u : L => {cb u}) q S) ∧ (A q S).card ≤ 2 * S.card + 1 ∧
      len (A q S) ≤ netp d (fun u : L => {cb u}) q S) (hq₀ : ∀ B : Finset Q, B.Nonempty → q₀ B ∈ B)
    (hP : 1 ≤ P) (hb : ∀ T q α, 0 ≤ b T q α) (hD : 0 ≤ D) (hs : ∀ T q α, α ≠ 0 → b T q α * P ^ dg α ≤ D * (1 / 2) ^ dg α) (hlam : 0 ≤ lam)
    (hdec : ∀ q α, α ≠ 0 → (∑ T, s.wt q T * b T q α) * P ^ dg α * Real.exp (κ₁ * (2 * ((sp α).card : ℝ) + 1) + 3 * γ * (netp d (fun u : L => {cb u}) q (sp α) : ℝ)) ≤
      D * (1 / 2) ^ dg α * (lam ^ (sp α).card * Real.exp (-γ * (netp d (fun u : L => {cb u}) q (sp α) : ℝ))))
    (hJ : ∀ q, ∑ S ∈ (univ : Finset (Finset L)).filter (fun S => S.Nonempty), lam ^ S.card * Real.exp (-(γ / 2) * (netp d (fun u : L => {cb u}) q S : ℝ)) ≤ J) (x : Q) :
    ∑ B ∈ univ.filter (fun B : Finset Q => x ∈ B), P * (∑ T, s.wt (q₀ B) T * vv A P b B T) * Real.exp (κ₁ * (B.card : ℝ) + 2 * γ * (len B : ℝ)) ≤ D * J * ToP.Ssh (γ / 2) := by
  have hP0 : 0 ≤ P := zero_le_one.trans hP
  set n : Q → Finset L → ℕ := fun q S => netp d (fun u : L => {cb u}) q S with hn
  -- the sum over `q` outside
  have e1 : ∑ B ∈ univ.filter (fun B : Finset Q => x ∈ B), P * (∑ T, s.wt (q₀ B) T * vv A P b B T) * Real.exp (κ₁ * (B.card : ℝ) + 2 * γ * (len B : ℝ)) =
      ∑ q, ∑ B ∈ univ.filter (fun B : Finset Q => x ∈ B), ∑ T, (P * s.wt (q₀ B) T * Real.exp (κ₁ * (B.card : ℝ) + 2 * γ * (len B : ℝ))) * ∑' α, vt A P b B T q α := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [← Finset.mul_sum]
    unfold vv
    ring
  rw [e1]
  have key : ∀ q, ∑ B ∈ univ.filter (fun B : Finset Q => x ∈ B), ∑ T, (P * s.wt (q₀ B) T * Real.exp (κ₁ * (B.card : ℝ) + 2 * γ * (len B : ℝ))) * ∑' α, vt A P b B T q α ≤
      D * J * Real.exp (-(γ / 2) * (d x q : ℝ)) := by
    intro q
    have h1 := hasSum_sum fun B (_ : B ∈ univ.filter (fun B : Finset Q => x ∈ B)) => hasSum_sum fun T (_ : T ∈ univ) =>
      ((vt_sum (A := A) hP hb hs B T q).hasSum.mul_left (P * s.wt (q₀ B) T * Real.exp (κ₁ * (B.card : ℝ) + 2 * γ * (len B : ℝ))))
    have h2 := (sum_supp (L := L) fun S => lam ^ S.card * Real.exp (-(γ / 2) * (n q S : ℝ))).mul_left (D * Real.exp (-(γ / 2) * (d x q : ℝ)))
    refine (hasSum_le (fun α => ?_) h1 h2).trans ?_
    · by_cases h : α = 0
      · simp [h, vt]
      · rw [ite_eq_right h]
        have hrhs : 0 ≤ D * Real.exp (-(γ / 2) * (d x q : ℝ)) * (lam ^ (sp α).card * Real.exp (-(γ / 2) * (n q (sp α) : ℝ)) * (1 / 2) ^ dg α) := by positivity
        by_cases hx : x ∈ A q (sp α)
        · set B₀ := A q (sp α) with hB₀
          obtain ⟨a1, a2, a3, a4, a5⟩ := hA q (sp α)
          have e2 : ∑ B ∈ univ.filter (fun B : Finset Q => x ∈ B), ∑ T, (P * s.wt (q₀ B) T * Real.exp (κ₁ * (B.card : ℝ) + 2 * γ * (len B : ℝ))) * vt A P b B T q α =
              ∑ T, (P * s.wt (q₀ B₀) T * Real.exp (κ₁ * (B₀.card : ℝ) + 2 * γ * (len B₀ : ℝ))) * (b T q α * P ^ (dg α - 1)) := by
            rw [Finset.sum_eq_single_of_mem B₀ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩)]
            · refine Finset.sum_congr rfl fun T _ => ?_
              unfold vt; rw [ite_eq_left ⟨h, rfl⟩]
            · intro B _ hB
              refine Finset.sum_eq_zero fun T _ => ?_
              unfold vt; rw [ite_eq_right fun hh => hB hh.2.symm, mul_zero]
          rw [e2]
          have hq0 : d q (q₀ B₀) ≤ n q (sp α) := a3 _ (hq₀ B₀ ⟨q, a1⟩)
          have hq0' : (d (q₀ B₀) q : ℝ) ≤ n q (sp α) := by rw [hQ.symm]; exact_mod_cast hq0
          have hxq : (d x q : ℝ) ≤ n q (sp α) := by rw [hQ.symm]; exact_mod_cast a3 x hx
          have ha4 : (B₀.card : ℝ) ≤ 2 * ((sp α).card : ℝ) + 1 := by exact_mod_cast a4
          have ha5 : (len B₀ : ℝ) ≤ n q (sp α) := by exact_mod_cast a5
          have hpow : P * P ^ (dg α - 1) = P ^ dg α := by
            rw [← pow_succ', Nat.sub_add_cancel (dg_pos h)]
          have hE : Real.exp (γ * (d (q₀ B₀) q : ℝ)) * Real.exp (κ₁ * (B₀.card : ℝ) + 2 * γ * (len B₀ : ℝ)) ≤ Real.exp (κ₁ * (2 * ((sp α).card : ℝ) + 1) + 3 * γ * (n q (sp α) : ℝ)) := by
            rw [← Real.exp_add]
            refine Real.exp_le_exp.2 ?_
            nlinarith [mul_le_mul_of_nonneg_left hq0' hγ.le, mul_le_mul_of_nonneg_left ha4 hκ.le, mul_le_mul_of_nonneg_left ha5 hγ.le]
          have hsw : 0 ≤ ∑ T, s.wt q T * b T q α := Finset.sum_nonneg fun T _ => mul_nonneg (zero_le_one.trans (s.one_le q T)) (hb _ _ _)
          calc ∑ T, (P * s.wt (q₀ B₀) T * Real.exp (κ₁ * (B₀.card : ℝ) + 2 * γ * (len B₀ : ℝ))) * (b T q α * P ^ (dg α - 1))
              = ∑ T, (s.wt (q₀ B₀) T * b T q α) * (P ^ dg α * Real.exp (κ₁ * (B₀.card : ℝ) + 2 * γ * (len B₀ : ℝ))) := Finset.sum_congr rfl fun T _ => by rw [← hpow]; ring
            _ ≤ ∑ T, (Real.exp (γ * (d (q₀ B₀) q : ℝ)) * (s.wt q T * b T q α)) * (P ^ dg α * Real.exp (κ₁ * (B₀.card : ℝ) + 2 * γ * (len B₀ : ℝ))) := by
                refine Finset.sum_le_sum fun T _ => mul_le_mul_of_nonneg_right ?_ (by positivity)
                have := hLip (q₀ B₀) q T
                rw [one_mul] at this
                rw [← mul_assoc]
                exact mul_le_mul_of_nonneg_right this (hb _ _ _)
            _ = (∑ T, s.wt q T * b T q α) * P ^ dg α * (Real.exp (γ * (d (q₀ B₀) q : ℝ)) * Real.exp (κ₁ * (B₀.card : ℝ) + 2 * γ * (len B₀ : ℝ))) := by
                rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
            _ ≤ (∑ T, s.wt q T * b T q α) * P ^ dg α * Real.exp (κ₁ * (2 * ((sp α).card : ℝ) + 1) + 3 * γ * (n q (sp α) : ℝ)) := mul_le_mul_of_nonneg_left hE (by positivity)
            _ ≤ D * (1 / 2) ^ dg α * (lam ^ (sp α).card * Real.exp (-γ * (n q (sp α) : ℝ))) := hdec q α h
            _ ≤ D * (1 / 2) ^ dg α * (lam ^ (sp α).card * (Real.exp (-(γ / 2) * (d x q : ℝ)) * Real.exp (-(γ / 2) * (n q (sp α) : ℝ)))) := by
                refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hlam _)) (by positivity)
                rw [← Real.exp_add]
                refine Real.exp_le_exp.2 ?_
                nlinarith [mul_le_mul_of_nonneg_left hxq hγ.le]
            _ = _ := by ring
        · refine le_trans (le_of_eq ?_) hrhs
          refine Finset.sum_eq_zero fun B hB => Finset.sum_eq_zero fun T _ => ?_
          unfold vt
          rw [ite_eq_right, mul_zero]
          rintro ⟨-, h3⟩
          exact hx (h3 ▸ (Finset.mem_filter.1 hB).2)
    · calc D * Real.exp (-(γ / 2) * (d x q : ℝ)) * ∑ S ∈ univ.filter (fun S : Finset L => S.Nonempty), lam ^ S.card * Real.exp (-(γ / 2) * (n q S : ℝ))
          ≤ D * Real.exp (-(γ / 2) * (d x q : ℝ)) * J := mul_le_mul_of_nonneg_left (hJ q) (by positivity)
        _ = _ := by ring
  refine (Finset.sum_le_sum fun q _ => key q).trans ?_
  rw [← Finset.mul_sum]
  have hJ0 : 0 ≤ J := le_trans (Finset.sum_nonneg fun S _ => by positivity) (hJ x)
  exact mul_le_mul_of_nonneg_left (ToP.shell hQ (by positivity) x) (mul_nonneg hD hJ0)

/-! ## the terms of order 1 and 2 -/

theorem low_sum (g : (L → ℕ) → ℂ) : HasSum (fun α : L → ℕ => if α = 0 then 0 else if 3 ≤ dg α then 0 else g α)
    (∑ u, g (ex1 u) + 1 / 2 * ∑ u, ∑ u', (if u = u' then (2 : ℂ) else 1) * g (ex2 u u')) := by
  set F1 : Finset (L → ℕ) := univ.image ex1 with hF1
  set F2 : Finset (L → ℕ) := univ.image (fun p : L × L => ex2 p.1 p.2) with hF2
  have h1 : Disjoint F1 F2 := by
    rw [Finset.disjoint_left]
    intro α ha hb
    obtain ⟨u, -, rfl⟩ := Finset.mem_image.1 ha
    obtain ⟨p, -, hp⟩ := Finset.mem_image.1 hb
    have h := congrArg dg hp
    rw [dg_ex1, dg_ex2] at h
    omega
  have h2 : ∑ u, g (ex1 u) + 1 / 2 * ∑ u, ∑ u', (if u = u' then (2 : ℂ) else 1) * g (ex2 u u') =
      ∑ α ∈ F1 ∪ F2, if α = 0 then 0 else if 3 ≤ dg α then 0 else g α := by
    rw [quad, Finset.sum_union h1, hF1, Finset.sum_image fun u _ v _ h => ex1_inj h]
    congr 1
    · refine Finset.sum_congr rfl fun u _ => ?_
      have h3 := dg_ex1 u
      rw [ite_eq_right (ne_of_dg h3.ge), ite_eq_right (by omega)]
    · refine Finset.sum_congr rfl fun α hα => ?_
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hα
      have h3 := dg_ex2 p.1 p.2
      rw [ite_eq_right (ne_of_dg (by omega)), ite_eq_right (by omega)]
  rw [h2]
  refine hasSum_sum_of_ne_finset_zero fun α hα => ?_
  by_cases h : α = 0
  · rw [ite_eq_left h]
  · rw [ite_eq_right h]
    by_cases h3 : 3 ≤ dg α
    · rw [ite_eq_left h3]
    · exfalso
      refine hα (Finset.mem_union.2 ?_)
      rcases low h h3 with ⟨u, rfl⟩ | ⟨u, u', rfl⟩
      · exact Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ u))
      · exact Or.inr (Finset.mem_image.2 ⟨(u, u'), Finset.mem_univ _, rfl⟩)

/-! ## the numbers -/

/-- the powers of a term against a geometric weight. -/
theorem core {C₁ e P κ₁ lam : ℝ} (hC₁ : 1 ≤ C₁) (he : 0 < e) (hP : 1 ≤ P) (hκ : 0 < κ₁) (hlam : 1 ≤ lam) {k N : ℕ} (hk : k ≤ N) :
    C₁ ^ k * (C₁ * e) ^ N * P ^ N * Real.exp (κ₁ * (2 * (k : ℝ) + 1)) ≤
      Real.exp κ₁ * (2 * lam * C₁ ^ 2 * Real.exp (2 * κ₁) * (P * e)) ^ N * ((1 / 2) ^ N * (1 / lam) ^ k) := by
  have hE : 1 ≤ Real.exp (2 * κ₁) := Real.one_le_exp (by positivity)
  have hC0 : 0 < C₁ := by linarith
  have hP0 : 0 < P := by linarith
  have hl0 : 0 < lam := by linarith
  have h1 : (C₁ * Real.exp (2 * κ₁)) ^ k ≤ (C₁ * Real.exp (2 * κ₁)) ^ N := pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hC₁ hE) hk
  have h2 : 1 ≤ lam ^ N * (1 / lam) ^ k := by
    have : lam ^ k * (1 / lam) ^ k = 1 := by rw [← mul_pow, mul_one_div_cancel hl0.ne', one_pow]
    calc 1 = lam ^ k * (1 / lam) ^ k := this.symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hlam hk) (by positivity)
  have e1 : Real.exp (κ₁ * (2 * (k : ℝ) + 1)) = Real.exp κ₁ * Real.exp (2 * κ₁) ^ k := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
  have e2 : (2 * lam * C₁ ^ 2 * Real.exp (2 * κ₁) * (P * e)) ^ N * ((1 / 2) ^ N * (1 / lam) ^ k) =
      (C₁ * Real.exp (2 * κ₁)) ^ N * (C₁ * e * P) ^ N * (lam ^ N * (1 / lam) ^ k) := by
    have e3 : (2 * lam * C₁ ^ 2 * Real.exp (2 * κ₁) * (P * e)) ^ N * (1 / 2) ^ N = (C₁ * Real.exp (2 * κ₁)) ^ N * (C₁ * e * P) ^ N * lam ^ N := by
      rw [← mul_pow, ← mul_pow, ← mul_pow]; congr 1; ring
    rw [← mul_assoc, e3, mul_assoc]
  rw [mul_assoc (Real.exp κ₁), e2, e1]
  calc C₁ ^ k * (C₁ * e) ^ N * P ^ N * (Real.exp κ₁ * Real.exp (2 * κ₁) ^ k)
      = Real.exp κ₁ * ((C₁ * Real.exp (2 * κ₁)) ^ k * (C₁ * e * P) ^ N * 1) := by rw [mul_pow, mul_pow (C₁ * e)]; ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_right h1 (by positivity)) h2 zero_le_one (by positivity)) (Real.exp_pos _).le

/-- the bound of one term of the series, with the cost of the network. -/
theorem termBd {C₁ e P κ₁ lam γ gE B : ℝ} (hC₁ : 1 ≤ C₁) (he : 0 < e) (hP : 1 ≤ P) (hκ : 0 < κ₁) (hlam : 1 ≤ lam) (hγ : 0 < γ) (hgE : 16 * γ ≤ gE) (hB : 0 ≤ B)
    (hsm : 2 * lam * C₁ ^ 2 * Real.exp (2 * κ₁) * (P * e) ≤ 1) {k N n : ℕ} (hk : k ≤ N) (hN : 1 ≤ N) {w : ℝ}
    (hw : w ≤ (if 3 ≤ N then C₁ / e ^ 2 * C₁ ^ k * (C₁ * e) ^ N * Real.exp (-gE * (n : ℝ)) else 0) + B * C₁ ^ k * (C₁ * e) ^ N * Real.exp (-(4 * γ) * (n : ℝ))) :
    w * P ^ N * Real.exp (κ₁ * (2 * (k : ℝ) + 1) + 3 * γ * (n : ℝ)) ≤
      Real.exp κ₁ * (C₁ * (2 * lam * C₁ ^ 2 * Real.exp (2 * κ₁)) ^ 3 * (P ^ 3 * e) + 2 * lam * C₁ ^ 2 * Real.exp (2 * κ₁) * (B * P * e)) * (1 / 2) ^ N * ((1 / lam) ^ k * Real.exp (-γ * (n : ℝ))) := by
  have hC0 : 0 < C₁ := by linarith
  have hP0 : 0 < P := by linarith
  have hl0 : 0 < lam := by linarith
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  set La := 2 * lam * C₁ ^ 2 * Real.exp (2 * κ₁) with hLa
  have hLa0 : 0 < La := by positivity
  have hx0 : 0 ≤ La * (P * e) := by positivity
  have hcore := core hC₁ he hP hκ hlam hk
  rw [← hLa] at hcore
  set X := C₁ ^ k * (C₁ * e) ^ N * P ^ N * Real.exp (κ₁ * (2 * (k : ℝ) + 1)) with hX
  have hX0 : 0 ≤ X := by positivity
  set g := (1 / 2 : ℝ) ^ N * (1 / lam) ^ k with hg
  have hg0 : 0 ≤ g := by positivity
  have hW : X ≤ Real.exp κ₁ * (La * (P * e)) * g :=
    hcore.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_of_le_one hx0 hsm (by omega)) (Real.exp_pos _).le) hg0)
  have hexp : Real.exp (κ₁ * (2 * (k : ℝ) + 1) + 3 * γ * (n : ℝ)) = Real.exp (κ₁ * (2 * (k : ℝ) + 1)) * Real.exp (3 * γ * (n : ℝ)) := Real.exp_add _ _
  have hW2 : B * C₁ ^ k * (C₁ * e) ^ N * Real.exp (-(4 * γ) * (n : ℝ)) * P ^ N * Real.exp (κ₁ * (2 * (k : ℝ) + 1) + 3 * γ * (n : ℝ)) ≤
      Real.exp κ₁ * (La * (B * P * e)) * g * Real.exp (-γ * (n : ℝ)) := by
    have e3 : Real.exp (-(4 * γ) * (n : ℝ)) * Real.exp (3 * γ * (n : ℝ)) = Real.exp (-γ * (n : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
    calc _ = B * X * (Real.exp (-(4 * γ) * (n : ℝ)) * Real.exp (3 * γ * (n : ℝ))) := by rw [hexp, hX]; ring
      _ = B * X * Real.exp (-γ * (n : ℝ)) := by rw [e3]
      _ ≤ B * (Real.exp κ₁ * (La * (P * e)) * g) * Real.exp (-γ * (n : ℝ)) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hW hB) (Real.exp_pos _).le
      _ = _ := by ring
  have hE2 : (if 3 ≤ N then C₁ / e ^ 2 * C₁ ^ k * (C₁ * e) ^ N * Real.exp (-gE * (n : ℝ)) else 0) * P ^ N * Real.exp (κ₁ * (2 * (k : ℝ) + 1) + 3 * γ * (n : ℝ)) ≤
      Real.exp κ₁ * (C₁ * La ^ 3 * (P ^ 3 * e)) * g * Real.exp (-γ * (n : ℝ)) := by
    split_ifs with h3
    · have hE : X ≤ Real.exp κ₁ * (La * (P * e)) ^ 3 * g :=
        hcore.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hx0 hsm h3) (Real.exp_pos _).le) hg0)
      have e3 : Real.exp (-gE * (n : ℝ)) * Real.exp (3 * γ * (n : ℝ)) ≤ Real.exp (-γ * (n : ℝ)) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        nlinarith [mul_le_mul_of_nonneg_right hgE hn, mul_nonneg hγ.le hn]
      calc _ = C₁ / e ^ 2 * X * (Real.exp (-gE * (n : ℝ)) * Real.exp (3 * γ * (n : ℝ))) := by rw [hexp, hX]; ring
        _ ≤ C₁ / e ^ 2 * (Real.exp κ₁ * (La * (P * e)) ^ 3 * g) * Real.exp (-γ * (n : ℝ)) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hE (by positivity)) e3 (by positivity) (by positivity)
        _ = _ := by field_simp
    · rw [zero_mul, zero_mul]; positivity
  calc _ ≤ ((if 3 ≤ N then C₁ / e ^ 2 * C₁ ^ k * (C₁ * e) ^ N * Real.exp (-gE * (n : ℝ)) else 0) + B * C₁ ^ k * (C₁ * e) ^ N * Real.exp (-(4 * γ) * (n : ℝ))) * P ^ N *
        Real.exp (κ₁ * (2 * (k : ℝ) + 1) + 3 * γ * (n : ℝ)) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hw (by positivity)) (Real.exp_pos _).le
    _ ≤ Real.exp κ₁ * (C₁ * La ^ 3 * (P ^ 3 * e)) * g * Real.exp (-γ * (n : ℝ)) + Real.exp κ₁ * (La * (B * P * e)) * g * Real.exp (-γ * (n : ℝ)) := by
        rw [add_mul, add_mul]; exact add_le_add hE2 hW2
    _ = _ := by rw [hg]; ring

end SeP

set_option maxHeartbeats 2000000 in
/-- **From coefficients to the data of the step integral.** -/
theorem seriesStep : SeriesStep := by
  intro hSt cH CH ν₀ C₁ γ κ₁ n₀ hcH hCH hν₀ hC₁ hγ hκ
  obtain ⟨K, hK1, hKs⟩ := netSum (γ / 2) (by positivity)
  set lam : ℝ := 2 * ((n₀ : ℝ) + 1) * K with hlamdef
  have hn0 : (0 : ℝ) ≤ n₀ := Nat.cast_nonneg _
  have hlam : 1 ≤ lam := by nlinarith
  have hl0 : 0 < lam := by linarith
  set La : ℝ := 2 * lam * C₁ ^ 2 * Real.exp (2 * κ₁) with hLa
  have hLa0 : 0 < La := by positivity
  have hC0 : 0 < C₁ := by linarith
  have hSs : 0 ≤ ToP.Ssh (γ / 2) := ToP.Ssh_nonneg _
  set CC : ℝ := Real.exp κ₁ * (C₁ * La ^ 3 + La) * ToP.Ssh (γ / 2) with hCC
  have hCC0 : 0 ≤ CC := by positivity
  refine ⟨CC + La + 1, by linarith, ?_⟩
  intro Q L _ _ d cb hQ hcb s hLip H cE cW gE e B ε₂ P₀ P win hgE he hB hε₂ hP₀ hP₀P hCPe hsymm hfloor hceil hdecay hcE hcW hone htwo hwin1 hwin2 hwin3 hwin4
  have hP : 1 ≤ P := hP₀.trans hP₀P
  have hP0 : 0 < P := by linarith
  have hsm : La * (P * e) ≤ 1 := by
    have h1 : 0 < P * e := by positivity
    nlinarith
  obtain ⟨A, G, hA, hG⟩ := SeP.nets hSt cb hQ
  choose fE bE hE1 hE2 hE3 hE4 using hcE.bd
  choose fW bW hW1 hW2 hW3 hW4 using hcW.bd
  choose fH bH hH1 hH2 hH3 hH4 using htwo
  -- the parts of all terms of the vertices
  set c : Finset s.I → Q → (L → ℕ) → s.Om → ℂ := fun T q α ω => (if 3 ≤ SeP.dg α then fE q α T ω else 0) + fW q α T ω with hc
  set b : Finset s.I → Q → (L → ℕ) → ℝ := fun T q α => (if 3 ≤ SeP.dg α then bE q α T else 0) + bW q α T with hb
  set D : ℝ := Real.exp κ₁ * (C₁ * La ^ 3 * (P ^ 3 * e) + La * (B * P * e)) with hD
  have hD0 : 0 ≤ D := by positivity
  have hA' : ∀ q S, ∀ u ∈ S, cb u ∈ A q S := fun q S => (hA q S).2.1
  have hb0 : ∀ T q α, 0 ≤ b T q α := fun T q α => by
    simp only [hb]
    split_ifs
    · exact add_nonneg (hE1 q α T).1 (hW1 q α T).1
    · exact add_nonneg le_rfl (hW1 q α T).1
  have hcb' : ∀ T q α ω, ‖c T q α ω‖ ≤ b T q α := fun T q α ω => by
    simp only [hb, hc]
    split_ifs
    · exact (norm_add_le _ _).trans (add_le_add (hE2 q α T ω) (hW2 q α T ω))
    · rw [zero_add, zero_add]; exact hW2 q α T ω
  have hcr : ∀ T q α, s.Reads T (c T q α) := fun T q α ω ω' h => by
    simp only [hc]
    rw [(hE1 q α T).2 ω ω' h, (hW1 q α T).2 ω ω' h]
  have hwb : ∀ q α, ∑ T, s.wt q T * b T q α ≤ (if 3 ≤ SeP.dg α then C₁ / e ^ 2 * C₁ ^ (SeP.sp α).card * (C₁ * e) ^ SeP.dg α * Real.exp (-gE * (netp d (fun u : L => {cb u}) q (SeP.sp α) : ℝ)) else 0) +
      B * C₁ ^ (SeP.sp α).card * (C₁ * e) ^ SeP.dg α * Real.exp (-(4 * γ) * (netp d (fun u : L => {cb u}) q (SeP.sp α) : ℝ)) := fun q α => by
    simp only [hb, mul_add, Finset.sum_add_distrib]
    refine add_le_add ?_ (hW4 q α)
    split_ifs
    · exact hE4 q α
    · simp
  have hdec : ∀ q α, α ≠ 0 → (∑ T, s.wt q T * b T q α) * P ^ SeP.dg α * Real.exp (κ₁ * (2 * ((SeP.sp α).card : ℝ) + 1) + 3 * γ * (netp d (fun u : L => {cb u}) q (SeP.sp α) : ℝ)) ≤
      D * (1 / 2) ^ SeP.dg α * ((1 / lam) ^ (SeP.sp α).card * Real.exp (-γ * (netp d (fun u : L => {cb u}) q (SeP.sp α) : ℝ))) := fun q α h =>
    SeP.termBd hC₁ he hP hκ hlam hγ hgE hB hsm (SeP.sp_le α) (SeP.dg_pos h) (hwb q α)
  have hs : ∀ T q α, α ≠ 0 → b T q α * P ^ SeP.dg α ≤ D * (1 / 2) ^ SeP.dg α := fun T q α h => by
    have h1 := hdec q α h
    have h2 : b T q α ≤ ∑ T, s.wt q T * b T q α :=
      (le_mul_of_one_le_left (hb0 T q α) (s.one_le q T)).trans
        (Finset.single_le_sum (f := fun T => s.wt q T * b T q α) (fun T _ => mul_nonneg (zero_le_one.trans (s.one_le q T)) (hb0 T q α)) (Finset.mem_univ T))
    have hn : (0 : ℝ) ≤ (netp d (fun u : L => {cb u}) q (SeP.sp α) : ℝ) := Nat.cast_nonneg _
    have h3 : 1 ≤ Real.exp (κ₁ * (2 * ((SeP.sp α).card : ℝ) + 1) + 3 * γ * (netp d (fun u : L => {cb u}) q (SeP.sp α) : ℝ)) := Real.one_le_exp (by positivity)
    have h4 : (1 / lam) ^ (SeP.sp α).card * Real.exp (-γ * (netp d (fun u : L => {cb u}) q (SeP.sp α) : ℝ)) ≤ 1 := by
      refine (mul_le_mul (pow_le_one₀ (by positivity) ((div_le_one hl0).2 hlam)) (Real.exp_le_one_iff.2 ?_) (Real.exp_pos _).le zero_le_one).trans_eq (one_mul 1)
      nlinarith
    have hb1 : 0 ≤ (∑ T, s.wt q T * b T q α) * P ^ SeP.dg α := mul_nonneg ((hb0 T q α).trans h2) (by positivity)
    calc b T q α * P ^ SeP.dg α ≤ (∑ T, s.wt q T * b T q α) * P ^ SeP.dg α := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ ≤ _ := le_mul_of_one_le_right hb1 h3
      _ ≤ _ := h1
      _ ≤ _ := mul_le_of_le_one_right (by positivity) h4
  have hJ : ∀ q, ∑ S ∈ (univ : Finset (Finset L)).filter (fun S => S.Nonempty), (1 / lam) ^ S.card * Real.exp (-(γ / 2) * (netp d (fun u : L => {cb u}) q S : ℝ)) ≤ 1 := by
    have hK0 : 0 < K := by linarith
    have h1 : 1 / lam * (n₀ : ℝ) * K ≤ 1 / 2 := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hl0, hlamdef]
      nlinarith
    have h2 := (hKs d (fun u : L => ({cb u} : Finset Q)) n₀ 0 (1 / lam) hQ (fun u => Finset.singleton_nonempty _) (fun q => by
      refine le_trans (le_of_eq ?_) (hcb q).1
      congr 1
      ext u
      simp [eq_comm]) (fun _ _ _ _ _ _ _ => Nat.zero_le _) (by positivity) (by simpa using h1)).1
    intro q
    exact (h2 q).trans (by linarith)
  -- the data
  set x : SDat s L :=
    { H := H
      H1 := fun T u u' ω => fH u u' T ω
      h1 := fun T u u' => bH u u' T
      V := fun A' T y ω => SeP.Vv A cb P c A' T y ω
      v := fun A' T => SeP.vv A P b A' T
      vb := fun A' => if h : A'.Nonempty then ∑ T, s.wt h.choose T * SeP.vv A P b A' T else 0
      len := fun A' => ∑ e ∈ G A', d e.1 e.2
      X := fun q T y _ => if T = ∅ then ((win q y : ℝ) : ℂ) else 0
      xb := fun _ T => if T = ∅ then 1 else 0 } with hx
  refine ⟨x, ?_, ?_⟩
  · refine SDat.OK.mk hsymm hfloor hceil hdecay (fun T u u' => (hH1 u u' T).2) (fun T u u' ω => hH2 u u' T ω) (fun u u' => ?_)
      (fun A' T y => SeP.Vv_reads hcr A' T y) (fun A' T ω => SeP.Vv_local hA' A' T ω) (fun A' T ω => SeP.Vv_meas hA' hP hb0 hcb' hs A' T ω)
      (fun A' T => SeP.Vv_nonneg hA' hP hb0 hcb' hs A' T) (fun A' T y ω _ => SeP.Vv_le hA' hP hb0 hcb' hs A' T y ω) (fun A' hA0 => ?_) (fun A' hA0 => ?_) (fun q => ?_)
      (fun q T y ω ω' _ => rfl) (fun q T ω y y' h => ?_) (fun q T ω => ?_) (fun q T y ω h => ?_) (fun q T y ω h => ?_) (fun q T => ?_) (fun q T y ω => ?_) (fun q => ?_)
    · refine (hH4 u u').trans ?_
      have hC1 : 1 ≤ CC + La + 1 := by linarith
      have h1 : ε₂ ≤ (CC + La + 1) * (ε₂ + (P ^ 3 + B * P) * e) := by
        have h2 : 0 ≤ (P ^ 3 + B * P) * e := by positivity
        nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ CC + La) hε₂, mul_nonneg (by linarith : (0 : ℝ) ≤ CC + La + 1) h2]
      refine mul_le_mul h1 (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity)
      have hn : (0 : ℝ) ≤ (d (cb u) (cb u') : ℝ) := Nat.cast_nonneg _
      nlinarith [mul_nonneg hγ.le hn]
    · refine ⟨hA0.choose, hA0.choose_spec, le_of_eq ?_⟩
      simp only [hx, dite_eq_left hA0]
    · exact ⟨G A', (hG A' hA0).1, le_rfl, (hG A' hA0).2⟩
    · have h1 := SeP.vv_sum (A := A) (cb := cb) (P := P) (D := D) (b := b) hQ hγ hκ hLip (len := fun A' => ∑ e ∈ G A', d e.1 e.2)
        (q₀ := fun A' => if h : A'.Nonempty then h.choose else q) hA (fun A' h => by simp only [dite_eq_left h]; exact h.choose_spec) hP hb0 hD0 hs (lam := 1 / lam) (by positivity) hdec hJ q
      have h2 : D * 1 * ToP.Ssh (γ / 2) ≤ (CC + La + 1) * (ε₂ + (P ^ 3 + B * P) * e) := by
        have h3 : D * 1 * ToP.Ssh (γ / 2) ≤ CC * ((P ^ 3 + B * P) * e) := by
          have h4 : C₁ * La ^ 3 * (P ^ 3 * e) + La * (B * P * e) ≤ (C₁ * La ^ 3 + La) * ((P ^ 3 + B * P) * e) := by
            have h5 : 0 ≤ C₁ * La ^ 3 * (B * P * e) := by positivity
            have h6 : 0 ≤ La * (P ^ 3 * e) := by positivity
            nlinarith
          calc D * 1 * ToP.Ssh (γ / 2) = Real.exp κ₁ * ToP.Ssh (γ / 2) * (C₁ * La ^ 3 * (P ^ 3 * e) + La * (B * P * e)) := by rw [hD]; ring
            _ ≤ Real.exp κ₁ * ToP.Ssh (γ / 2) * ((C₁ * La ^ 3 + La) * ((P ^ 3 + B * P) * e)) := mul_le_mul_of_nonneg_left h4 (by positivity)
            _ = _ := by rw [hCC]; ring
        have h7 : 0 ≤ (P ^ 3 + B * P) * e := by positivity
        refine h3.trans (mul_le_mul (by linarith) (by linarith) h7 (by linarith))
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun A' hA0 => ?_)) (h1.trans h2)
      have h3 : A'.Nonempty := ⟨q, (Finset.mem_filter.1 hA0).2⟩
      simp only [hx, dite_eq_left h3]
    · show (if T = ∅ then ((win q y : ℝ) : ℂ) else 0) = if T = ∅ then ((win q y' : ℝ) : ℂ) else 0
      rw [(hwin1 q).1 y y' h]
    · show Measurable fun y => if T = ∅ then ((win q y : ℝ) : ℂ) else 0
      split_ifs
      · exact Complex.measurable_ofReal.comp (hwin1 q).2
      · exact measurable_const
    · show (if T = ∅ then ((win q y : ℝ) : ℂ) else 0) = _
      rw [hwin3 q y h, Complex.ofReal_one]
    · show (if T = ∅ then ((win q y : ℝ) : ℂ) else 0) = _
      rw [hwin4 q y h, Complex.ofReal_zero, ite_self]
    · show (0 : ℝ) ≤ if T = ∅ then 1 else 0
      split_ifs <;> norm_num
    · show ‖if T = ∅ then ((win q y : ℝ) : ℂ) else 0‖ ≤ if T = ∅ then 1 else 0
      split_ifs
      · rw [Complex.norm_real, Real.norm_of_nonneg (hwin2 q y).1]; exact (hwin2 q y).2
      · simp
    · show ∑ T, s.wt q T * (if T = ∅ then (1 : ℝ) else 0) ≤ _
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, s.wt_empty]
      exact Real.one_le_exp (by linarith)
  · intro y ω
    have hXw : ∀ q, ∑ T, x.X q T y ω = ((win q y : ℝ) : ℂ) := fun q => by
      show ∑ T, (if T = ∅ then ((win q y : ℝ) : ℂ) else 0) = _
      simp
    unfold SDat.wgt
    simp only [hXw, ← Complex.ofReal_prod]
    by_cases hy : ∀ u, |y u| ≤ P
    · congr 2
      congr 1
      -- the exponent
      have h1 : ∀ q, ∑' α : L → ℕ, (if α = 0 then 0 else (cE q α ω + cW q α ω) * ((∏ u, y u ^ α u : ℝ) : ℂ)) =
          (∑ u, cE q (ex1 u) ω * ((SeP.mo y (ex1 u) : ℝ) : ℂ) + 1 / 2 * ∑ u, ∑ u', (if u = u' then (2 : ℂ) else 1) * (cE q (ex2 u u') ω * ((SeP.mo y (ex2 u u') : ℝ) : ℂ))) +
            ∑ A', ∑ T, ∑' α, SeP.Vt A cb P c A' T y ω q α := fun q => by
        refine (((SeP.low_sum fun α => cE q α ω * ((SeP.mo y α : ℝ) : ℂ)).add (SeP.Vv_total hA' hP hb0 hcb' hs hy ω q)).congr_fun fun α => ?_).tsum_eq
        by_cases h : α = 0
        · simp [h]
        · rw [ite_eq_right h, ite_eq_right h, ite_eq_right h]
          have h2 : ∑ T, c T q α ω = (if 3 ≤ SeP.dg α then cE q α ω else 0) + cW q α ω := by
            simp only [hc, Finset.sum_add_distrib]
            rw [hW3 q α ω]
            congr 1
            split_ifs
            · exact (hE3 q α ω).symm
            · simp
          rw [h2]
          show (cE q α ω + cW q α ω) * ((SeP.mo y α : ℝ) : ℂ) = _
          split_ifs <;> ring
      simp only [h1, Finset.sum_add_distrib]
      have h3 : ∑ q, ∑ u, cE q (ex1 u) ω * ((SeP.mo y (ex1 u) : ℝ) : ℂ) = 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun u _ => ?_
        rw [← Finset.sum_mul, hone, zero_mul]
      have h4 : ∑ q, (1 / 2 : ℂ) * ∑ u, ∑ u', (if u = u' then (2 : ℂ) else 1) * (cE q (ex2 u u') ω * ((SeP.mo y (ex2 u u') : ℝ) : ℂ)) =
          1 / 2 * ∑ u, ∑ u', (((H u u' : ℝ) : ℂ) + ∑ T, fH u u' T ω + if u = u' then ((0 : ℝ) : ℂ) else 0) * ((y u * y u' : ℝ) : ℂ) := by
        rw [← Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u' _ => ?_
        rw [← hH3 u u' ω, SeP.mo_ex2, ← Finset.mul_sum, ← Finset.sum_mul, Complex.ofReal_zero, ite_self]
        ring
      have h5 : ∑ q, ∑ A', ∑ T, ∑' α, SeP.Vt A cb P c A' T y ω q α = ∑ A', ∑ T, SeP.Vv A cb P c A' T y ω := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun A' _ => ?_
        rw [Finset.sum_comm]
        rfl
      rw [h3, h4, h5, zero_add]
      rfl
    · push Not at hy
      obtain ⟨u, hu⟩ := hy
      have h0 : ∏ q, win q y = 0 := Finset.prod_eq_zero (Finset.mem_univ (cb u)) (hwin4 (cb u) y ⟨u, by simp [labs], hu⟩)
      rw [h0]; simp

end

end PaperLean

#print axioms PaperLean.seriesStep
