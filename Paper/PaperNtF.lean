import PaperNTs
import PaperIntF
import PaperSchProof

/-!
# The fluctuation of the smeared curvature, part 1: the tilt of the model

`Uz r β v` : the product over the unit plaquettes `z` of the plane (0,1) with even second coordinate of `1 + β 1(|angle of the plaquette z of v| ≤ r)`. `tilt_mdl` : its integral over the model, at the averaged links, is at most `(1 + 16 β s (1 + P Λ₁))^|Z| exp (κ₀ M³/500000)` times the total mass.
-/

set_option autoImplicit false

open Finset MeasureTheory Matrix
open scoped BigOperators Classical ENNReal
open NewLeanP5 ShipGas

namespace PaperLean

noncomputable section

/-- the conclusion of `UnitTilt` for one exponent. -/
def TiltAt {R : ℕ} [NeZero R] {K : Comps R} (E : Expo K) (κ₀ : ℝ) : Prop :=
  ∀ Λ₁ : ℝ, (∀ u, ∑ v, |E.Hs u v| ≤ Λ₁) → ∀ T : Finset (A0Var R), Set.InjOn own (T : Set (A0Var R)) →
  ∀ B : ∀ σ : Finset K.C, A0Var R → Set (Pnt K σ), (∀ σ u, MeasurableSet (B σ u)) → ∀ s : ℝ, 0 < s →
    (∀ σ, K.Sep σ → ∀ u ∈ T, ∀ u' ∈ T, u' ≠ u → own u ∉ K.WW σ → own u' ∉ K.WW σ → ∀ (h : u' ∈ univ \ K.HH σ) (p : Pnt K σ) (t : ℝ), (Function.update p.1 ⟨u', h⟩ t, p.2) ∈ B σ u ↔ p ∈ B σ u) →
    (∀ σ, K.Sep σ → ∀ u ∈ T, own u ∉ K.WW σ → ∀ (h : u ∈ univ \ K.HH σ) (p : Pnt K σ), ∃ a : ℝ, ∀ t, |t| ≤ E.P → (Function.update p.1 ⟨u, h⟩ t, p.2) ∈ B σ u → |t - a| ≤ s) →
    ∀ β : ℝ, 0 ≤ β → β ≤ Real.exp (κ₀ / 2) - 1 →
      ‖∑ σ ∈ K.fam ∅, ∫ p, E.dnn σ p * ((∏ u ∈ T, (1 + if p ∈ B σ u then β else 0) : ℝ) : ℂ)‖ ≤
        (1 + 16 * β * s * (1 + E.P * Λ₁)) ^ T.card * Real.exp (κ₀ / 500000 * (R : ℝ) ^ 3) * ‖∑ σ ∈ K.fam ∅, E.intStr σ‖

namespace FlP

/-! ## the angle of a plaquette -/

section Ang

/-- two angles that are close and whose principal values are small differ by at most the sum of the bounds. -/
theorem ang_close {α α' r : ℝ} (hr : r ≤ 1) (h : |α - α'| ≤ 1) (h1 : |Complex.arg (Complex.exp ((α : ℂ) * Complex.I))| ≤ r) (h2 : |Complex.arg (Complex.exp ((α' : ℂ) * Complex.I))| ≤ r) : |α - α'| ≤ 2 * r := by
  have e : ∀ x : ℝ, ∃ k : ℤ, x = Complex.arg (Complex.exp ((x : ℂ) * Complex.I)) + k * (2 * Real.pi) := fun x => by
    refine ⟨toIocDiv Real.two_pi_pos (-Real.pi) x, ?_⟩
    rw [Complex.arg_exp_mul_I]
    have := toIocMod_add_toIocDiv_zsmul Real.two_pi_pos (-Real.pi) x
    rw [zsmul_eq_mul] at this
    exact this.symm
  obtain ⟨k, hk⟩ := e α
  obtain ⟨k', hk'⟩ := e α'
  have hpi := Real.pi_gt_three
  have a1 := abs_le.1 h
  have a2 := abs_le.1 h1
  have a3 := abs_le.1 h2
  have h3 : k = k' := by
    have h4 : α - α' = Complex.arg (Complex.exp ((α : ℂ) * Complex.I)) - Complex.arg (Complex.exp ((α' : ℂ) * Complex.I)) + ((k - k' : ℤ) : ℝ) * (2 * Real.pi) := by
      push_cast; linarith
    by_contra hne
    have h5 : (1 : ℝ) ≤ |((k - k' : ℤ) : ℝ)| := by
      have : (1 : ℤ) ≤ |k - k'| := Int.one_le_abs (sub_ne_zero.2 hne)
      exact_mod_cast this
    have h6 : 6 < |((k - k' : ℤ) : ℝ) * (2 * Real.pi)| := by
      rw [abs_mul, abs_of_pos Real.two_pi_pos]
      nlinarith
    have h7 : |((k - k' : ℤ) : ℝ) * (2 * Real.pi)| ≤ 3 := by
      rw [abs_le]; constructor <;> linarith
    linarith
  rw [h3] at hk
  rw [abs_le]
  constructor <;> linarith

variable {M : ℕ} [NeZero M]

/-- the sum of the labels around the plaquette. -/
def sum4 (y : A0Var M → ℝ) (q : Pl M) : ℝ := y (Sum.inr (q.1, q.2.1.1)) + y (Sum.inr (q.1 + ev M q.2.1.1, q.2.1.2)) - y (Sum.inr (q.1 + ev M q.2.1.2, q.2.1.1)) - y (Sum.inr (q.1, q.2.1.2))

theorem plaq_conf (e ρ : ℝ) (y : A0Var M → ℝ) (q : Pl M) : plaqU (cl (conf e ρ y).2) q = Complex.exp (((e * sum4 y q : ℝ) : ℂ) * Complex.I) := by
  have h : ∀ b : Bo M, cl (conf e ρ y).2 b = Complex.exp (((e * y (Sum.inr b) : ℝ) : ℂ) * Complex.I) := fun b => Circle.coe_exp _
  unfold plaqU
  rw [h, h, h, h, ← Complex.exp_neg, ← Complex.exp_neg, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  unfold sum4
  push_cast
  ring

end Ang

/-! ## the sublattice and the product -/

section Zev

variable (M : ℕ) [NeZero M]

/-- the sites with even second coordinate. -/
def Zev : Finset (Si M) := univ.filter fun z => Even (z 1).val

variable {M}

theorem val_succ (hM : Even M) (hM2 : 2 ≤ M) (a : ZMod M) : Even (a + 1).val ↔ ¬ Even a.val := by
  haveI : Fact (1 < M) := ⟨by omega⟩
  have h1 : (1 : ZMod M).val = 1 := ZMod.val_one M
  have ha := ZMod.val_lt a
  rw [ZMod.val_add, h1]
  by_cases h : a.val + 1 < M
  · rw [Nat.mod_eq_of_lt h, Nat.even_add_one]
  · have h2 : a.val + 1 = M := by omega
    rw [h2, Nat.mod_self]
    have h3 : ¬ Even a.val := by
      rw [← Nat.even_add_one, h2]; exact hM
    simp [h3]

theorem ev_apply (z : Si M) (μ ν : Fin 3) : (z + ev M μ) ν = if ν = μ then z ν + 1 else z ν := by
  show z ν + (Pi.single μ 1 : Fin 3 → ZMod M) ν = _
  by_cases h : ν = μ
  · subst h; rw [Pi.single_eq_same, if_pos rfl]
  · rw [Pi.single_eq_of_ne h, if_neg h, add_zero]

/-- at least half of all sites. -/
theorem card_Zev (hM : Even M) (hM2 : 2 ≤ M) : (M : ℝ) ^ 3 ≤ 2 * ((Zev M).card : ℝ) := by
  have h1 : ((univ : Finset (Si M)).filter fun z => ¬ Even (z 1).val).card ≤ (Zev M).card := by
    refine card_le_card_of_injOn (fun z => z + ev M 1) (fun z hz => ?_) fun z _ z' _ h => add_right_cancel h
    refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, ?_⟩)
    show Even ((z + ev M 1) 1).val
    rw [ev_apply, if_pos rfl, val_succ hM hM2]
    exact (mem_filter.1 hz).2
  have h2 : (Zev M).card + ((univ : Finset (Si M)).filter fun z => ¬ Even (z 1).val).card = (univ : Finset (Si M)).card := card_filter_add_card_filter_not _
  have h3 : (univ : Finset (Si M)).card = M ^ 3 := by
    rw [card_univ]
    show Fintype.card (Fin 3 → ZMod M) = _
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have h4 : M ^ 3 ≤ 2 * (Zev M).card := by omega
  exact_mod_cast h4

/-- the condition on the plaquette at `z`. -/
def pzz (r : ℝ) (z : Si M) (v : Bo M → Circle) : Prop := |Complex.arg (plaqU (cl v) (z, HiggsIF.d01))| ≤ r

/-- the product of the factors. -/
def Uz (r β : ℝ) (v : Bo M → Circle) : ℝ := ∏ z ∈ Zev M, (1 + if pzz r z v then β else 0)

theorem ms_link (b : Bo M) : Measurable fun v : Bo M → Circle => cl v b := continuous_subtype_val.measurable.comp (measurable_pi_apply b)

theorem ms_arg (z : Si M) : Measurable fun v : Bo M → Circle => Complex.arg (plaqU (cl v) (z, HiggsIF.d01)) := by
  refine Complex.measurable_arg.comp ?_
  unfold plaqU
  exact (((ms_link _).mul (ms_link _)).mul (ms_link _).inv).mul (ms_link _).inv

theorem ms_pzz (r : ℝ) (z : Si M) : MeasurableSet {v : Bo M → Circle | pzz r z v} := measurableSet_le (ms_arg z).abs measurable_const

theorem ms_Uz (r β : ℝ) : Measurable (Uz (M := M) r β) :=
  Finset.measurable_prod _ fun z _ => measurable_const.add (Measurable.ite (ms_pzz r z) measurable_const measurable_const)

theorem Uz_bd {r β : ℝ} (hβ : 0 ≤ β) (v : Bo M → Circle) : 0 ≤ Uz r β v ∧ Uz r β v ≤ (1 + β) ^ (Zev M).card := by
  have h : ∀ z, 0 ≤ 1 + (if pzz r z v then β else 0) ∧ 1 + (if pzz r z v then β else 0) ≤ 1 + β := fun z => by split_ifs <;> constructor <;> linarith
  refine ⟨prod_nonneg fun z _ => (h z).1, ?_⟩
  exact (Finset.prod_le_prod₀ (fun z _ => (h z).1) fun z _ => (h z).2).trans (le_of_eq (prod_const _))

theorem Uz_gu (r β : ℝ) (lam : Si M → Circle) (v : Bo M → Circle) : Uz r β (guC lam v) = Uz r β v := by
  unfold Uz pzz
  refine prod_congr rfl fun z _ => ?_
  rw [ScP.plaq_gu]

end Zev

/-! ## one family -/

section Fam

variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {n sR : ℕ} {hB : GeomB g sR}

/-- the condition on the label `u = (z, direction 0)`, read off the configuration of a family. -/
def Bset (r : ℝ) (σ : Finset (P.cmp n sR hB).C) : A0Var M → Set (Pnt (P.cmp n sR hB) σ)
  | Sum.inl _ => ∅
  | Sum.inr b => {p | pzz (M := M) r b.1 (cfgF P n σ (PRF1P.ext (univ \ (P.cmp n sR hB).HH σ) p.1) ((P.cmp n sR hB).extw σ p.2)).2}

theorem ms_labF (σ : Finset (P.cmp n sR hB).C) (u : A0Var M) : Measurable fun p : Pnt (P.cmp n sR hB) σ => labF P n σ (PRF1P.ext (univ \ (P.cmp n sR hB).HH σ) p.1) ((P.cmp n sR hB).extw σ p.2) u := by
  unfold labF
  refine Measurable.add ?_ (Finset.measurable_sum _ fun c _ => ?_)
  · by_cases h : u ∈ (P.cmp n sR hB).HH σ
    · simp only [h, if_true]; exact measurable_const
    · simp only [h, if_false]
      unfold PRF1P.ext
      by_cases h' : u ∈ univ \ (P.cmp n sR hB).HH σ
      · simp only [h', dif_pos]; exact (measurable_pi_apply _).comp measurable_fst
      · simp only [h', dif_neg, not_false_iff]; exact measurable_const
  · by_cases h : u ∈ lab (c.1.RN g.N g.bx g.ρf)
    · simp only [h, dif_pos]
      have h1 : Measurable fun p : Pnt (P.cmp n sR hB) σ => (P.cmp n sR hB).extw σ p.2 c := (measurable_pi_iff.1 (Sec8.extw_meas σ) c).comp measurable_snd
      exact (measurable_pi_apply _).comp (measurable_snd.comp h1)
    · simp only [h, dif_neg, not_false_iff]; exact measurable_const

theorem ms_Bset (r : ℝ) (σ : Finset (P.cmp n sR hB).C) (u : A0Var M) : MeasurableSet (Bset r σ u) := by
  rcases u with z | b
  · exact MeasurableSet.empty
  · have h : Measurable fun p : Pnt (P.cmp n sR hB) σ => (cfgF P n σ (PRF1P.ext (univ \ (P.cmp n sR hB).HH σ) p.1) ((P.cmp n sR hB).extw σ p.2)).2 :=
      measurable_pi_iff.2 fun b => Circle.exp.continuous.measurable.comp ((ms_labF σ (Sum.inr b)).const_mul _)
    exact h (ms_pzz (M := M) r b.1)

/-- a change of one retained label. -/
theorem lab_upd (σ : Finset (P.cmp n sR hB).C) (p : Pnt (P.cmp n sR hB) σ) {u : A0Var M} (h : u ∈ univ \ (P.cmp n sR hB).HH σ) (t : ℝ) (v : A0Var M) :
    labF P n σ (PRF1P.ext (univ \ (P.cmp n sR hB).HH σ) (Function.update p.1 ⟨u, h⟩ t)) ((P.cmp n sR hB).extw σ p.2) v =
      if v = u then t else labF P n σ (PRF1P.ext (univ \ (P.cmp n sR hB).HH σ) p.1) ((P.cmp n sR hB).extw σ p.2) v := by
  by_cases hv : v = u
  · subst hv
    rw [if_pos rfl, IsP.labF_out _ _ (mem_sdiff.1 h).2]
    unfold PRF1P.ext
    rw [dif_pos h, Function.update_self]
  · rw [if_neg hv]
    unfold labF
    congr 1
    by_cases h1 : v ∈ (P.cmp n sR hB).HH σ
    · rw [if_pos h1, if_pos h1]
    · rw [if_neg h1, if_neg h1]
      unfold PRF1P.ext
      by_cases h2 : v ∈ univ \ (P.cmp n sR hB).HH σ
      · rw [dif_pos h2, dif_pos h2, Function.update_of_ne]
        exact fun h3 => hv (congrArg Subtype.val h3)
      · rw [dif_neg h2, dif_neg h2]

/-- the labels of the sublattice. -/
def Tz (M : ℕ) [NeZero M] : Finset (A0Var M) := (Zev M).image fun z => Sum.inr (z, 0)

theorem mem_Tz {u : A0Var M} : u ∈ Tz M ↔ ∃ z, Even (z 1).val ∧ u = Sum.inr (z, 0) := by
  unfold Tz Zev
  rw [mem_image]
  constructor
  · rintro ⟨z, hz, rfl⟩; exact ⟨z, (mem_filter.1 hz).2, rfl⟩
  · rintro ⟨z, hz, rfl⟩; exact ⟨z, mem_filter.2 ⟨mem_univ _, hz⟩, rfl⟩

theorem Tz_inj : Set.InjOn (own : A0Var M → Cube M) (Tz M : Set (A0Var M)) := by
  intro u hu u' hu' h
  obtain ⟨z, _, rfl⟩ := mem_Tz.1 (mem_coe.1 hu)
  obtain ⟨z', _, rfl⟩ := mem_Tz.1 (mem_coe.1 hu')
  have : z = z' := h
  rw [this]

theorem inr_inj : Set.InjOn (fun z : Si M => (Sum.inr (z, 0) : A0Var M)) (Zev M : Set (Si M)) := fun z _ z' _ h => by
  have := Sum.inr.inj h
  exact congrArg Prod.fst this

theorem Tz_card : (Tz M).card = (Zev M).card := card_image_of_injOn inr_inj

/-- the product over the labels is the product over the plaquettes. -/
theorem prod_Tz (r β : ℝ) (σ : Finset (P.cmp n sR hB).C) (p : Pnt (P.cmp n sR hB) σ) :
    ∏ u ∈ Tz M, (1 + if p ∈ Bset r σ u then β else 0) = Uz (M := M) r β (cfgF P n σ (PRF1P.ext (univ \ (P.cmp n sR hB).HH σ) p.1) ((P.cmp n sR hB).extw σ p.2)).2 := by
  unfold Tz Uz
  rw [prod_image inr_inj]
  rfl

/-- a condition does not read the other labels of the sublattice. -/
theorem B_priv (hM : Even M) (hM2 : 2 ≤ M) (r : ℝ) (σ : Finset (P.cmp n sR hB).C) {u u' : A0Var M} (hu : u ∈ Tz M) (hu' : u' ∈ Tz M) (hne : u' ≠ u) (h : u' ∈ univ \ (P.cmp n sR hB).HH σ) (p : Pnt (P.cmp n sR hB) σ) (t : ℝ) :
    (Function.update p.1 ⟨u', h⟩ t, p.2) ∈ Bset r σ u ↔ p ∈ Bset r σ u := by
  obtain ⟨z, hz, rfl⟩ := mem_Tz.1 hu
  obtain ⟨z', hz', rfl⟩ := mem_Tz.1 hu'
  have hzz : z' ≠ z := fun h => hne (by rw [h])
  show pzz r z (conf (P.p.eh 0) P.rho (labF P n σ (PRF1P.ext _ (Function.update p.1 ⟨Sum.inr (z', 0), h⟩ t)) _)).2 ↔ pzz r z (conf (P.p.eh 0) P.rho (labF P n σ (PRF1P.ext _ p.1) _)).2
  unfold pzz
  rw [plaq_conf, plaq_conf]
  have h1 : sum4 (labF P n σ (PRF1P.ext (univ \ (P.cmp n sR hB).HH σ) (Function.update p.1 ⟨Sum.inr (z', 0), h⟩ t)) ((P.cmp n sR hB).extw σ p.2)) (z, HiggsIF.d01) =
      sum4 (labF P n σ (PRF1P.ext (univ \ (P.cmp n sR hB).HH σ) p.1) ((P.cmp n sR hB).extw σ p.2)) (z, HiggsIF.d01) := by
    unfold sum4
    have n1 : (Sum.inr (z, (0 : Fin 3)) : A0Var M) ≠ Sum.inr (z', 0) := fun h => hzz (congrArg Prod.fst (Sum.inr.inj h)).symm
    have n2 : (Sum.inr (z + ev M 0, (1 : Fin 3)) : A0Var M) ≠ Sum.inr (z', 0) := fun h => by
      have h9 : (1 : Fin 3) = 0 := congrArg Prod.snd (Sum.inr.inj h)
      exact absurd h9 (by decide)
    have n3 : (Sum.inr (z + ev M 1, (0 : Fin 3)) : A0Var M) ≠ Sum.inr (z', 0) := fun h => by
      have h2 : z + ev M 1 = z' := congrArg Prod.fst (Sum.inr.inj h)
      have h3 : Even ((z + ev M 1) 1).val := by rw [h2]; exact hz'
      rw [ev_apply, if_pos rfl, val_succ hM hM2] at h3
      exact h3 hz
    have n4 : (Sum.inr (z, (1 : Fin 3)) : A0Var M) ≠ Sum.inr (z', 0) := fun h => by
      have h9 : (1 : Fin 3) = 0 := congrArg Prod.snd (Sum.inr.inj h)
      exact absurd h9 (by decide)
    show labF P n σ _ _ (Sum.inr (z, (0 : Fin 3))) + labF P n σ _ _ (Sum.inr (z + ev M 0, (1 : Fin 3))) - labF P n σ _ _ (Sum.inr (z + ev M 1, (0 : Fin 3))) - labF P n σ _ _ (Sum.inr (z, (1 : Fin 3))) =
      labF P n σ _ _ (Sum.inr (z, (0 : Fin 3))) + labF P n σ _ _ (Sum.inr (z + ev M 0, (1 : Fin 3))) - labF P n σ _ _ (Sum.inr (z + ev M 1, (0 : Fin 3))) - labF P n σ _ _ (Sum.inr (z, (1 : Fin 3)))
    rw [lab_upd, lab_upd, lab_upd, lab_upd, if_neg n1, if_neg n2, if_neg n3, if_neg n4]
  rw [h1]

/-- a condition confines its own label. -/
theorem B_slice {r s Pw : ℝ} (hr : r ≤ 1) (he : 0 < P.p.eh 0) (hrs : 2 * r ≤ P.p.eh 0 * s) (hPw : P.p.eh 0 * (2 * Pw) ≤ 1) (hM : Even M) (hM2 : 2 ≤ M) (σ : Finset (P.cmp n sR hB).C) {u : A0Var M} (hu : u ∈ Tz M)
    (h : u ∈ univ \ (P.cmp n sR hB).HH σ) (p : Pnt (P.cmp n sR hB) σ) :
    ∃ a : ℝ, ∀ t, |t| ≤ Pw → (Function.update p.1 ⟨u, h⟩ t, p.2) ∈ Bset r σ u → |t - a| ≤ s := by
  obtain ⟨z, hz, rfl⟩ := mem_Tz.1 hu
  by_cases hex : ∃ t₀, |t₀| ≤ Pw ∧ (Function.update p.1 ⟨Sum.inr (z, 0), h⟩ t₀, p.2) ∈ Bset r σ (Sum.inr (z, 0))
  swap
  · exact ⟨0, fun t ht hm => absurd ⟨t, ht, hm⟩ hex⟩
  obtain ⟨t₀, ht₀, hm₀⟩ := hex
  refine ⟨t₀, fun t ht hm => ?_⟩
  -- the sums of the labels around the plaquette differ by `t - t₀`
  have hS : ∀ t : ℝ, sum4 (labF P n σ (PRF1P.ext (univ \ (P.cmp n sR hB).HH σ) (Function.update p.1 ⟨Sum.inr (z, 0), h⟩ t)) ((P.cmp n sR hB).extw σ p.2)) (z, HiggsIF.d01) =
      t + (labF P n σ (PRF1P.ext (univ \ (P.cmp n sR hB).HH σ) p.1) ((P.cmp n sR hB).extw σ p.2) (Sum.inr (z + ev M 0, (1 : Fin 3))) - labF P n σ (PRF1P.ext (univ \ (P.cmp n sR hB).HH σ) p.1) ((P.cmp n sR hB).extw σ p.2) (Sum.inr (z + ev M 1, (0 : Fin 3))) -
        labF P n σ (PRF1P.ext (univ \ (P.cmp n sR hB).HH σ) p.1) ((P.cmp n sR hB).extw σ p.2) (Sum.inr (z, (1 : Fin 3)))) := by
    intro t
    have n2 : (Sum.inr (z + ev M 0, (1 : Fin 3)) : A0Var M) ≠ Sum.inr (z, 0) := fun h => by
      have h9 : (1 : Fin 3) = 0 := congrArg Prod.snd (Sum.inr.inj h)
      exact absurd h9 (by decide)
    have n3 : (Sum.inr (z + ev M 1, (0 : Fin 3)) : A0Var M) ≠ Sum.inr (z, 0) := fun h => by
      have h2 : z + ev M 1 = z := congrArg Prod.fst (Sum.inr.inj h)
      have h3 : Even ((z + ev M 1) 1).val := by rw [h2]; exact hz
      rw [ev_apply, if_pos rfl, val_succ hM hM2] at h3
      exact h3 hz
    have n4 : (Sum.inr (z, (1 : Fin 3)) : A0Var M) ≠ Sum.inr (z, 0) := fun h => by
      have h9 : (1 : Fin 3) = 0 := congrArg Prod.snd (Sum.inr.inj h)
      exact absurd h9 (by decide)
    show labF P n σ _ _ (Sum.inr (z, (0 : Fin 3))) + labF P n σ _ _ (Sum.inr (z + ev M 0, (1 : Fin 3))) - labF P n σ _ _ (Sum.inr (z + ev M 1, (0 : Fin 3))) - labF P n σ _ _ (Sum.inr (z, (1 : Fin 3))) = _
    rw [lab_upd, lab_upd, lab_upd, lab_upd, if_pos rfl, if_neg n2, if_neg n3, if_neg n4]
    ring
  have hm' : pzz r z (conf (P.p.eh 0) P.rho (labF P n σ (PRF1P.ext (univ \ (P.cmp n sR hB).HH σ) (Function.update p.1 ⟨Sum.inr (z, 0), h⟩ t)) ((P.cmp n sR hB).extw σ p.2))).2 := hm
  have hm₀' : pzz r z (conf (P.p.eh 0) P.rho (labF P n σ (PRF1P.ext (univ \ (P.cmp n sR hB).HH σ) (Function.update p.1 ⟨Sum.inr (z, 0), h⟩ t₀)) ((P.cmp n sR hB).extw σ p.2))).2 := hm₀
  unfold pzz at hm' hm₀'
  rw [plaq_conf, hS] at hm' hm₀'
  have hd : |t - t₀| ≤ 2 * Pw := by
    have := abs_sub t t₀
    linarith
  have h1 := ang_close hr (by
    rw [← mul_sub, add_sub_add_right_eq_sub, abs_mul, abs_of_pos he]
    exact (mul_le_mul_of_nonneg_left hd he.le).trans hPw) hm' hm₀'
  rw [← mul_sub, add_sub_add_right_eq_sub, abs_mul, abs_of_pos he] at h1
  exact le_of_mul_le_mul_left (h1.trans hrs) he

end Fam

end FlP

end

end PaperLean

#print axioms PaperLean.FlP.B_slice
#print axioms PaperLean.FlP.B_priv
#print axioms PaperLean.FlP.card_Zev
