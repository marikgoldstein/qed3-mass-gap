import ShipMain

/-!
# Iterated integrals along a chain of configurations

`T i` : the variables of the step `i`, `S i` : the configurations before the step `i`, `Φ i` : the configuration after it. If `F i y` is the integral over `T i` of `g i y t * F (i+1) (Φ i y t)`, then `F 0 y` is the integral over all variables together of the product of the `g i` along the path, times `F m` at its end; for values in `[0, ∞]` always, for complex values where the integral of the absolute values is finite.
-/

set_option autoImplicit false

open Finset MeasureTheory
open scoped BigOperators ENNReal

namespace PaperLean

noncomputable section

namespace OsP

/-- the exchange of a product of pairs. -/
theorem mp_piProd {ι : Type} [Fintype ι] (A B : ι → Type) [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSpace (B i)] (α : ∀ i, Measure (A i)) (β : ∀ i, Measure (B i)) [∀ i, SigmaFinite (α i)] [∀ i, SigmaFinite (β i)] :
    MeasurePreserving (fun t : (∀ i, A i × B i) => ((fun i => (t i).1, fun i => (t i).2) : (∀ i, A i) × (∀ i, B i))) (Measure.pi fun i => (α i).prod (β i)) ((Measure.pi α).prod (Measure.pi β)) := by
  have hm : Measurable (fun t : (∀ i, A i × B i) => ((fun i => (t i).1, fun i => (t i).2) : (∀ i, A i) × (∀ i, B i))) :=
    (measurable_pi_iff.2 fun i => measurable_fst.comp (measurable_pi_apply i)).prodMk (measurable_pi_iff.2 fun i => measurable_snd.comp (measurable_pi_apply i))
  let e : (∀ i, A i × B i) ≃ᵐ (∀ i, A i) × (∀ i, B i) := ⟨⟨fun t => (fun i => (t i).1, fun i => (t i).2), fun q i => (q.1 i, q.2 i), fun _ => rfl, fun _ => rfl⟩, hm,
    measurable_pi_iff.2 fun i => ((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd)⟩
  have h2 : Measure.map e.symm ((Measure.pi α).prod (Measure.pi β)) = Measure.pi fun i => (α i).prod (β i) := by
    refine (Measure.pi_eq_generateFrom (C := fun i => Set.image2 (· ×ˢ ·) {s : Set (A i) | MeasurableSet s} {t : Set (B i) | MeasurableSet t}) (fun i => generateFrom_prod) (fun i => isPiSystem_prod)
      (fun i => ((α i).toFiniteSpanningSetsIn.prod (β i).toFiniteSpanningSetsIn)) fun s hs => ?_).symm
    choose u hu v hv huv using hs
    have h3 : s = fun i => u i ×ˢ v i := funext fun i => (huv i).symm
    subst h3
    rw [MeasurableEquiv.map_apply]
    have h4 : e.symm ⁻¹' Set.univ.pi (fun i => u i ×ˢ v i) = (Set.univ.pi u) ×ˢ (Set.univ.pi v) := by
      ext q
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod]
      exact forall_and
    rw [h4, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, ← prod_mul_distrib]
    exact prod_congr rfl fun i _ => (Measure.prod_prod _ _).symm
  refine ⟨hm, ?_⟩
  have h5 := congrArg (Measure.map e) h2
  rw [Measure.map_map e.measurable e.symm.measurable, e.self_comp_symm, Measure.map_id] at h5
  exact h5.symm

section Chain

/-- the configurations along a path. -/
def pth (S T : ℕ → Type) (Φ : ∀ i, S i → T i → S (i + 1)) (y : S 0) (t : ∀ i, T i) : (i : ℕ) → S i
  | 0 => y
  | i + 1 => Φ i (pth S T Φ y t i) (t i)

theorem pth_succ (S T : ℕ → Type) (Φ : ∀ i, S i → T i → S (i + 1)) (y : S 0) (t : ∀ i, T i) : ∀ i, pth S T Φ y t (i + 1) = pth (fun i => S (i + 1)) (fun i => T (i + 1)) (fun i => Φ (i + 1)) (Φ 0 y (t 0)) (fun i => t (i + 1)) i := by
  intro i
  induction i with
  | zero => rfl
  | succ i ih =>
    show Φ (i + 1) (pth S T Φ y t (i + 1)) (t (i + 1)) = Φ (i + 1) (pth (fun i => S (i + 1)) (fun i => T (i + 1)) (fun i => Φ (i + 1)) (Φ 0 y (t 0)) (fun i => t (i + 1)) i) (t (i + 1))
    rw [ih]

/-- a family of the variables of the first `m` steps, extended by given values. -/
def exT (T : ℕ → Type) (d : ∀ i, T i) (m : ℕ) (t : ∀ i : Fin m, T i) (i : ℕ) : T i := if h : i < m then t ⟨i, h⟩ else d i

theorem exT_cons (T : ℕ → Type) (d : ∀ i, T i) (m : ℕ) (a : T 0) (t : ∀ i : Fin m, T (i + 1)) (i : ℕ) : exT T d (m + 1) (Fin.cons a t : ∀ i : Fin (m + 1), T i) (i + 1) = exT (fun i => T (i + 1)) (fun i => d (i + 1)) m t i := by
  unfold exT
  by_cases h : i < m
  · rw [dif_pos (show i + 1 < m + 1 by omega), dif_pos h]; rfl
  · rw [dif_neg (show ¬ i + 1 < m + 1 by omega), dif_neg h]

theorem exT_zero (T : ℕ → Type) (d : ∀ i, T i) (m : ℕ) (a : T 0) (t : ∀ i : Fin m, T (i + 1)) : exT T d (m + 1) (Fin.cons a t : ∀ i : Fin (m + 1), T i) 0 = a := by
  unfold exT; rw [dif_pos (Nat.succ_pos m)]; rfl

theorem ms_exT (T : ℕ → Type) [∀ i, MeasurableSpace (T i)] (d : ∀ i, T i) (m i : ℕ) : Measurable fun t : (∀ i : Fin m, T i) => exT T d m t i := by
  unfold exT
  by_cases h : i < m
  · simp only [dif_pos h]; exact measurable_pi_apply _
  · simp only [dif_neg h]; exact measurable_const

theorem ms_pth (S T : ℕ → Type) [∀ i, MeasurableSpace (S i)] [∀ i, MeasurableSpace (T i)] (Φ : ∀ i, S i → T i → S (i + 1)) (hΦ : ∀ i, Measurable fun p : S i × T i => Φ i p.1 p.2) (d : ∀ i, T i) (m : ℕ) :
    ∀ i, Measurable fun p : S 0 × (∀ i : Fin m, T i) => pth S T Φ p.1 (exT T d m p.2) i := by
  intro i
  induction i with
  | zero => exact measurable_fst
  | succ i ih => exact (hΦ i).comp (ih.prodMk ((ms_exT T d m i).comp measurable_snd))

/-- the product of the factors along a path, times the value at its end. -/
def prP {R : Type} [CommMonoid R] (S T : ℕ → Type) (Φ : ∀ i, S i → T i → S (i + 1)) (d : ∀ i, T i) (m : ℕ) (G : ∀ i, S i → T i → R) (A : S m → R) (y : S 0) (t : ∀ i : Fin m, T i) : R :=
  (∏ i ∈ range m, G i (pth S T Φ y (exT T d m t) i) (exT T d m t i)) * A (pth S T Φ y (exT T d m t) m)

theorem prP_cons {R : Type} [CommMonoid R] (S T : ℕ → Type) (Φ : ∀ i, S i → T i → S (i + 1)) (d : ∀ i, T i) (m : ℕ) (G : ∀ i, S i → T i → R) (A : S (m + 1) → R) (y : S 0) (a : T 0) (t : ∀ i : Fin m, T (i + 1)) :
    prP S T Φ d (m + 1) G A y (Fin.cons a t : ∀ i : Fin (m + 1), T i) = G 0 y a * prP (fun i => S (i + 1)) (fun i => T (i + 1)) (fun i => Φ (i + 1)) (fun i => d (i + 1)) m (fun i => G (i + 1)) A (Φ 0 y a) t := by
  have h1 : ∀ i, pth S T Φ y (exT T d (m + 1) (Fin.cons a t : ∀ i : Fin (m + 1), T i)) (i + 1) = pth (fun i => S (i + 1)) (fun i => T (i + 1)) (fun i => Φ (i + 1)) (Φ 0 y a) (exT (fun i => T (i + 1)) (fun i => d (i + 1)) m t) i := by
    intro i
    rw [pth_succ, exT_zero]
    congr 1
    funext j
    exact exT_cons T d m a t j
  have h0 : G 0 (pth S T Φ y (exT T d (m + 1) (Fin.cons a t : ∀ i : Fin (m + 1), T i)) 0) (exT T d (m + 1) (Fin.cons a t : ∀ i : Fin (m + 1), T i) 0) = G 0 y a := by rw [exT_zero]; rfl
  have h2 : ∏ i ∈ range m, G (i + 1) (pth S T Φ y (exT T d (m + 1) (Fin.cons a t : ∀ i : Fin (m + 1), T i)) (i + 1)) (exT T d (m + 1) (Fin.cons a t : ∀ i : Fin (m + 1), T i) (i + 1)) =
      ∏ i ∈ range m, G (i + 1) (pth (fun i => S (i + 1)) (fun i => T (i + 1)) (fun i => Φ (i + 1)) (Φ 0 y a) (exT (fun i => T (i + 1)) (fun i => d (i + 1)) m t) i) (exT (fun i => T (i + 1)) (fun i => d (i + 1)) m t i) :=
    prod_congr rfl fun i _ => by rw [h1 i, exT_cons]
  unfold prP
  rw [prod_range_succ', h1 m, h2, h0, mul_comm (∏ i ∈ range m, _) _, mul_assoc]

theorem ms_prP {R : Type} [CommMonoid R] [MeasurableSpace R] [MeasurableMul₂ R] (S T : ℕ → Type) [∀ i, MeasurableSpace (S i)] [∀ i, MeasurableSpace (T i)] (Φ : ∀ i, S i → T i → S (i + 1)) (hΦ : ∀ i, Measurable fun p : S i × T i => Φ i p.1 p.2) (d : ∀ i, T i)
    (m : ℕ) (G : ∀ i, S i → T i → R) (hG : ∀ i, Measurable fun p : S i × T i => G i p.1 p.2) (A : S m → R) (hA : Measurable A) : Measurable fun p : S 0 × (∀ i : Fin m, T i) => prP S T Φ d m G A p.1 p.2 := by
  unfold prP
  refine Measurable.mul (Finset.measurable_prod _ fun i _ => ?_) (hA.comp (ms_pth S T Φ hΦ d m m))
  exact (hG i).comp ((ms_pth S T Φ hΦ d m i).prodMk ((ms_exT T d m i).comp measurable_snd))

/-- the first variable and the others. -/
def cnF (T : ℕ → Type) (m : ℕ) (p : T 0 × (∀ i : Fin m, T (i + 1))) : ∀ i : Fin (m + 1), T i := Fin.cons (α := fun i : Fin (m + 1) => T i) p.1 p.2

theorem mp_cnF {T : ℕ → Type} [∀ i, MeasurableSpace (T i)] (τ : ∀ i, Measure (T i)) [∀ i, SigmaFinite (τ i)] (m : ℕ) :
    MeasurePreserving (cnF T m) ((τ 0).prod (Measure.pi fun i : Fin m => τ (i + 1))) (Measure.pi fun i : Fin (m + 1) => τ i) := by
  have hm : Measurable (cnF T m) := by
    refine measurable_pi_iff.2 fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · exact measurable_fst
    · exact (measurable_pi_apply j).comp measurable_snd
  refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  let s0 : Set (T 0) := s 0
  let s1 : ∀ j : Fin m, Set (T (j + 1)) := fun j => s j.succ
  have h1 : cnF T m ⁻¹' Set.univ.pi s = s0 ×ˢ (Set.univ.pi s1) := by
    ext p
    constructor
    · intro h; exact ⟨h 0 (Set.mem_univ _), fun j _ => h j.succ (Set.mem_univ _)⟩
    · rintro ⟨h0, h1⟩ i _
      refine Fin.cases ?_ (fun j => ?_) i
      · exact h0
      · exact h1 j (Set.mem_univ _)
  rw [h1]
  refine (Measure.prod_prod s0 (Set.univ.pi s1)).trans ?_
  rw [Measure.pi_pi]
  exact (Fin.prod_univ_succ fun i : Fin (m + 1) => τ i (s i)).symm

theorem lint_cons {T : ℕ → Type} [∀ i, MeasurableSpace (T i)] (τ : ∀ i, Measure (T i)) [∀ i, SigmaFinite (τ i)] (m : ℕ) (f : (∀ i : Fin (m + 1), T i) → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ t, f t ∂(Measure.pi fun i : Fin (m + 1) => τ i) = ∫⁻ a, ∫⁻ t : (∀ i : Fin m, T (i + 1)), f (Fin.cons a t) ∂(Measure.pi fun i : Fin m => τ (i + 1)) ∂(τ 0) := by
  rw [← (mp_cnF τ m).lintegral_comp hf]
  exact lintegral_prod (fun p => f (cnF T m p)) (hf.comp (mp_cnF τ m).measurable).aemeasurable

theorem en_prod {ι : Type} (s : Finset ι) (f : ι → ℂ) : ‖∏ i ∈ s, f i‖ₑ = ∏ i ∈ s, ‖f i‖ₑ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [prod_insert ha, prod_insert ha, enorm_mul, ih]

/-- **the chain for values in `[0, ∞]`.** -/
theorem chain_l : ∀ (m : ℕ) (S T : ℕ → Type) [∀ i, MeasurableSpace (S i)] [∀ i, MeasurableSpace (T i)] (τ : ∀ i, Measure (T i)) [∀ i, SigmaFinite (τ i)] (Φ : ∀ i, S i → T i → S (i + 1)), (∀ i, Measurable fun p : S i × T i => Φ i p.1 p.2) → ∀ (d : ∀ i, T i)
    (G : ∀ i, S i → T i → ℝ≥0∞), (∀ i, Measurable fun p : S i × T i => G i p.1 p.2) → ∀ (A : ∀ i, S i → ℝ≥0∞), Measurable (A m) → (∀ i, i < m → ∀ y, A i y = ∫⁻ t, G i y t * A (i + 1) (Φ i y t) ∂(τ i)) →
    ∀ y, A 0 y = ∫⁻ t : (∀ i : Fin m, T i), prP S T Φ d m G (A m) y t ∂(Measure.pi fun i : Fin m => τ i) := by
  intro m
  induction m with
  | zero =>
    intro S T _ _ τ _ Φ hΦ d G hG A hA hr y
    rw [Measure.pi_of_empty, lintegral_dirac]
    show A 0 y = (∏ i ∈ range 0, _) * A 0 y
    rw [prod_range_zero, one_mul]
  | succ m ih =>
    intro S T _ _ τ _ Φ hΦ d G hG A hA hr y
    have hm : Measurable fun t : (∀ i : Fin (m + 1), T i) => prP S T Φ d (m + 1) G (A (m + 1)) y t := (ms_prP S T Φ hΦ d (m + 1) G hG (A (m + 1)) hA).comp measurable_prodMk_left
    rw [lint_cons τ m _ hm, hr 0 (Nat.succ_pos m) y]
    refine lintegral_congr fun a => ?_
    have h1 := ih (fun i => S (i + 1)) (fun i => T (i + 1)) (fun i => τ (i + 1)) (fun i => Φ (i + 1)) (fun i => hΦ (i + 1)) (fun i => d (i + 1)) (fun i => G (i + 1)) (fun i => hG (i + 1)) (fun i => A (i + 1)) hA (fun i hi y' => hr (i + 1) (by omega) y') (Φ 0 y a)
    show G 0 y a * A 1 (Φ 0 y a) = _
    have h2 : A 1 (Φ 0 y a) = _ := h1
    rw [h2, ← lintegral_const_mul]
    · exact lintegral_congr fun t => (prP_cons S T Φ d m G (A (m + 1)) y a t).symm
    · exact (ms_prP (fun i => S (i + 1)) (fun i => T (i + 1)) (fun i => Φ (i + 1)) (fun i => hΦ (i + 1)) (fun i => d (i + 1)) m (fun i => G (i + 1)) (fun i => hG (i + 1)) (A (m + 1)) hA).comp measurable_prodMk_left

/-- **the chain for complex values**, where the integral of the bounds is finite. -/
theorem chain_b : ∀ (m : ℕ) (S T : ℕ → Type) [∀ i, MeasurableSpace (S i)] [∀ i, MeasurableSpace (T i)] (τ : ∀ i, Measure (T i)) [∀ i, SigmaFinite (τ i)] (Φ : ∀ i, S i → T i → S (i + 1)), (∀ i, Measurable fun p : S i × T i => Φ i p.1 p.2) → ∀ (d : ∀ i, T i)
    (G : ∀ i, S i → T i → ℝ≥0∞), (∀ i, Measurable fun p : S i × T i => G i p.1 p.2) → ∀ (A : ∀ i, S i → ℝ≥0∞), Measurable (A m) → (∀ i, i < m → ∀ y, A i y = ∫⁻ t, G i y t * A (i + 1) (Φ i y t) ∂(τ i)) →
    ∀ (g : ∀ i, S i → T i → ℂ), (∀ i, Measurable fun p : S i × T i => g i p.1 p.2) → (∀ i y t, ‖g i y t‖ₑ ≤ G i y t) → ∀ (F : ∀ i, S i → ℂ), Measurable (F m) → (∀ y, ‖F m y‖ₑ ≤ A m y) →
    (∀ i, i < m → ∀ y, A i y ≠ ⊤ → F i y = ∫ t, g i y t * F (i + 1) (Φ i y t) ∂(τ i)) →
    ∀ y, A 0 y ≠ ⊤ → Integrable (fun t : (∀ i : Fin m, T i) => prP S T Φ d m g (F m) y t) (Measure.pi fun i : Fin m => τ i) ∧ F 0 y = ∫ t : (∀ i : Fin m, T i), prP S T Φ d m g (F m) y t ∂(Measure.pi fun i : Fin m => τ i) := by
  intro m
  induction m with
  | zero =>
    intro S T _ _ τ _ Φ hΦ d G hG A hA hr g hg hgG F hF hFA hrF y _
    rw [Measure.pi_of_empty]
    refine ⟨integrable_dirac (by simp), ?_⟩
    rw [integral_dirac]
    show F 0 y = (∏ i ∈ range 0, _) * F 0 y
    rw [prod_range_zero, one_mul]
  | succ m ih =>
    intro S T _ _ τ _ Φ hΦ d G hG A hA hr g hg hgG F hF hFA hrF y hy
    -- integrability of the whole
    have hm : Measurable fun t : (∀ i : Fin (m + 1), T i) => prP S T Φ d (m + 1) g (F (m + 1)) y t := (ms_prP S T Φ hΦ d (m + 1) g hg (F (m + 1)) hF).comp measurable_prodMk_left
    have hle : ∀ t : (∀ i : Fin (m + 1), T i), ‖prP S T Φ d (m + 1) g (F (m + 1)) y t‖ₑ ≤ prP S T Φ d (m + 1) G (A (m + 1)) y t := by
      intro t
      unfold prP
      rw [enorm_mul, en_prod]
      exact mul_le_mul' (Finset.prod_le_prod' fun i _ => hgG i _ _) (hFA _)
    have hint : Integrable (fun t : (∀ i : Fin (m + 1), T i) => prP S T Φ d (m + 1) g (F (m + 1)) y t) (Measure.pi fun i : Fin (m + 1) => τ i) := by
      refine ⟨hm.aestronglyMeasurable, ?_⟩
      refine lt_of_le_of_lt (lintegral_mono hle) ?_
      rw [← chain_l (m + 1) S T τ Φ hΦ d G hG A hA hr y]
      exact lt_top_iff_ne_top.2 hy
    refine ⟨hint, ?_⟩
    have h := mp_cnF τ m
    have h1 : ∫ t : (∀ i : Fin (m + 1), T i), prP S T Φ d (m + 1) g (F (m + 1)) y t ∂(Measure.pi fun i : Fin (m + 1) => τ i) =
        ∫ a, ∫ t : (∀ i : Fin m, T (i + 1)), prP S T Φ d (m + 1) g (F (m + 1)) y (Fin.cons a t : ∀ i : Fin (m + 1), T i) ∂(Measure.pi fun i : Fin m => τ (i + 1)) ∂(τ 0) := by
      rw [← h.map_eq, integral_map h.measurable.aemeasurable hm.aestronglyMeasurable]
      exact integral_prod (fun p : T 0 × (∀ i : Fin m, T (i + 1)) => prP S T Φ d (m + 1) g (F (m + 1)) y (cnF T m p)) ((h.integrable_comp hm.aestronglyMeasurable).2 hint)
    rw [h1, hrF 0 (Nat.succ_pos m) y hy]
    -- almost every first variable
    have h2 : ∀ᵐ a ∂(τ 0), G 0 y a * A 1 (Φ 0 y a) < ⊤ := by
      have h3 := hr 0 (Nat.succ_pos m) y
      by_cases hAm : AEMeasurable (fun a => G 0 y a * A 1 (Φ 0 y a)) (τ 0)
      · exact ae_lt_top' hAm (h3 ▸ hy)
      · -- `A 1` is measurable, as an integral with a parameter
        exfalso
        refine hAm (Measurable.aemeasurable ?_)
        have h4 : Measurable (A 1) := by
          have h5 : A 1 = fun y' => ∫⁻ t : (∀ i : Fin m, T (i + 1)), prP (fun i => S (i + 1)) (fun i => T (i + 1)) (fun i => Φ (i + 1)) (fun i => d (i + 1)) m (fun i => G (i + 1)) (A (m + 1)) y' t ∂(Measure.pi fun i : Fin m => τ (i + 1)) :=
            funext fun y' => chain_l m (fun i => S (i + 1)) (fun i => T (i + 1)) (fun i => τ (i + 1)) (fun i => Φ (i + 1)) (fun i => hΦ (i + 1)) (fun i => d (i + 1)) (fun i => G (i + 1)) (fun i => hG (i + 1)) (fun i => A (i + 1)) hA (fun i hi y' => hr (i + 1) (by omega) y') y'
          rw [h5]
          exact (ms_prP (fun i => S (i + 1)) (fun i => T (i + 1)) (fun i => Φ (i + 1)) (fun i => hΦ (i + 1)) (fun i => d (i + 1)) m (fun i => G (i + 1)) (fun i => hG (i + 1)) (A (m + 1)) hA).lintegral_prod_right'
        exact ((hG 0).comp measurable_prodMk_left).mul (h4.comp ((hΦ 0).comp measurable_prodMk_left))
    refine integral_congr_ae (h2.mono fun a ha => ?_)
    show g 0 y a * F 1 (Φ 0 y a) = ∫ t : (∀ i : Fin m, T (i + 1)), prP S T Φ d (m + 1) g (F (m + 1)) y (Fin.cons a t : ∀ i : Fin (m + 1), T i) ∂(Measure.pi fun i : Fin m => τ (i + 1))
    simp only [prP_cons]
    rw [integral_const_mul]
    by_cases hg0 : g 0 y a = 0
    · rw [hg0, zero_mul, zero_mul]
    · congr 1
      have h6 : A 1 (Φ 0 y a) ≠ ⊤ := by
        intro h7
        have h8 : G 0 y a ≠ 0 := by
          intro h9
          have := hgG 0 y a
          rw [h9] at this
          exact hg0 (enorm_eq_zero.1 (le_antisymm this bot_le))
        rw [h7, ENNReal.mul_top h8] at ha
        exact lt_irrefl _ ha
      exact (ih (fun i => S (i + 1)) (fun i => T (i + 1)) (fun i => τ (i + 1)) (fun i => Φ (i + 1)) (fun i => hΦ (i + 1)) (fun i => d (i + 1)) (fun i => G (i + 1)) (fun i => hG (i + 1)) (fun i => A (i + 1)) hA (fun i hi y' => hr (i + 1) (by omega) y')
        (fun i => g (i + 1)) (fun i => hg (i + 1)) (fun i => hgG (i + 1)) (fun i => F (i + 1)) hF hFA (fun i hi y' => hrF (i + 1) (by omega) y') (Φ 0 y a) h6).2

end Chain

end OsP

end

end PaperLean
