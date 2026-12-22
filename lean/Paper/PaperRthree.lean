import PaperMainNT
/-! What the clause `NonTriv` says. No sorry. -/
set_option autoImplicit false
open MeasureTheory Filter Topology Higgs3dCurv HiggsBridge PaperLean
namespace R3
noncomputable section

/-! ## 1. the old counterexample is excluded -/

theorem not_nonTriv_of_factor {Z : Source → ℂ} (h : ∀ a : Elt, a.IsPos → Sform Z a a = Sbar Z a * Sval Z a) : ¬ NonTriv Z :=
  fun ⟨a, ha, hne⟩ => hne (h a ha)

/-- R2's counterterm: every clause of `GoalStatement` holds, a continuum limit exists, and NO continuum limit satisfies `NonTriv`. -/
theorem old_witness_excluded [LamR] (hS : LitScalar) (hG : LitGauge) :
    ∃ δbar : ℝ, 0 < δbar ∧ δbar ≤ (10 : ℝ) ^ (-399 : ℤ) ∧ ∀ δ₀ : ℝ, 0 < δ₀ → δ₀ ≤ δbar → ∃ ℓmin : ℝ, ∀ ℓ : ℝ, ℓmin ≤ ℓ →
      ∃ (j : ℕ) (C : ℝ) (δm : ℕ → ℕ → ℝ), 0 < j ∧ Even j ∧ (∀ N n, |δm N n| ≤ C / 5 ^ N) ∧ ∃ Zlev : ℕ → Source → ℂ,
        (∀ N, IsLevelLimit δ₀ ℓ δm j N (Zlev N)) ∧ (∃ Z, IsContinuumLimit Zlev Z) ∧
          (∀ Z, IsContinuumLimit Zlev Z → ReflectionPositive Z ∧ Gap (1 / δ₀) Z ∧ ¬ NonTriv Z) ∧
          ¬ (∃ Z, IsContinuumLimit Zlev Z ∧ NonTriv Z) := by
  obtain ⟨δbar, h0, h1, H⟩ := R2.main_infinite_mass hS hG
  refine ⟨δbar, h0, h1, fun δ₀ hδ hle => ?_⟩
  obtain ⟨ℓmin, h⟩ := H δ₀ hδ hle
  refine ⟨ℓmin, fun ℓ hℓ => ?_⟩
  obtain ⟨j, C, δm, a1, a2, a3, Zlev, a4, a5, a6⟩ := h ℓ hℓ
  exact ⟨j, C, δm, a1, a2, a3, Zlev, a4, a5, fun Z hZ => ⟨(a6 Z hZ).1, (a6 Z hZ).2.1 _ (by positivity), not_nonTriv_of_factor (a6 Z hZ).2.2⟩,
    fun ⟨Z, hZ, hN⟩ => not_nonTriv_of_factor (a6 Z hZ).2.2 hN⟩

/-- the constant functional does not satisfy `NonTriv`. -/
theorem const_not_nonTriv (Z : Source → ℂ) (h : ∀ f, IsTest f → Z f = 1) : ¬ NonTriv Z := by
  obtain ⟨-, h2, -, -⟩ := R2.const_ok 1 Z h
  exact not_nonTriv_of_factor fun a ha => R2.factor_elt h2 (fun μ _ => (R2.const_ok μ Z h).2.2.2) a ha

/-! ## 2. no junk: `NonTriv` reads `Z` on test sources only -/

theorem nonTriv_congr {Z Z' : Source → ℂ} (h : ∀ f, IsTest f → Z f = Z' f) : NonTriv Z ↔ NonTriv Z' := by
  have key : ∀ a : Elt, a.IsPos → Sform Z a a = Sform Z' a a ∧ Sbar Z a = Sbar Z' a ∧ Sval Z a = Sval Z' a := fun a ha => by
    refine ⟨?_, ?_, ?_⟩
    · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [h _ (isTest_sub_B _ _ (ha j).1 (isTest_theta_B _ (ha i).1))]
    · exact Finset.sum_congr rfl fun i _ => by rw [h _ (isTest_neg_A (isTest_theta_B _ (ha i).1))]
    · exact Finset.sum_congr rfl fun i _ => by rw [h _ (ha i).1]
  constructor
  · rintro ⟨a, ha, hne⟩
    obtain ⟨e1, e2, e3⟩ := key a ha
    exact ⟨a, ha, by rwa [← e1, ← e2, ← e3]⟩
  · rintro ⟨a, ha, hne⟩
    obtain ⟨e1, e2, e3⟩ := key a ha
    exact ⟨a, ha, by rwa [e1, e2, e3]⟩

/-! ## 3. `S(Θa) = conj S(a)`: the two sides of `NonTriv` are the second moment and the squared mean -/

theorem posTime_zero : PositiveTime (0 : Source) := by
  have h : tsupport (0 : Source) = ∅ := by
    rw [tsupport_eq_empty_iff]
  unfold PositiveTime
  rw [h]; exact Set.empty_subset _

theorem theta_zero : θ (0 : Source) = 0 := by funext x i j; simp [θ]

def pr (c₁ c₂ : ℂ) (f g : Source) : Elt := ⟨2, ![c₁, c₂], ![f, g]⟩

theorem pr_pos {c₁ c₂ : ℂ} {f g : Source} (hf : IsTest f) (hf' : PositiveTime f) (hg : IsTest g) (hg' : PositiveTime g) : (pr c₁ c₂ f g).IsPos := by
  intro i
  fin_cases i
  · exact ⟨hf, hf'⟩
  · exact ⟨hg, hg'⟩

theorem pr_form (Z : Source → ℂ) (c₁ c₂ : ℂ) (f g : Source) : Sform Z (pr c₁ c₂ f g) (pr c₁ c₂ f g) =
    star c₁ * c₁ * Z (f - θ f) + star c₁ * c₂ * Z (g - θ f) + (star c₂ * c₁ * Z (f - θ g) + star c₂ * c₂ * Z (g - θ g)) := by
  unfold Sform pr
  simp [Fin.sum_univ_two]

/-- reflection positivity makes the form Hermitian. -/
theorem herm {Z : Source → ℂ} (hR : ReflectionPositive Z) {f g : Source} (hf : IsTest f) (hf' : PositiveTime f) (hg : IsTest g) (hg' : PositiveTime g) :
    Z (g - θ f) = star (Z (f - θ g)) := by
  have h1 := fun c₁ c₂ => (hR (pr c₁ c₂ f g) (pr_pos hf hf' hg hg')).2
  simp only [pr_form] at h1
  have a1 := h1 1 0
  have a2 := h1 0 1
  have a3 := h1 1 1
  have a4 := h1 1 Complex.I
  simp [Complex.add_im, Complex.mul_im] at a1 a2 a3 a4
  apply Complex.ext
  · simp; linarith
  · simp; linarith

theorem sbar_eq {Z : Source → ℂ} (hR : ReflectionPositive Z) (a : Elt) (ha : a.IsPos) : Sbar Z a = star (Sval Z a) := by
  unfold Sbar Sval
  rw [star_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := herm hR (ha i).1 (ha i).2 R2.isTest_zero posTime_zero
  rw [zero_sub, theta_zero, sub_zero] at h
  rw [h, star_mul']

theorem prod_eq {Z : Source → ℂ} (hR : ReflectionPositive Z) (a : Elt) (ha : a.IsPos) : Sbar Z a * Sval Z a = ((‖Sval Z a‖ ^ 2 : ℝ) : ℂ) := by
  rw [sbar_eq hR a ha, Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- `a - s·1`. -/
def sh (a : Elt) (s : ℂ) : Elt := ⟨a.len + 1, Fin.cons (-s) a.c, Fin.cons 0 a.f⟩

theorem sh_pos {a : Elt} (ha : a.IsPos) (s : ℂ) : (sh a s).IsPos := by
  intro i
  refine Fin.cases ?_ (fun i => ?_) i
  · exact ⟨R2.isTest_zero, posTime_zero⟩
  · exact ha i

theorem sh_form (Z : Source → ℂ) (a : Elt) (s : ℂ) (h1 : Z 0 = 1) :
    Sform Z (sh a s) (sh a s) = star s * s - star s * Sval Z a - Sbar Z a * s + Sform Z a a := by
  unfold Sform sh Sval Sbar
  simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, theta_zero, sub_zero, zero_sub, neg_zero, h1, star_neg, Finset.sum_add_distrib]
  rw [Finset.mul_sum, Finset.sum_mul]
  have e1 : ∀ x : Fin a.len, -star s * a.c x * Z (a.f x) = -(star s * (a.c x * Z (a.f x))) := fun x => by ring
  have e2 : ∀ x : Fin a.len, star (a.c x) * -s * Z (-θ (a.f x)) = -(star (a.c x) * Z (-θ (a.f x)) * s) := fun x => by ring
  simp only [e1, e2, Finset.sum_neg_distrib]
  ring

/-- the second moment is at least the squared mean: `S(Θa·a) - |S(a)|²` is the norm squared of the vector `a - S(a)·1`. -/
theorem defect_nonneg {Z : Source → ℂ} (hR : ReflectionPositive Z) (h1 : Z 0 = 1) (a : Elt) (ha : a.IsPos) :
    Sform Z a a = ((Sform Z a a).re : ℂ) ∧ ‖Sval Z a‖ ^ 2 ≤ (Sform Z a a).re ∧ Sform Z (sh a (Sval Z a)) (sh a (Sval Z a)) = Sform Z a a - ((‖Sval Z a‖ ^ 2 : ℝ) : ℂ) := by
  have e0 : Sform Z a a = ((Sform Z a a).re : ℂ) := Complex.ext (by simp) (by simpa using (hR a ha).2)
  have e1 : Sform Z (sh a (Sval Z a)) (sh a (Sval Z a)) = Sform Z a a - ((‖Sval Z a‖ ^ 2 : ℝ) : ℂ) := by
    rw [sh_form Z a _ h1, prod_eq hR a ha, sbar_eq hR a ha |>.symm, prod_eq hR a ha]; ring
  refine ⟨e0, ?_, e1⟩
  have h2 := (hR _ (sh_pos ha (Sval Z a))).1
  rw [e1, Complex.sub_re, Complex.ofReal_re] at h2
  linarith

/-- **`NonTriv` in plain words**: some vector `a` has a second moment strictly larger than its squared mean. -/
theorem nonTriv_iff_lt {Z : Source → ℂ} (hR : ReflectionPositive Z) (h1 : Z 0 = 1) : NonTriv Z ↔ ∃ a : Elt, a.IsPos ∧ ‖Sval Z a‖ ^ 2 < (Sform Z a a).re := by
  constructor
  · rintro ⟨a, ha, hne⟩
    obtain ⟨e0, e1, -⟩ := defect_nonneg hR h1 a ha
    refine ⟨a, ha, lt_of_le_of_ne e1 fun h => hne ?_⟩
    rw [prod_eq hR a ha, h, ← e0]
  · rintro ⟨a, ha, hlt⟩
    refine ⟨a, ha, fun h => ?_⟩
    rw [prod_eq hR a ha] at h
    rw [h, Complex.ofReal_re] at hlt
    exact lt_irrefl _ hlt

/-- **one exponential is enough**: `NonTriv` holds iff for ONE source `f` at positive time `exp(iΦ(f))` and its mirror image are correlated. -/
theorem nonTriv_iff_single {Z : Source → ℂ} (hR : ReflectionPositive Z) (h1 : Z 0 = 1) :
    NonTriv Z ↔ ∃ f : Source, IsTest f ∧ PositiveTime f ∧ ‖Z f‖ ^ 2 < (Z (f - θ f)).re := by
  let e : Source → Elt := fun f => ⟨1, fun _ => 1, fun _ => f⟩
  have he : ∀ f, Sval Z (e f) = Z f ∧ Sform Z (e f) (e f) = Z (f - θ f) := fun f => by simp [e, Sval, Sform]
  constructor
  · rintro ⟨a, ha, hne⟩
    by_contra hcon
    push_neg at hcon
    have hz : ∀ f, IsTest f → PositiveTime f → Z (f - θ f) = ((‖Z f‖ ^ 2 : ℝ) : ℂ) := fun f hf hf' => by
      obtain ⟨e0, e1, -⟩ := defect_nonneg hR h1 (e f) fun _ => ⟨hf, hf'⟩
      rw [(he f).2, (he f).1] at e1
      rw [(he f).2] at e0
      rw [e0, le_antisymm (hcon f hf hf') e1]
    have hh : ∀ f, IsTest f → PositiveTime f → Z (-(θ f)) = star (Z f) := fun f hf hf' => by
      have h := herm hR hf hf' R2.isTest_zero posTime_zero
      rwa [zero_sub, theta_zero, sub_zero] at h
    have ht : ∀ f g, IsTest f → PositiveTime f → IsTest g → PositiveTime g → Z (g - θ f) = Z (-(θ f)) * Z g := fun f g hf hf' hg hg' => by
      set T : ℂ := Z (g - θ f) - star (Z f) * Z g with hT
      have hT' : Z (f - θ g) - star (Z g) * Z f = star T := by
        rw [hT, star_sub, star_mul', star_star, ← herm hR hg hg' hf hf']; ring
      obtain ⟨-, -, e1⟩ := defect_nonneg hR h1 (pr 1 (-star T) f g) (pr_pos hf hf' hg hg')
      have e2 := (hR _ (sh_pos (pr_pos (c₁ := 1) (c₂ := -star T) hf hf' hg hg') (Sval Z (pr 1 (-star T) f g)))).1
      rw [e1, ← prod_eq hR _ (pr_pos hf hf' hg hg'), sbar_eq hR _ (pr_pos hf hf' hg hg'), pr_form] at e2
      have e3 : Sval Z (pr 1 (-star T) f g) = Z f - star T * Z g := by
        unfold Sval pr; simp [Fin.sum_univ_two]; ring
      have e4 : star (1 : ℂ) * 1 * Z (f - θ f) + star (1 : ℂ) * -star T * Z (g - θ f) + (star (-star T) * 1 * Z (f - θ g) + star (-star T) * -star T * Z (g - θ g))
          - star (Z f - star T * Z g) * (Z f - star T * Z g) = -2 * (star T * T) := by
        have q1 : Z (g - θ f) = T + star (Z f) * Z g := by rw [hT]; ring
        have q2 : Z (f - θ g) = star T + star (Z g) * Z f := by rw [← hT']; ring
        have q3 : ∀ w : ℂ, ((‖w‖ ^ 2 : ℝ) : ℂ) = star w * w := fun w => by rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        rw [q1, q2, hz f hf hf', hz g hg hg', q3, q3]
        simp only [star_sub, star_mul', star_neg, star_star, star_one]
        ring
      rw [e3, e4] at e2
      have e5 : (-2 * (star T * T)).re = -2 * ‖T‖ ^ 2 := by
        have : star T * T = ((‖T‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        rw [this, show (-2 : ℂ) = ((-2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_mul, Complex.ofReal_re]
      rw [e5] at e2
      have e6 : ‖T‖ = 0 := by nlinarith [norm_nonneg T]
      rw [hh f hf hf']
      exact sub_eq_zero.1 (norm_eq_zero.1 e6)
    refine hne ?_
    unfold Sform Sbar Sval
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [ht _ _ (ha i).1 (ha i).2 (ha j).1 (ha j).2]; ring
  · rintro ⟨f, hf, hf', hlt⟩
    refine (nonTriv_iff_lt hR h1).2 ⟨e f, fun _ => ⟨hf, hf'⟩, ?_⟩
    rw [(he f).1, (he f).2]; exact hlt

/-! ## 4. consequences: a finite mass, and a field that fluctuates -/

theorem gap_mono {Z : Source → ℂ} (hR : ReflectionPositive Z) {μ μ' : ℝ} (h : μ' ≤ μ) (hg : Gap μ Z) : Gap μ' Z := by
  intro a b ha hb t ht
  refine (hg a b ha hb t ht).trans ?_
  have h1 := (hR a ha).1
  have h2 := (hR b hb).1
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) h1) h2
  nlinarith

theorem shift_pos {t : ℝ} (ht : 0 ≤ t) {f : Source} (hf : PositiveTime f) : PositiveTime (shift t f) := by
  intro x hx
  have h := hf (LimP.shift_supp _ _ hx)
  have e2 : (x - t • (Pi.single 2 1 : R3)) 2 = x 2 - t := by simp
  have h' : 0 < (x - t • (Pi.single 2 1 : R3)) 2 := h
  rw [e2] at h'
  show 0 < x 2
  linarith

/-- **`NonTriv` is the same as a finite mass**: the rates of decay are bounded. -/
theorem finite_mass {Z : Source → ℂ} (hR : ReflectionPositive Z) (hI : TimeInvariant Z) (hT : TimeContinuous Z) : NonTriv Z ↔ ∃ μ₀ : ℝ, 0 < μ₀ ∧ ∀ μ, μ₀ ≤ μ → ¬ Gap μ Z := by
  constructor
  · intro hN
    by_contra hcon
    push_neg at hcon
    refine not_nonTriv_of_factor (fun a ha => R2.factor_elt hT (fun μ hμ => ?_) a ha) hN
    obtain ⟨μ', h1, h2⟩ := hcon μ hμ
    exact gap_mono hR h1 h2
  · rintro ⟨μ₀, h0, hμ⟩
    by_contra hN
    unfold NonTriv at hN
    push_neg at hN
    -- the truncated form vanishes, so every rate is allowed
    refine hμ μ₀ le_rfl fun a b ha hb t ht => ?_
    have h3 : SformShift Z t a b = Sbar Z a * Sval Z b := by
      unfold SformShift Sbar Sval
      rw [Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [LimP.pol hN (ha i).1 (isTest_shift_B t _ (hb j).1) (ha i).2 (shift_pos ht (hb j).2), hI t _ (hb j).1]
      ring
    rw [h3, sub_self, norm_zero]
    have h1 := (hR a ha).1
    have h2 := (hR b hb).1
    have h4 := (Real.exp_pos (-2 * μ₀ * t)).le
    have : 0 ≤ Real.exp (-2 * μ₀ * t) * (Sform Z a a).re * (Sform Z b b).re := mul_nonneg (mul_nonneg h4 h1) h2
    simpa using this

theorem norm_le_one [LamR] {δ₀ ℓ : ℝ} (hδ : 0 < δ₀) {j N₀ : ℕ} {δm : ℕ → ℕ → ℝ} {Zlev : ℕ → Source → ℂ} (H : ∀ N, N₀ ≤ N → IsLevelLimit δ₀ ℓ δm j N (Zlev N))
    {Z : Source → ℂ} (hZ : IsContinuumLimit Zlev Z) {f : Source} (hf : IsTest f) : ‖Z f‖ ≤ 1 :=
  LimP.pass H hZ (fun q => ‖q.1‖) (by fun_prop) 1 hf hf ⟨0, fun N _ => ⟨0, fun n _ _ => R2.Zbox_norm_le δ₀ ℓ _ hδ N n f⟩⟩

/-- **what `NonTriv` says for a continuum limit of the model**: there is ONE smooth source `f` with compact support at positive time such that
`|Z(f)|² < Z(f - θf) ≤ 1`: `exp(iΦ(f))` and its mirror image are correlated, and `Φ(f)` is not deterministic. -/
theorem nonTriv_model [LamR] {δ₀ ℓ : ℝ} (hδ : 0 < δ₀) {j N₀ : ℕ} (hj : 0 < j) {δm : ℕ → ℕ → ℝ} {Zlev : ℕ → Source → ℂ} (H : ∀ N, N₀ ≤ N → IsLevelLimit δ₀ ℓ δm j N (Zlev N))
    {Z : Source → ℂ} (hZ : IsContinuumLimit Zlev Z) (hR : ReflectionPositive Z) :
    NonTriv Z ↔ ∃ f : Source, IsTest f ∧ PositiveTime f ∧ ‖Z f‖ < 1 ∧ (Z (f - θ f)).im = 0 ∧ ‖Z f‖ ^ 2 < (Z (f - θ f)).re ∧ (Z (f - θ f)).re ≤ 1 := by
  rw [nonTriv_iff_single hR (R2.continuum_zero hδ hj H hZ)]
  constructor
  · rintro ⟨f, hf, hf', hlt⟩
    have h1 : (Z (f - θ f)).re ≤ 1 := (Complex.re_le_norm _).trans (norm_le_one hδ H hZ (isTest_sub_B _ _ hf (isTest_theta_B _ hf)))
    have h2 := (hR ⟨1, fun _ => 1, fun _ => f⟩ fun _ => ⟨hf, hf'⟩).2
    have h3 : Sform Z ⟨1, fun _ => 1, fun _ => f⟩ ⟨1, fun _ => 1, fun _ => f⟩ = Z (f - θ f) := by simp [Sform]
    rw [h3] at h2
    exact ⟨f, hf, hf', by nlinarith [norm_nonneg (Z f)], h2, hlt, h1⟩
  · rintro ⟨f, hf, hf', -, -, hlt, -⟩
    exact ⟨f, hf, hf', hlt⟩

/-- without `NonTriv` the field is independent across every time plane. -/
theorem triv_iff_independent {Z : Source → ℂ} (hI : TimeInvariant Z) (hn : ¬ NonTriv Z) {f g : Source} (hf : IsTest f) (hg : IsTest g) (a : ℝ)
    (sf : ∀ x ∈ tsupport f, x 2 < a) (sg : ∀ x ∈ tsupport g, a < x 2) : Z (f + g) = Z f * Z g := by
  unfold NonTriv at hn
  push_neg at hn
  exact LimP.fac hn hI hf hg a sf sg

/-! # PART 2: the clauses of `GoalNT` do not fix the theory -/

/-! ## 5. change of the unit of length -/

def sc (c a : ℝ) (f : Source) : Source := fun x i j => c * f (a • x) i j

theorem sc_sub (c a : ℝ) (f g : Source) : sc c a (f - g) = sc c a f - sc c a g := by funext x i j; simp [sc]; ring
theorem sc_neg (c a : ℝ) (f : Source) : sc c a (-f) = -sc c a f := by funext x i j; simp [sc]
theorem sc_theta (c a : ℝ) (f : Source) : sc c a (θ f) = θ (sc c a f) := by
  funext x i j
  have h : timeRefl (a • x) = a • timeRefl x := by funext l; simp only [timeRefl, Pi.smul_apply, smul_eq_mul]; ring
  simp only [sc, θ, h]; ring
theorem sc_shift (c : ℝ) {a : ℝ} (ha : a ≠ 0) (t : ℝ) (f : Source) : sc c a (shift t f) = shift (t / a) (sc c a f) := by
  funext x i j
  have h : a • x - t • (Pi.single 2 1 : R3) = a • (x - (t / a) • (Pi.single 2 1 : R3)) := by
    rw [smul_sub, smul_smul, mul_div_cancel₀ _ ha]
  simp only [sc, shift, h]
theorem sc_inv {c a : ℝ} (hc : c ≠ 0) (ha : a ≠ 0) (f : Source) : sc c a (sc c⁻¹ a⁻¹ f) = f := by
  funext x i j
  simp only [sc, smul_smul, inv_mul_cancel₀ ha, one_smul, mul_inv_cancel_left₀ hc]

theorem sc_supp (c a : ℝ) (f : Source) : tsupport (sc c a f) ⊆ {x | a • x ∈ tsupport f} := by
  refine closure_minimal ?_ ((isClosed_tsupport f).preimage (continuous_const_smul a))
  intro x hx
  refine subset_tsupport _ fun h => hx ?_
  funext i j; simp [sc, h]

theorem sc_test (c : ℝ) {a : ℝ} (ha : a ≠ 0) {f : Source} (hf : IsTest f) : IsTest (sc c a f) := by
  refine ⟨?_, ?_, fun x i j => ?_⟩
  · have h1 : ContDiff ℝ (⊤ : ℕ∞) fun x : R3 => f (a • x) := hf.1.comp (contDiff_const_smul a)
    exact contDiff_pi.2 fun i => contDiff_pi.2 fun j => contDiff_const.mul (contDiff_pi.1 (contDiff_pi.1 h1 i) j)
  · have h1 : IsCompact {x : R3 | a • x ∈ tsupport f} := (Homeomorph.smulOfNeZero a ha).isClosedEmbedding.isCompact_preimage hf.2.1
    exact h1.of_isClosed_subset (isClosed_tsupport _) (sc_supp c a f)
  · simp only [sc]; rw [hf.2.2]; ring

theorem sc_pos (c : ℝ) {a : ℝ} (ha : 0 < a) {f : Source} (hf : PositiveTime f) : PositiveTime (sc c a f) := by
  intro x hx
  have h : 0 < (a • x) 2 := hf (sc_supp c a f hx)
  rw [Pi.smul_apply, smul_eq_mul] at h
  exact (mul_pos_iff_of_pos_left ha).1 h

def scE (c a : ℝ) (e : Elt) : Elt := ⟨e.len, e.c, fun i => sc c a (e.f i)⟩

theorem scE_pos (c : ℝ) {a : ℝ} (ha : 0 < a) {e : Elt} (he : e.IsPos) : (scE c a e).IsPos := fun i => ⟨sc_test c ha.ne' (he i).1, sc_pos c ha (he i).2⟩

theorem scE_inv {c a : ℝ} (hc : c ≠ 0) (ha : a ≠ 0) (e : Elt) : scE c a (scE c⁻¹ a⁻¹ e) = e := by
  unfold scE; simp only [sc_inv hc ha]

/-- the functional read in another unit of length. -/
def rd (c a : ℝ) (Z : Source → ℂ) : Source → ℂ := fun f => Z (sc c a f)

theorem rd_form (c a : ℝ) (Z : Source → ℂ) (x y : Elt) : Sform (rd c a Z) x y = Sform Z (scE c a x) (scE c a y) := by
  unfold Sform rd scE; simp only [sc_sub, sc_theta]
theorem rd_bar (c a : ℝ) (Z : Source → ℂ) (x : Elt) : Sbar (rd c a Z) x = Sbar Z (scE c a x) := by
  unfold Sbar rd scE; simp only [sc_neg, sc_theta]
theorem rd_val (c a : ℝ) (Z : Source → ℂ) (x : Elt) : Sval (rd c a Z) x = Sval Z (scE c a x) := rfl
theorem rd_shift (c : ℝ) {a : ℝ} (ha : a ≠ 0) (Z : Source → ℂ) (t : ℝ) (x y : Elt) : SformShift (rd c a Z) t x y = SformShift Z (t / a) (scE c a x) (scE c a y) := by
  unfold SformShift rd scE; simp only [sc_sub, sc_theta, sc_shift c ha]

theorem rd_rp (c : ℝ) {a : ℝ} (ha : 0 < a) {Z : Source → ℂ} (h : ReflectionPositive Z) : ReflectionPositive (rd c a Z) := fun x hx => by
  rw [rd_form]; exact h _ (scE_pos c ha hx)

theorem rd_gap (c : ℝ) {a : ℝ} (ha : 0 < a) {Z : Source → ℂ} {μ : ℝ} (h : Gap μ Z) : Gap (μ / a) (rd c a Z) := fun x y hx hy t ht => by
  rw [rd_form, rd_form, rd_bar, rd_val, rd_shift c ha.ne']
  have := h _ _ (scE_pos c ha hx) (scE_pos c ha hy) (t / a) (by positivity)
  rwa [show -2 * μ * (t / a) = -2 * (μ / a) * t by ring] at this

theorem rd_nt {c a : ℝ} (hc : c ≠ 0) (ha : 0 < a) {Z : Source → ℂ} (h : NonTriv Z) : NonTriv (rd c a Z) := by
  obtain ⟨x, hx, hne⟩ := h
  refine ⟨scE c⁻¹ a⁻¹ x, scE_pos _ (inv_pos.2 ha) hx, ?_⟩
  rwa [rd_form, rd_bar, rd_val, scE_inv hc ha.ne']

theorem rd_ti (c : ℝ) {a : ℝ} (ha : a ≠ 0) {Z : Source → ℂ} (h : TimeInvariant Z) : TimeInvariant (rd c a Z) := fun t f hf => by
  unfold rd; rw [sc_shift c ha, h _ _ (sc_test c ha hf)]

theorem rd_tc (c : ℝ) {a : ℝ} (ha : 0 < a) {Z : Source → ℂ} (h : TimeContinuous Z) : TimeContinuous (rd c a Z) := fun f₁ f₂ h1 h2 p1 p2 => by
  have := h _ _ (sc_test c ha.ne' h1) (sc_test c ha.ne' h2) (sc_pos c ha p1) (sc_pos c ha p2)
  have h3 : ContinuousOn ((fun t : ℝ => Z (shift t (sc c a f₂) - θ (sc c a f₁))) ∘ fun t => t / a) (Set.Ici 0) :=
    this.comp (continuous_id.div_const a).continuousOn fun t ht => div_nonneg (Set.mem_Ici.1 ht) ha.le
  refine h3.congr fun t _ => ?_
  simp only [rd, sc_sub, sc_theta, sc_shift c ha.ne', Function.comp]

/-! ## 6. the box functional at level `N' + k` is the box functional at level `N'` in another unit of length -/

/-- the constant of the field. -/
def cf5 (k : ℕ) : ℝ := (Real.sqrt (5 ^ k) ^ 3)⁻¹
theorem cf5_ne (k : ℕ) : cf5 k ≠ 0 := by unfold cf5; positivity

theorem Phi_sc (δ₀ e : ℝ) (N' k n : ℕ) [NeZero n] (f : Source) (B : Bond n → ℝ) (m : Plaq n → ℤ) :
    Phi n (eps δ₀ (N' + k)) e f B m = Phi n (eps δ₀ N') e (sc (cf5 k) (5 ^ k)⁻¹ f) B m := by
  have h5 : (0 : ℝ) < 5 ^ k := by positivity
  have he : eps δ₀ N' = 5 ^ k * eps δ₀ (N' + k) := by unfold eps; rw [pow_add]; field_simp
  have hc : ∀ p : Plaq n, ((5 : ℝ) ^ k)⁻¹ • centre (eps δ₀ N') p = centre (eps δ₀ (N' + k)) p := fun p => by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, centre]
    rw [he]; field_simp
  unfold Phi sc
  simp only [hc]
  rw [he, Real.sqrt_mul h5.le, mul_pow, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hs : Real.sqrt (5 ^ k) ^ 3 * cf5 k = 1 := mul_inv_cancel₀ (by positivity)
  linear_combination (-(Real.sqrt (eps δ₀ (N' + k)) ^ 3 * (f (centre (eps δ₀ (N' + k)) p) p.2.1.1 p.2.1.2 * curv e B m p))) * hs

theorem Zbox_sc [LamR] (δ₀ ℓ dm' : ℝ) (N' k n : ℕ) (f : Source) :
    Zbox δ₀ ℓ (R2.bad δ₀ ℓ N' k dm') (N' + k) n f = Zbox δ₀ (R2.lv ℓ k) dm' N' n (sc (cf5 k) (5 ^ k)⁻¹ f) := by
  unfold Zbox
  split_ifs with h
  · rfl
  · haveI : NeZero n := ⟨h⟩
    unfold ZboxNZ
    rw [R2.boxExpect_tune]
    congr 1; funext _ B m
    rw [Phi_sc, R2.ef_lv]

/-! ## 7. the inner clauses of `GoalNT` -/

/-- the inner clauses of `GoalNT` for one pair `δ₀, ℓ`, with the gap `M`. -/
def Fam [LamR] (δ₀ ℓ : ℝ) (N₀ j : ℕ) (C M : ℝ) (δm : ℕ → ℕ → ℝ) (Zlev : ℕ → Source → ℂ) : Prop :=
  (∀ N n, |δm N n| ≤ C / 5 ^ N) ∧ (∀ N, N₀ ≤ N → IsLevelLimit δ₀ ℓ δm j N (Zlev N)) ∧ (∃ Z, IsContinuumLimit Zlev Z) ∧
    ∀ Z, IsContinuumLimit Zlev Z → ReflectionPositive Z ∧ Gap M Z ∧ NonTriv Z

theorem goalNT_iff_fam [LamR] : GoalNT ↔ ∃ δbar : ℝ, 0 < δbar ∧ δbar ≤ (10 : ℝ) ^ (-399 : ℤ) ∧ ∀ δ₀ : ℝ, 0 < δ₀ → δ₀ ≤ δbar →
    ∃ ℓmin : ℝ, ∀ ℓ : ℝ, ℓmin ≤ ℓ → ∃ (N₀ j : ℕ) (C m : ℝ) (δm : ℕ → ℕ → ℝ) (Zlev : ℕ → Source → ℂ), 0 < j ∧ Even j ∧ 0 < m ∧ Fam δ₀ ℓ N₀ j C (m / δ₀) δm Zlev := by
  unfold GoalNT Fam
  constructor
  · rintro ⟨δbar, h0, h1, H⟩
    refine ⟨δbar, h0, h1, fun δ₀ hδ hle => ?_⟩
    obtain ⟨ℓmin, H⟩ := H δ₀ hδ hle
    refine ⟨ℓmin, fun ℓ hℓ => ?_⟩
    obtain ⟨N₀, j, C, m, δm, a1, a2, a3, a4, Zlev, a5, a6, a7⟩ := H ℓ hℓ
    exact ⟨N₀, j, C, m, δm, Zlev, a1, a2, a3, a4, a5, a6, a7⟩
  · rintro ⟨δbar, h0, h1, H⟩
    refine ⟨δbar, h0, h1, fun δ₀ hδ hle => ?_⟩
    obtain ⟨ℓmin, H⟩ := H δ₀ hδ hle
    refine ⟨ℓmin, fun ℓ hℓ => ?_⟩
    obtain ⟨N₀, j, C, m, δm, Zlev, a1, a2, a3, a4, a5, a6, a7⟩ := H ℓ hℓ
    exact ⟨N₀, j, C, m, δm, a1, a2, a3, a4, Zlev, a5, a6, a7⟩

/-- the counterterm of the shifted theory. -/
def tun [LamR] (δ₀ ℓ : ℝ) (k : ℕ) (δm' : ℕ → ℕ → ℝ) : ℕ → ℕ → ℝ := fun N n => if 2 * k ≤ N then R2.bad δ₀ ℓ (N - k) k (δm' (N - k) n) else 0

/-- **the shift**: the clauses at `δ₀, ℓ + k (log 5)/2` with the gap `M` give the clauses at `δ₀, ℓ` with the gap `5^k M`. -/
theorem fam_shift [LamR] {δ₀ ℓ : ℝ} {j k : ℕ} {C₁ M : ℝ} {δm' : ℕ → ℕ → ℝ} {Z' : ℕ → Source → ℂ} (hC : 0 ≤ C₁)
    (h : Fam δ₀ (R2.lv ℓ k) 1 (j * 5 ^ k) (C₁ * Real.exp (-2 * R2.lv ℓ k)) M δm' Z') :
    ∃ Zlev, Fam δ₀ ℓ (2 * k + 1) j (C₁ * Real.exp (-2 * ℓ) + 8 * lamR * δ₀ ^ 2) (5 ^ k * M) (tun δ₀ ℓ k δm') Zlev := by
  obtain ⟨b1, b2, ⟨Z₀, hZ₀⟩, b4⟩ := h
  have h5 : (0 : ℝ) < (5 ^ k)⁻¹ := by positivity
  set c := cf5 k with hc
  have hc0 : c ≠ 0 := cf5_ne k
  set a : ℝ := (5 ^ k)⁻¹ with ha
  let Zlev : ℕ → Source → ℂ := fun N => rd c a (Z' (N - k))
  refine ⟨Zlev, ?_, ?_, ?_, ?_⟩
  · intro N n
    unfold tun
    split_ifs with hN
    · have e : N - k + k = N := by omega
      have := R2.bad_le δ₀ ℓ C₁ (δm' (N - k) n) (N - k) k (by omega) (b1 _ _)
      rwa [e] at this
    · rw [abs_zero]
      have : 0 ≤ C₁ * Real.exp (-2 * ℓ) := by positivity
      positivity
  · intro N hN
    have e : N - k + k = N := by omega
    obtain ⟨nk, h1, h2, h3⟩ := b2 (N - k) (by omega)
    refine ⟨nk, h1, fun i => ?_, fun f hf => ?_⟩
    · obtain ⟨q, hq, hq'⟩ := h2 i
      refine ⟨q, hq, hq'.trans ?_⟩
      calc q * (j * 5 ^ k) * 5 ^ (N - k) = q * j * 5 ^ (N - k + k) := by rw [pow_add]; ring
        _ = q * j * 5 ^ N := by rw [e]
    · refine (h3 _ (sc_test c h5.ne' hf)).congr fun i => ?_
      have := Zbox_sc δ₀ ℓ (δm' (N - k) (nk i)) (N - k) k (nk i) f
      rw [e] at this
      rw [← this]
      unfold tun
      rw [if_pos (by omega)]
  · obtain ⟨Nk, m1, m2, m3, m4⟩ := hZ₀
    refine ⟨rd c a Z₀, fun i => Nk i + k, fun x y hxy => Nat.add_lt_add_right (m1 hxy) k, fun f hf => ?_, rd_ti c h5.ne' m3, rd_tc c h5 m4⟩
    refine (m2 _ (sc_test c h5.ne' hf)).congr fun i => ?_
    show _ = Z' (Nk i + k - k) (sc c a f)
    rw [Nat.add_sub_cancel]
  · rintro Z ⟨Nk, m1, m2, m3, m4⟩
    have hge : ∀ i, i ≤ Nk i := m1.id_le
    have h5' : 0 < a⁻¹ := inv_pos.2 h5
    have hZ : IsContinuumLimit Z' (rd c⁻¹ a⁻¹ Z) := by
      refine ⟨fun i => Nk (i + k) - k, fun x y hxy => ?_, fun f hf => ?_, rd_ti _ h5'.ne' m3, rd_tc _ h5' m4⟩
      · have q1 := m1 (show x + k < y + k by omega)
        have q2 := hge (x + k)
        show Nk (x + k) - k < Nk (y + k) - k
        omega
      · have q := (m2 _ (sc_test c⁻¹ h5'.ne' hf)).comp (tendsto_add_atTop_nat k)
        refine q.congr fun i => ?_
        show Z' (Nk (i + k) - k) (sc c a (sc c⁻¹ a⁻¹ f)) = _
        rw [sc_inv hc0 h5.ne']
    obtain ⟨p1, p2, p3⟩ := b4 _ hZ
    have e : rd c a (rd c⁻¹ a⁻¹ Z) = Z := by
      funext f
      have := sc_inv (inv_ne_zero hc0) (inv_ne_zero h5.ne') f
      rw [inv_inv c, inv_inv a] at this
      show Z (sc c⁻¹ a⁻¹ (sc c a f)) = Z f
      rw [this]
    have g := rd_gap c h5 p2
    have e' : M / a = 5 ^ k * M := by rw [ha, div_inv_eq_mul, mul_comm]
    rw [e, e'] at g
    exact ⟨e ▸ rd_rp c h5 p1, g, e ▸ rd_nt hc0 h5 p3⟩

/-! ## 8. the families that the proof of `mainThmNT` gives, for one step `j 5^k` of the sides -/

theorem gapAt_mul [LamR] {δ₀ : ℝ} {hδ : 0 < δ₀} {ℓ : ℝ} {j N : ℕ} {dm : ℕ → ℝ} {m : ℝ} (c : ℕ) (hc : 0 < c) (h : R2.GapAt δ₀ hδ ℓ j N dm m) : R2.GapAt δ₀ hδ ℓ (j * c) N dm m := by
  intro F h1 h2 h3
  obtain ⟨K, hK, H⟩ := h F h1 h2 h3
  refine ⟨K, hK, fun q hq => ?_⟩
  obtain ⟨M₁, HM⟩ := H (q * c) (by positivity)
  refine ⟨M₁, fun M _ hd hM => ?_⟩
  have h4 := HM M ((Dvd.intro c rfl).trans hd) hM
  have e1 : q * c * j * 5 ^ N = q * (j * c) * 5 ^ N := by ring
  have e2 : ((q * c : ℕ) : ℝ) * j = (q : ℝ) * ((j * c : ℕ) : ℝ) := by push_cast; ring
  rwa [e1, e2] at h4

theorem flucAt_mul [LamR] {δ₀ : ℝ} {hδ : 0 < δ₀} {ℓ : ℝ} {j N : ℕ} {dm : ℕ → ℝ} {n₀ : ℕ} {c₁ : ℝ} (c : ℕ) (hc : 0 < c) (h : FlucAt δ₀ hδ ℓ j N dm n₀ c₁) : FlucAt δ₀ hδ ℓ (j * c) N dm n₀ c₁ := by
  intro n _ hadm hn
  obtain ⟨q, hq, hq'⟩ := hadm
  exact h n ⟨q * c, by positivity, hq'.trans (by ring)⟩ hn

/-- `goalNT_of` (PaperNtV, same proof) with the constants kept. -/
theorem fam_of [LamR] (δbar : ℝ) (h0 : 0 < δbar) (h1 : δbar ≤ (10 : ℝ) ^ (-399 : ℤ)) (j : ℝ → ℕ) (m C₁ ℓmin : ℝ → ℝ)
    (H : ∀ (δ₀ : ℝ) (hδ : 0 < δ₀), δ₀ ≤ δbar → 0 < j δ₀ ∧ Even (j δ₀) ∧ 0 < m δ₀ ∧ ∀ ℓ : ℝ, ℓmin δ₀ ≤ ℓ → ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ N : ℕ, 1 ≤ N → ∃ (dm : ℕ → ℝ) (n₀ : ℕ),
      (∀ n, |dm n| ≤ C₁ δ₀ * Real.exp (-2 * ℓ) / 5 ^ N) ∧ R2.GapAt δ₀ hδ ℓ (j δ₀) N dm (m δ₀) ∧ FlucAt δ₀ hδ ℓ (j δ₀) N dm n₀ c₁) :
    ∀ δ₀ : ℝ, 0 < δ₀ → δ₀ ≤ δbar → 0 ≤ C₁ δ₀ ∧ ∀ ℓ : ℝ, ℓmin δ₀ ≤ ℓ → ∃ δm, Fam δ₀ ℓ 1 (j δ₀) (C₁ δ₀ * Real.exp (-2 * ℓ)) (m δ₀ / δ₀) δm (R2.Zl δ₀ ℓ (j δ₀) δm) := by
  classical
  have hC1 : ∀ δ₀ : ℝ, 0 < δ₀ → δ₀ ≤ δbar → 0 ≤ C₁ δ₀ := fun δ₀ hδ hle => by
    obtain ⟨-, -, -, a4⟩ := H δ₀ hδ hle
    obtain ⟨c₁, -, b2⟩ := a4 _ le_rfl
    obtain ⟨dm, n₀, e1, -⟩ := b2 1 le_rfl
    have e2 := (abs_nonneg _).trans (e1 0)
    by_contra h
    have : C₁ δ₀ * Real.exp (-2 * ℓmin δ₀) / 5 ^ 1 < 0 := div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (not_le.1 h) (Real.exp_pos _)) (by norm_num)
    linarith
  have g2 : ∀ δ₀ ℓ : ℝ, ∃ (c₁ : ℝ) (δm : ℕ → ℕ → ℝ) (n₀ : ℕ → ℕ), ∀ hδ : 0 < δ₀, δ₀ ≤ δbar → ℓmin δ₀ ≤ ℓ →
      0 < c₁ ∧ (∀ N n, |δm N n| ≤ C₁ δ₀ * Real.exp (-2 * ℓ) / 5 ^ N) ∧ ∀ N, 1 ≤ N → R2.GapAt δ₀ hδ ℓ (j δ₀) N (δm N) (m δ₀) ∧ FlucAt δ₀ hδ ℓ (j δ₀) N (δm N) (n₀ N) c₁ := fun δ₀ ℓ =>
    if hr : 0 < δ₀ ∧ δ₀ ≤ δbar ∧ ℓmin δ₀ ≤ ℓ then by
      obtain ⟨-, -, -, a4⟩ := H δ₀ hr.1 hr.2.1
      obtain ⟨c₁, b1, b2⟩ := a4 ℓ hr.2.2
      have b3 : ∀ N : ℕ, ∃ (dm : ℕ → ℝ) (n₀ : ℕ), (∀ n, |dm n| ≤ C₁ δ₀ * Real.exp (-2 * ℓ) / 5 ^ N) ∧ (1 ≤ N → R2.GapAt δ₀ hr.1 ℓ (j δ₀) N dm (m δ₀) ∧ FlucAt δ₀ hr.1 ℓ (j δ₀) N dm n₀ c₁) := fun N => by
        by_cases hN : 1 ≤ N
        · obtain ⟨dm, n₀, e1, e2, e3⟩ := b2 N hN
          exact ⟨dm, n₀, e1, fun _ => ⟨e2, e3⟩⟩
        · exact ⟨fun _ => 0, 0, fun n => by rw [abs_zero]; have := hC1 δ₀ hr.1 hr.2.1; positivity, fun h => absurd h hN⟩
      choose δm n₀ b4 b5 using b3
      exact ⟨c₁, δm, n₀, fun _ _ _ => ⟨b1, b4, b5⟩⟩
    else ⟨0, fun _ _ => 0, fun _ => 0, fun hδ hle hℓ => absurd ⟨hδ, hle, hℓ⟩ hr⟩
  choose c₁ δm n₀ hP using g2
  let D : PaperData := { δbar := δbar, ℓmin := ℓmin, N₀ := fun _ _ => 1, j := j, C := fun δ₀ ℓ => C₁ δ₀ * Real.exp (-2 * ℓ), m := fun δ₀ _ => m δ₀, δm := δm, ω := fun δ₀ ℓ N => NewLeanTop.fsE δ₀ ℓ (j δ₀) N (δm δ₀ ℓ) }
  have P4 : PaperFour D :=
    { regime := ⟨h0, h1, fun δ₀ hδ hle => ⟨(H δ₀ hδ hle).1, (H δ₀ hδ hle).2.1⟩⟩
      counterterm := fun δ₀ ℓ hδ hle hℓ => (hP δ₀ ℓ hδ hle hℓ).2.1
      fineState := fun δ₀ ℓ hδ hle _ N _ => ⟨NewLeanTop.fsE_isState δ₀ ℓ hδ (j δ₀) N (H δ₀ hδ hle).1 (δm δ₀ ℓ),
        NewLeanTop.fsE_latticeInvariant interface_proved δ₀ ℓ hδ (j δ₀) N (H δ₀ hδ hle).1 (H δ₀ hδ hle).2.1 (δm δ₀ ℓ),
        NewLeanTop.fsE_cluster δ₀ ℓ hδ (j δ₀) N (H δ₀ hδ hle).1 (δm δ₀ ℓ)⟩
      reflectionPositive := fun δ₀ ℓ hδ hle _ Z hZ => (R2.free_part δ₀ ℓ hδ (j δ₀) (H δ₀ hδ hle).1 (H δ₀ hδ hle).2.1 (δm δ₀ ℓ)).2.2 Z hZ }
  have hc : ∀ (δ₀ ℓ : ℝ), 0 < δ₀ → δ₀ ≤ D.δbar → D.ℓmin δ₀ ≤ ℓ → FineClustering D δ₀ ℓ := by
    intro δ₀ ℓ hδ hle hℓ
    refine _root_.EG13T1.fineClustering_of_D3PosAtCC D δ₀ ℓ hδ (ShipMain.plainFamily δ₀ hδ (j δ₀) (fun _ => 1) (fun _ _ => 0) (fun _ => δm δ₀ ℓ))
      (H δ₀ hδ hle).1 (m δ₀) (H δ₀ hδ hle).2.2.1 ?_ rfl rfl rfl (fun _ => rfl)
    intro N hN F hF hCl hPos
    obtain ⟨K, hK, h⟩ := ((hP δ₀ ℓ hδ hle hℓ).2.2 N hN).1 F hF hCl hPos
    refine ⟨K, hK, fun q hq => ?_⟩
    obtain ⟨M₁, hM⟩ := h q hq
    exact ⟨M₁, fun M _ a1 a2 _ => hM M a1 a2⟩
  refine fun δ₀ hδ hle => ⟨hC1 δ₀ hδ hle, fun ℓ hℓ => ?_⟩
  obtain ⟨hj0, hj2, hm, -⟩ := H δ₀ hδ hle
  obtain ⟨q1, q2, q3⟩ := hP δ₀ ℓ hδ hle hℓ
  obtain ⟨fa, fb, fc⟩ := R2.free_part δ₀ ℓ hδ (j δ₀) hj0 hj2 (δm δ₀ ℓ)
  obtain ⟨ψ, ε₀, c₃, s1, s2, s3, s4⟩ := srcLow δ₀ hδ ℓ (j δ₀) hj0 hj2 (δm δ₀ ℓ) 1 (n₀ δ₀ ℓ) (c₁ δ₀ ℓ) q1 fun N hN => (q3 N hN).2
  exact ⟨δm δ₀ ℓ, q2, fun N _ => fa N, fb, fun Z hZ =>
    ⟨fc Z hZ, (gap_of_fineClustering interface_proved P4 hc δ₀ ℓ hδ hle hℓ).2 Z hZ, limNT srcCont srcDeriv δ₀ hδ ℓ (j δ₀) hj0 hj2 (δm δ₀ ℓ) 1 (R2.Zl δ₀ ℓ (j δ₀) (δm δ₀ ℓ)) (fun N _ => fa N) ψ ε₀ c₃ s1 s2 s3 s4 Z hZ⟩⟩

/-- from the two printed inputs: for one `δ₀` the numbers `j, m, C₁, ℓmin` serve all `ℓ ≥ ℓmin` and all steps `j 5^k`. -/
theorem fam_base [LamR] (hS : LitScalar) (hG : LitGauge) : ∃ δbar : ℝ, 0 < δbar ∧ δbar ≤ (10 : ℝ) ^ (-399 : ℤ) ∧ ∀ δ₀ : ℝ, 0 < δ₀ → δ₀ ≤ δbar →
    ∃ (j : ℕ) (m C₁ ℓmin : ℝ), 0 < j ∧ Even j ∧ 0 < m ∧ 0 ≤ C₁ ∧ ∀ ℓ : ℝ, ℓmin ≤ ℓ → ∀ k : ℕ, ∃ δm, Fam δ₀ ℓ 1 (j * 5 ^ k) (C₁ * Real.exp (-2 * ℓ)) (m / δ₀) δm (R2.Zl δ₀ ℓ (j * 5 ^ k) δm) := by
  classical
  obtain ⟨δbar, h0, h1, H⟩ := uniformNT hS hG flowHF goodEx obsLaw expEx locThm intThm convT formH thmCThm priceC
    (unitTilt (unitBulk gasBulk) abstOK boundsMono freeLabel) boundsMono intSumU rowH mdlMean avgShift avgForm (avgLow mdlMean)
  have g : ∀ δ₀ : ℝ, ∃ (j : ℕ) (m C₁ ℓmin : ℝ), ∀ hδ : 0 < δ₀, δ₀ ≤ δbar → 0 < j ∧ Even j ∧ 0 < m ∧ ∀ ℓ : ℝ, ℓmin ≤ ℓ → ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ N : ℕ, 1 ≤ N → ∃ (dm : ℕ → ℝ) (n₀ : ℕ),
      (∀ n, |dm n| ≤ C₁ * Real.exp (-2 * ℓ) / 5 ^ N) ∧ R2.GapAt δ₀ hδ ℓ j N dm m ∧ FlucAt δ₀ hδ ℓ j N dm n₀ c₁ := fun δ₀ =>
    if hr : 0 < δ₀ ∧ δ₀ ≤ δbar then by
      obtain ⟨j, m, C₁, ℓmin, a⟩ := H δ₀ hr.1 hr.2
      exact ⟨j, m, C₁, ℓmin, fun _ _ => a⟩
    else ⟨0, 0, 0, 0, fun hδ hle => absurd ⟨hδ, hle⟩ hr⟩
  choose j m C₁ ℓmin hj using g
  have F : ∀ k : ℕ, _ := fun k => fam_of δbar h0 h1 (fun δ₀ => j δ₀ * 5 ^ k) m C₁ ℓmin fun δ₀ hδ hle => by
    obtain ⟨a1, a2, a3, a4⟩ := hj δ₀ hδ hle
    refine ⟨by positivity, a2.mul_right _, a3, fun ℓ hℓ => ?_⟩
    obtain ⟨c₁, b1, b2⟩ := a4 ℓ hℓ
    refine ⟨c₁, b1, fun N hN => ?_⟩
    obtain ⟨dm, n₀, e1, e2, e3⟩ := b2 N hN
    exact ⟨dm, n₀, e1, gapAt_mul _ (by positivity) e2, flucAt_mul _ (by positivity) e3⟩
  refine ⟨δbar, h0, h1, fun δ₀ hδ hle => ?_⟩
  obtain ⟨a1, a2, a3, -⟩ := hj δ₀ hδ hle
  exact ⟨j δ₀, m δ₀, C₁ δ₀, ℓmin δ₀, a1, a2, a3, (F 0 δ₀ hδ hle).1, fun ℓ hℓ k => (F k δ₀ hδ hle).2 ℓ hℓ⟩

/-- the same pair `δ₀, ℓ` and the same `j`: families with the gaps `5^k m / δ₀`, `k = 0, 1, 2, ...`, all of them with a finite mass. -/
theorem fam_masses [LamR] (hS : LitScalar) (hG : LitGauge) : ∃ δbar : ℝ, 0 < δbar ∧ δbar ≤ (10 : ℝ) ^ (-399 : ℤ) ∧ ∀ δ₀ : ℝ, 0 < δ₀ → δ₀ ≤ δbar →
    ∃ (j : ℕ) (m ℓmin : ℝ), 0 < j ∧ Even j ∧ 0 < m ∧ ∀ ℓ : ℝ, ℓmin ≤ ℓ → ∃ C : ℝ, ∀ k : ℕ, ∃ δm Zlev, Fam δ₀ ℓ (2 * k + 1) j C (5 ^ k * (m / δ₀)) δm Zlev := by
  obtain ⟨δbar, h0, h1, H⟩ := fam_base hS hG
  refine ⟨δbar, h0, h1, fun δ₀ hδ hle => ?_⟩
  obtain ⟨j, m, C₁, ℓmin, a1, a2, a3, a4, h⟩ := H δ₀ hδ hle
  refine ⟨j, m, ℓmin, a1, a2, a3, fun ℓ hℓ => ⟨C₁ * Real.exp (-2 * ℓ) + 8 * lamR * δ₀ ^ 2, fun k => ?_⟩⟩
  have hl : ℓmin ≤ R2.lv ℓ k := hℓ.trans (by
    unfold R2.lv
    have := Real.log_pos (by norm_num : (1 : ℝ) < 5)
    have : 0 ≤ (k : ℝ) * (Real.log 5 / 2) := by positivity
    linarith)
  obtain ⟨δm', hF⟩ := h _ hl k
  obtain ⟨Zlev, hZ⟩ := fam_shift a4 hF
  exact ⟨_, Zlev, hZ⟩

/-- **the mass is not fixed by the statement**: for the SAME `δ₀, ℓ` and every number `K` all the clauses of `GoalNT` hold with a gap `m / δ₀ ≥ K`. -/
theorem goalNT_any_mass [LamR] (hS : LitScalar) (hG : LitGauge) :
    ∃ δbar : ℝ, 0 < δbar ∧ δbar ≤ (10 : ℝ) ^ (-399 : ℤ) ∧ ∀ δ₀ : ℝ, 0 < δ₀ → δ₀ ≤ δbar → ∃ ℓmin : ℝ, ∀ ℓ : ℝ, ℓmin ≤ ℓ → ∀ K : ℝ,
    ∃ (N₀ j : ℕ) (C m : ℝ) (δm : ℕ → ℕ → ℝ), 0 < j ∧ Even j ∧ 0 < m ∧ K ≤ m / δ₀ ∧ (∀ N n, |δm N n| ≤ C / 5 ^ N) ∧
      ∃ Zlev : ℕ → Source → ℂ, (∀ N, N₀ ≤ N → IsLevelLimit δ₀ ℓ δm j N (Zlev N)) ∧ (∃ Z : Source → ℂ, IsContinuumLimit Zlev Z) ∧
        (∀ Z : Source → ℂ, IsContinuumLimit Zlev Z → ReflectionPositive Z ∧ Gap (m / δ₀) Z ∧ NonTriv Z) := by
  obtain ⟨δbar, h0, h1, H⟩ := fam_masses hS hG
  refine ⟨δbar, h0, h1, fun δ₀ hδ hle => ?_⟩
  obtain ⟨j, m, ℓmin, a1, a2, a3, h⟩ := H δ₀ hδ hle
  refine ⟨ℓmin, fun ℓ hℓ K => ?_⟩
  obtain ⟨C, h⟩ := h ℓ hℓ
  have ht : Tendsto (fun k : ℕ => (5 : ℝ) ^ k * (m / δ₀)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 5)).atTop_mul_const (by positivity)
  obtain ⟨k, hk⟩ := (ht.eventually_ge_atTop K).exists
  obtain ⟨δm, Zlev, b1, b2, b3, b4⟩ := h k
  have e : (5 ^ k * m) / δ₀ = 5 ^ k * (m / δ₀) := by ring
  exact ⟨2 * k + 1, j, C, 5 ^ k * m, δm, a1, a2, by positivity, by rw [e]; exact hk, b1, Zlev, b2, b3, by rw [e]; exact b4⟩

/-! ## 9. one counterterm with two different continuum limits -/

theorem gap_congr {Z Z' : Source → ℂ} (h : ∀ f, IsTest f → Z f = Z' f) {μ : ℝ} (hg : Gap μ Z) : Gap μ Z' := by
  have k1 : ∀ a b : Elt, a.IsPos → b.IsPos → ∀ t, SformShift Z t a b = SformShift Z' t a b := fun a b ha hb t =>
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [h _ (isTest_sub_B _ _ (isTest_shift_B t _ (hb j).1) (isTest_theta_B _ (ha i).1))]
  have k2 : ∀ a : Elt, a.IsPos → Sform Z a a = Sform Z' a a := fun a ha =>
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [h _ (isTest_sub_B _ _ (ha j).1 (isTest_theta_B _ (ha i).1))]
  have k3 : ∀ a : Elt, a.IsPos → Sbar Z a = Sbar Z' a := fun a ha => Finset.sum_congr rfl fun i _ => by rw [h _ (isTest_neg_A (isTest_theta_B _ (ha i).1))]
  have k4 : ∀ a : Elt, a.IsPos → Sval Z a = Sval Z' a := fun a ha => Finset.sum_congr rfl fun i _ => by rw [h _ (ha i).1]
  intro a b ha hb t ht
  rw [← k1 a b ha hb, ← k2 a ha, ← k2 b hb, ← k3 a ha, ← k4 b hb]
  exact hg a b ha hb t ht

theorem level_congr [LamR] {δ₀ ℓ : ℝ} {δm δm' : ℕ → ℕ → ℝ} {j N : ℕ} {ZN : Source → ℂ} (h : δm N = δm' N) (H : IsLevelLimit δ₀ ℓ δm' j N ZN) : IsLevelLimit δ₀ ℓ δm j N ZN := by
  unfold IsLevelLimit at *; rwa [h]

/-- the even places take values of `A`, the odd ones of `B`. -/
def weave (A B : ℕ → ℕ) : ℕ → ℕ
  | 0 => A 0
  | n + 1 => if Even (n + 1) then A (weave A B n + 1) else B (weave A B n + 1)

theorem weave_mono {A B : ℕ → ℕ} (hA : StrictMono A) (hB : StrictMono B) : StrictMono (weave A B) := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  show weave A B n < if Even (n + 1) then A (weave A B n + 1) else B (weave A B n + 1)
  split_ifs
  · exact hA.id_le _
  · exact hB.id_le _

theorem weave_even {A B : ℕ → ℕ} (hA : StrictMono A) (hB : StrictMono B) : ∃ t : ℕ → ℕ, Tendsto t atTop atTop ∧ ∀ i, weave A B (2 * i) = A (t i) := by
  refine ⟨fun i => if i = 0 then 0 else weave A B (2 * i - 1) + 1, tendsto_atTop_mono (f := fun i => i) (fun i => ?_) tendsto_id, fun i => ?_⟩
  · show i ≤ if i = 0 then 0 else weave A B (2 * i - 1) + 1
    split_ifs with h
    · omega
    · have : 2 * i - 1 ≤ weave A B (2 * i - 1) := (weave_mono hA hB).id_le _
      omega
  · show _ = A (if i = 0 then 0 else weave A B (2 * i - 1) + 1)
    split_ifs with h
    · subst h; rfl
    · obtain ⟨n, hn⟩ : ∃ n, 2 * i = n + 1 := ⟨2 * i - 1, by omega⟩
      have he : Even (n + 1) := by rw [← hn]; exact even_two_mul i
      rw [hn, Nat.add_sub_cancel]
      show (if Even (n + 1) then A (weave A B n + 1) else B (weave A B n + 1)) = _
      rw [if_pos he]

theorem weave_odd {A B : ℕ → ℕ} (hA : StrictMono A) (hB : StrictMono B) : ∃ t : ℕ → ℕ, Tendsto t atTop atTop ∧ ∀ i, weave A B (2 * i + 1) = B (t i) := by
  refine ⟨fun i => weave A B (2 * i) + 1, tendsto_atTop_mono (f := fun i => i) (fun i => ?_) tendsto_id, fun i => ?_⟩
  · have : 2 * i ≤ weave A B (2 * i) := (weave_mono hA hB).id_le _
    show i ≤ weave A B (2 * i) + 1
    omega
  · have he : ¬ Even (2 * i + 1) := by rw [Nat.not_even_iff_odd]; exact odd_two_mul_add_one i
    show (if Even (2 * i + 1) then A (weave A B (2 * i) + 1) else B (weave A B (2 * i) + 1)) = _
    rw [if_neg he]

open scoped Classical in
/-- two families with the same `j` can be woven into one: its counterterm has the allowed size, all the clauses hold, and the limits of both are limits of it. -/
theorem interleave [LamR] {δ₀ ℓ : ℝ} {N₁ N₂ j : ℕ} {C₁ C₂ M₁ M₂ : ℝ} {dA dB : ℕ → ℕ → ℝ} {FA FB : ℕ → Source → ℂ}
    (hA : Fam δ₀ ℓ N₁ j C₁ M₁ dA FA) (hB : Fam δ₀ ℓ N₂ j C₂ M₂ dB FB) {Z₁ Z₂ : Source → ℂ} (h1 : IsContinuumLimit FA Z₁) (h2 : IsContinuumLimit FB Z₂) :
    ∃ δm Zlev, Fam δ₀ ℓ (max N₁ N₂) j (max C₁ C₂) (min M₁ M₂) δm Zlev ∧ IsContinuumLimit Zlev Z₁ ∧ IsContinuumLimit Zlev Z₂ := by
  obtain ⟨a1, a2, -, a4⟩ := hA
  obtain ⟨b1, b2, -, b4⟩ := hB
  obtain ⟨A, m1, l1, i1, c1⟩ := h1
  obtain ⟨B, m2, l2, i2, c2⟩ := h2
  have hu := weave_mono m1 m2
  let S : Set ℕ := {N | ∃ i, N = weave A B (2 * i)}
  let δm : ℕ → ℕ → ℝ := fun N => if N ∈ S then dA N else dB N
  let Zlev : ℕ → Source → ℂ := fun N => if N ∈ S then FA N else FB N
  have L1 : IsContinuumLimit Zlev Z₁ := by
    obtain ⟨t, ht, he⟩ := weave_even m1 m2
    refine ⟨fun i => weave A B (2 * i), fun x y hxy => hu (by omega), fun f hf => ?_, i1, c1⟩
    refine ((l1 f hf).comp ht).congr fun i => ?_
    show FA (A (t i)) f = (if weave A B (2 * i) ∈ S then FA (weave A B (2 * i)) else FB (weave A B (2 * i))) f
    rw [if_pos ⟨i, rfl⟩, he]
  have L2 : IsContinuumLimit Zlev Z₂ := by
    obtain ⟨t, ht, he⟩ := weave_odd m1 m2
    refine ⟨fun i => weave A B (2 * i + 1), fun x y hxy => hu (by omega), fun f hf => ?_, i2, c2⟩
    refine ((l2 f hf).comp ht).congr fun i => ?_
    show FB (B (t i)) f = (if weave A B (2 * i + 1) ∈ S then FA (weave A B (2 * i + 1)) else FB (weave A B (2 * i + 1))) f
    rw [if_neg (fun ⟨i', h⟩ => by have := hu.injective h; omega), he]
  refine ⟨δm, Zlev, ⟨fun N n => ?_, fun N hN => ?_, ⟨Z₁, L1⟩, ?_⟩, L1, L2⟩
  · show |(if N ∈ S then dA N else dB N) n| ≤ _
    have h5 : (0 : ℝ) < 5 ^ N := by positivity
    split_ifs
    · exact (a1 N n).trans (div_le_div_of_nonneg_right (le_max_left _ _) h5.le)
    · exact (b1 N n).trans (div_le_div_of_nonneg_right (le_max_right _ _) h5.le)
  · by_cases hS : N ∈ S
    · have e1 : δm N = dA N := if_pos hS
      have e2 : Zlev N = FA N := if_pos hS
      rw [e2]; exact level_congr e1 (a2 N ((le_max_left _ _).trans hN))
    · have e1 : δm N = dB N := if_neg hS
      have e2 : Zlev N = FB N := if_neg hS
      rw [e2]; exact level_congr e1 (b2 N ((le_max_right _ _).trans hN))
  · rintro Z ⟨Nk, m3, l3, i3, c3⟩
    by_cases hfr : ∃ᶠ i in atTop, Nk i ∈ S
    · obtain ⟨φ, hφ, hS⟩ := extraction_of_frequently_atTop hfr
      obtain ⟨p1, p2, p3⟩ := a4 Z ⟨Nk ∘ φ, m3.comp hφ, fun f hf => ((l3 f hf).comp hφ.tendsto_atTop).congr fun i => by
        show (if Nk (φ i) ∈ S then FA (Nk (φ i)) else FB (Nk (φ i))) f = FA (Nk (φ i)) f
        rw [if_pos (hS i)], i3, c3⟩
      exact ⟨p1, gap_mono p1 (min_le_left _ _) p2, p3⟩
    · obtain ⟨φ, hφ, hS⟩ := extraction_of_eventually_atTop (not_frequently.1 hfr)
      obtain ⟨p1, p2, p3⟩ := b4 Z ⟨Nk ∘ φ, m3.comp hφ, fun f hf => ((l3 f hf).comp hφ.tendsto_atTop).congr fun i => by
        show (if Nk (φ i) ∈ S then FA (Nk (φ i)) else FB (Nk (φ i))) f = FB (Nk (φ i)) f
        rw [if_neg (hS i)], i3, c3⟩
      exact ⟨p1, gap_mono p1 (min_le_right _ _) p2, p3⟩

/-- **the limit is not fixed by the statement**: for the same `δ₀, ℓ` there is ONE counterterm (and one family `Z_N`) for which every clause of `GoalNT` holds
and which has TWO different continuum limits, with different masses: `Z₂` has the rate `μ`, `Z₁` has not. -/
theorem goalNT_two_limits [LamR] (hS : LitScalar) (hG : LitGauge) :
    ∃ δbar : ℝ, 0 < δbar ∧ δbar ≤ (10 : ℝ) ^ (-399 : ℤ) ∧ ∀ δ₀ : ℝ, 0 < δ₀ → δ₀ ≤ δbar → ∃ ℓmin : ℝ, ∀ ℓ : ℝ, ℓmin ≤ ℓ →
    ∃ (N₀ j : ℕ) (C m : ℝ) (δm : ℕ → ℕ → ℝ), 0 < j ∧ Even j ∧ 0 < m ∧ (∀ N n, |δm N n| ≤ C / 5 ^ N) ∧
      ∃ Zlev : ℕ → Source → ℂ, (∀ N, N₀ ≤ N → IsLevelLimit δ₀ ℓ δm j N (Zlev N)) ∧ (∃ Z : Source → ℂ, IsContinuumLimit Zlev Z) ∧
        (∀ Z : Source → ℂ, IsContinuumLimit Zlev Z → ReflectionPositive Z ∧ Gap (m / δ₀) Z ∧ NonTriv Z) ∧
        ∃ (Z₁ Z₂ : Source → ℂ) (μ : ℝ), IsContinuumLimit Zlev Z₁ ∧ IsContinuumLimit Zlev Z₂ ∧ ¬ Gap μ Z₁ ∧ Gap μ Z₂ ∧ ∃ f, IsTest f ∧ Z₁ f ≠ Z₂ f := by
  obtain ⟨δbar, h0, h1, H⟩ := fam_masses hS hG
  refine ⟨δbar, h0, h1, fun δ₀ hδ hle => ?_⟩
  obtain ⟨j, m, ℓmin, a1, a2, a3, h⟩ := H δ₀ hδ hle
  refine ⟨ℓmin, fun ℓ hℓ => ?_⟩
  obtain ⟨C, h⟩ := h ℓ hℓ
  obtain ⟨dA, FA, hA⟩ := h 0
  obtain ⟨Z₁, hZ₁⟩ := hA.2.2.1
  obtain ⟨p1, p2, p3⟩ := hA.2.2.2 Z₁ hZ₁
  obtain ⟨-, -, -, hTI, hTC⟩ := id hZ₁
  obtain ⟨μ₀, hμ₀, hno⟩ := (finite_mass p1 hTI hTC).1 p3
  have ht : Tendsto (fun k : ℕ => (5 : ℝ) ^ k * (m / δ₀)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 5)).atTop_mul_const (by positivity)
  obtain ⟨k, hk⟩ := (ht.eventually_ge_atTop μ₀).exists
  obtain ⟨dB, FB, hB⟩ := h k
  obtain ⟨Z₂, hZ₂⟩ := hB.2.2.1
  obtain ⟨q1, q2, q3⟩ := hB.2.2.2 Z₂ hZ₂
  obtain ⟨δm, Zlev, hF, L1, L2⟩ := interleave hA hB hZ₁ hZ₂
  have hmin : min ((5 : ℝ) ^ 0 * (m / δ₀)) (5 ^ k * (m / δ₀)) = m / δ₀ := by
    rw [pow_zero, one_mul]
    exact min_eq_left (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num)))
  rw [hmin] at hF
  obtain ⟨f1, f2, f3, f4⟩ := hF
  refine ⟨_, j, _, m, δm, a1, a2, a3, f1, Zlev, f2, f3, f4, Z₁, Z₂, 5 ^ k * (m / δ₀), L1, L2, hno _ hk, q2, ?_⟩
  by_contra hcon
  push_neg at hcon
  exact hno _ hk (gap_congr (fun f hf => (hcon f hf).symm) q2)

/-! # PART 3: no subsequence is left out

"Continuum limit" in `GoalNT` asks for invariance and continuity in time, and `GoalNT` speaks of ONE family `Z_N` of infinite-volume limits. Here: for the counterterm of the proof and for EVERY family of
infinite-volume limits along admissible tori, every limit along any subsequence is invariant under all translations and continuous in time, and every subsequence has a convergent subsequence. -/

/-- a family of infinite-volume states of the model, one for every level. -/
structure Sts [LamR] (δ₀ ℓ : ℝ) (hδ : 0 < δ₀) (j : ℕ) (δm : ℕ → ℕ → ℝ) (w : ℕ → (HiggsIF.Cfg ℤ → ℂ) → ℂ) : Prop where
  st : ∀ N, HiggsIF.IsState (Real.sqrt (rhof2 δ₀ ℓ N)) (w N)
  inv : ∀ N, HiggsIF.LatticeInvariant (w N)
  cl : ∀ N, IsClusterOfTorusMeans δ₀ ℓ hδ δm j N (w N)

/-- the functionals of the family. -/
def Zo (δ₀ : ℝ) (w : ℕ → (HiggsIF.Cfg ℤ → ℂ) → ℂ) : ℕ → Source → ℂ :=
  fun N f => w N (HiggsIF.expPhi (HiggsIF.eps δ₀ N) (fun _ => 0) (toPairD f))

/-- the estimate behind the compactness (the last block of `R2.limitFunctional`). -/
theorem small_est [LamR] (δ₀ ℓ : ℝ) (hδ : 0 < δ₀) (j : ℕ) (hj : 0 < j) (hje : Even j) (δm : ℕ → ℕ → ℝ) {w : ℕ → (HiggsIF.Cfg ℤ → ℂ) → ℂ} (hw : Sts δ₀ ℓ hδ j δm w) (N : ℕ) (σ : HiggsIF.T) :
    (w N (fun x => ((min |HiggsIF.Phi (HiggsIF.eps δ₀ N) (fun _ => 0) σ x| 2 : ℝ) : ℂ))).re ≤ HiggsIF.pairNorm δ₀ 0 (fun _ => 0) σ := by
  have H := interface_proved
  have cl := hw.cl N
  have hε : 0 < HiggsIF.eps δ₀ N := HiggsIF.eps_pos hδ N
  set F : HiggsIF.Cfg ℤ → ℂ :=
    fun x => ((min |HiggsIF.Phi (HiggsIF.eps δ₀ N) (fun _ => 0) σ x| 2 : ℝ) : ℂ) with hFdef
  have hF : HiggsIF.IsBBL F := isBBL_minPhi_B _ σ
  obtain ⟨n₀, hn₀⟩ := fitsBound_B _ hε σ
  apply le_of_forall_pos_lt_add
  intro η hη
  obtain ⟨n, hn, hadm, hcl'⟩ := cl {F}
    (by intro G hG; rw [Finset.mem_singleton.1 hG]; exact hF) η hη n₀
  haveI : NeZero n := ⟨admissible_ne_zero _ N n hj hadm⟩
  have hev : Even n := admissible_even _ N n hje hadm
  have h1 := hcl' F (Finset.mem_singleton_self F)
  have hfit := hn₀ n hn
  set c := goalCoeffs δ₀ ℓ N (δm N n) hδ with hc
  set a : HiggsIF.Plaq (ZMod n) → ℝ := fun p => coeffIF_B (HiggsIF.eps δ₀ N) σ (repPlaq_B n p) with ha
  have hPhi : ∀ ω : HiggsIF.Cfg (ZMod n),
      HiggsIF.Phi (HiggsIF.eps δ₀ N) (fun _ => 0) σ (HiggsIF.per n ω) = ∑ p, a p * ω.1 p :=
    fun ω => Phi_per_eq_B _ hε n σ hfit ω
  have hJ := TorusLib.torusJensen c n (fun ω => F (HiggsIF.per n ω)) (fun _ => 0) a
    (hF.measurable.comp (measurable_per_B n)) measurable_const
    ⟨2, fun ω => ⟨by
      simp only [hFdef]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (le_min (abs_nonneg _) (by norm_num))]
      exact min_le_right _ _, by simp⟩⟩
    (fun ω => by
      simp only [hFdef, sub_zero]
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (le_min (abs_nonneg _) (by norm_num)), ← hPhi]
      exact min_le_left _ _)
  rw [TorusLib.torusExp_const, sub_zero] at hJ
  have hTE := H.torusEstimate c δ₀ 0 (fun _ => 0) hδ measurable_const ⟨0, fun r => by simp⟩ σ N (Nat.zero_le _) n hev hfit
  have hfun : (fun ω : HiggsIF.Cfg (ZMod n) => (HiggsIF.Phi (HiggsIF.eps δ₀ N) (fun _ => 0) σ (HiggsIF.per n ω)) ^ 2)
      = fun ω => (∑ p, a p * ω.1 p) ^ 2 := by
    funext ω; rw [hPhi]
  rw [hfun] at hTE
  set Tn := HiggsIF.torusExp (ZMod n) c (fun ω => F (HiggsIF.per n ω))
  have t : ‖w N F‖ ≤ ‖Tn‖ + ‖Tn - w N F‖ := by
    have := norm_sub_le Tn (Tn - w N F)
    rwa [sub_sub_cancel] at this
  have hre := Complex.re_le_norm (w N F)
  linarith

/-- translation of a source by a vector. -/
def tr (v : R3) (f : Source) : Source := fun x => f (x - v)

theorem tr_test (v : R3) {f : Source} (hf : IsTest f) : IsTest (tr v f) :=
  ⟨hf.1.comp (contDiff_id.sub contDiff_const), hf.2.1.comp_homeomorph (Homeomorph.subRight v), fun x i j => hf.2.2 _ i j⟩

theorem toPair_tr (v : R3) {f : Source} (hf : IsTest f) (hs : IsTest (tr v f)) : toPair (tr v f) hs = HiggsIF.transl v (toPair f hf) := by
  apply Subtype.ext
  refine Prod.ext ?_ ?_
  · funext μ ν ξ; rfl
  · rfl

theorem shift_eq_tr (t : ℝ) (f : Source) : shift t f = tr (Pi.single 2 t) f := by
  funext x
  show f _ = f _
  rw [← Pi.single_smul', smul_eq_mul, mul_one]

section auto
variable [LamR]
variable {δ₀ ℓ : ℝ} {hδ : 0 < δ₀} {j : ℕ} (hj : 0 < j) (hje : Even j) {δm : ℕ → ℕ → ℝ} {w : ℕ → (HiggsIF.Cfg ℤ → ℂ) → ℂ} (hw : Sts δ₀ ℓ hδ j δm w)

include hj hje hw in
theorem Zo_diff (N : ℕ) {f g : Source} (hf : IsTest f) (hg : IsTest g) :
    ‖Zo δ₀ w N f - Zo δ₀ w N g‖ ≤ HiggsIF.pairNorm δ₀ 0 (fun _ => 0) (toPair f hf - toPair g hg) := by
  unfold Zo
  rw [toPairD_of_isTest f hf, toPairD_of_isTest g hg]
  exact (PassageP6.norm_state_expPhi_sub_le (hw.st N) (HiggsIF.eps_pos hδ N) measurable_const _ _).trans
    (small_est δ₀ ℓ hδ j hj hje δm hw N _)

include hj hje hw in
/-- every limit along a subsequence is invariant under all translations of space-time and continuous in time: it is a "continuum limit" of `GoalNT`. -/
theorem limits_auto {Nk : ℕ → ℕ} (hN : StrictMono Nk) {Z : Source → ℂ} (hl : IsLimit (Zo δ₀ w) Nk Z) :
    (∀ (v : R3) (f : Source), IsTest f → Z (tr v f) = Z f) ∧ IsContinuumLimit (Zo δ₀ w) Z := by
  have hsf := interface_proved.seminormFacts δ₀ 0 (fun _ => 0) hδ ⟨0, fun r => by simp⟩
  have hadm := hsf.2.2.2
  have hp := hsf.2.2.1
  have hε : ∀ N, 0 < HiggsIF.eps δ₀ N := fun N => HiggsIF.eps_pos hδ N
  have hsymm : ∀ σ τ : HiggsIF.T, HiggsIF.pairNorm δ₀ 0 (fun _ => 0) (σ - τ) = HiggsIF.pairNorm δ₀ 0 (fun _ => 0) (τ - σ) := fun σ τ => by
    rw [← neg_sub, show -(τ - σ) = (-1 : ℝ) • (τ - σ) from (neg_one_smul ℝ _).symm, hp.smul]; simp
  have hZd : ∀ {f g : Source} (hf : IsTest f) (hg : IsTest g), ‖Z f - Z g‖ ≤ HiggsIF.pairNorm δ₀ 0 (fun _ => 0) (toPair f hf - toPair g hg) := fun hf hg =>
    le_of_tendsto' ((hl _ hf).sub (hl _ hg)).norm fun i => Zo_diff hj hje hw _ hf hg
  have hT : ∀ (v : R3) (f : Source), IsTest f → Z (tr v f) = Z f := by
    intro v f hf
    set εs : ℕ → ℝ := fun m => HiggsIF.eps δ₀ (Nk m)
    set vs : ℕ → HiggsIF.E3 := fun m i => εs m * (PassageP6.latApprox (εs m) v i : ℝ)
    have hvs : Tendsto vs atTop (𝓝 v) := PassageP6.tendsto_latApprox (fun m => hε _) (PassageP6.tendsto_eps_atTop hN) v
    have hlat : ∀ m, Zo δ₀ w (Nk m) (tr (vs m) f) = Zo δ₀ w (Nk m) f := by
      intro m
      unfold Zo
      rw [toPairD_of_isTest _ (tr_test _ hf), toPairD_of_isTest f hf, toPair_tr _ hf]
      show w (Nk m) (HiggsIF.expPhi (HiggsIF.eps δ₀ (Nk m)) (fun _ => 0) (HiggsIF.transl (fun i => HiggsIF.eps δ₀ (Nk m) * (PassageP6.latApprox (εs m) v i : ℝ)) (toPair f hf))) = _
      rw [PassageP6.expPhi_transl_lattice]
      exact hw.inv (Nk m) _ _ (isBBL_expPhi_B _ _)
    have hsmall := hadm _ _ (PassageP6.convTest_transl (toPair f hf) hvs)
    have hdiff : Tendsto (fun m => Zo δ₀ w (Nk m) (tr v f) - Zo δ₀ w (Nk m) f) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun m => norm_nonneg _) (fun m => ?_) hsmall
      rw [← hlat m]
      refine (Zo_diff hj hje hw _ (tr_test v hf) (tr_test (vs m) hf)).trans (le_of_eq ?_)
      rw [hsymm, toPair_tr _ hf, toPair_tr _ hf]
    exact sub_eq_zero.1 (tendsto_nhds_unique ((hl _ (tr_test v hf)).sub (hl _ hf)) hdiff)
  refine ⟨hT, Nk, hN, hl, fun t f hf => by rw [shift_eq_tr]; exact hT _ f hf, fun f₁ f₂ h1 h2 _ _ => Continuous.continuousOn ?_⟩
  rw [continuous_iff_seqContinuous]
  intro ts t hts
  have hv : Tendsto (fun n => (Pi.single 2 (ts n) : HiggsIF.E3)) atTop (𝓝 (Pi.single 2 t : HiggsIF.E3)) :=
    ((continuous_single (A := fun _ : Fin 3 => ℝ) 2).tendsto t).comp hts
  have hsmall := hadm _ _ (PassageP6.convTest_transl (toPair f₂ h2) hv)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hsmall
  have q1 := fun s => isTest_shift_B s f₂ h2
  have q2 := isTest_theta_B f₁ h1
  refine (hZd (isTest_sub_B _ _ (q1 _) q2) (isTest_sub_B _ _ (q1 _) q2)).trans (le_of_eq ?_)
  rw [toPair_sub _ _ (q1 _) q2, toPair_sub _ _ (q1 _) q2, toPair_shift _ _ h2, toPair_shift _ _ h2]
  congr 1; abel

include hj hje hw in
/-- every subsequence of the family has a convergent subsequence. -/
theorem limits_exist {Nk : ℕ → ℕ} (hN : StrictMono Nk) : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Z, IsLimit (Zo δ₀ w) (Nk ∘ φ) Z := by
  classical
  have hsf := interface_proved.seminormFacts δ₀ 0 (fun _ => 0) hδ ⟨0, fun r => by simp⟩
  have hadm := hsf.2.2.2
  have hp := hsf.2.2.1
  have hsymm : ∀ σ τ : HiggsIF.T, HiggsIF.pairNorm δ₀ 0 (fun _ => 0) (σ - τ) = HiggsIF.pairNorm δ₀ 0 (fun _ => 0) (τ - σ) := fun σ τ => by
    rw [← neg_sub, show -(τ - σ) = (-1 : ℝ) • (τ - σ) from (neg_one_smul ℝ _).symm, hp.smul]; simp
  let f : ℕ → HiggsIF.T → ℂ := fun m σ => w (Nk m) (HiggsIF.expPhi (HiggsIF.eps δ₀ (Nk m)) (fun _ => 0) σ)
  have hf1 : ∀ m σ, ‖f m σ‖ ≤ 1 := fun m σ => PassageP6.norm_state_expPhi_le (hw.st _) (HiggsIF.eps_pos hδ _) measurable_const σ
  have hfL : ∀ m σ τ, ‖f m σ - f m τ‖ ≤ HiggsIF.pairNorm δ₀ 0 (fun _ => 0) (σ - τ) := fun m σ τ =>
    (PassageP6.norm_state_expPhi_sub_le (hw.st _) (HiggsIF.eps_pos hδ _) measurable_const _ _).trans (small_est δ₀ ℓ hδ j hj hje δm hw _ _)
  obtain ⟨D, hDc, hDd⟩ := PassageP6.exists_countable_convTest_dense
  have : Countable D := hDc.to_subtype
  have hcomp : IsCompact (Set.univ.pi fun _ : D => Metric.closedBall (0 : ℂ) 1) := isCompact_univ_pi fun _ => isCompact_closedBall _ _
  obtain ⟨Lim, -, φ, hφ, hlim⟩ := hcomp.tendsto_subseq (x := fun m (d : D) => f m d) fun m d _ => mem_closedBall_zero_iff.mpr (hf1 _ _)
  refine ⟨φ, hφ, ?_⟩
  have hconv : ∀ σ, ∃ l, Tendsto (fun m => f (φ m) σ) atTop (𝓝 l) := by
    intro σ
    apply cauchySeq_tendsto_of_complete
    rw [Metric.cauchySeq_iff]
    intro η hη
    obtain ⟨s, hsD, hs⟩ := hDd σ
    obtain ⟨n, hn⟩ := ((hadm s σ hs).eventually (gt_mem_nhds (show (0 : ℝ) < η / 3 by positivity))).exists
    have hc : Tendsto (fun m => f (φ m) (s n)) atTop (𝓝 (Lim ⟨s n, hsD n⟩)) := tendsto_pi_nhds.mp hlim ⟨s n, hsD n⟩
    obtain ⟨M, hM⟩ := Metric.cauchySeq_iff.mp hc.cauchySeq (η / 3) (by positivity)
    refine ⟨M, fun a ha b hb => ?_⟩
    have h1 := hfL (φ a) σ (s n)
    have h2 := hfL (φ b) (s n) σ
    have h3 := hM a ha b hb
    rw [dist_eq_norm] at h3 ⊢
    rw [hsymm] at h1
    calc ‖f (φ a) σ - f (φ b) σ‖ = ‖(f (φ a) σ - f (φ a) (s n)) + (f (φ a) (s n) - f (φ b) (s n)) + (f (φ b) (s n) - f (φ b) σ)‖ := by congr 1; ring
      _ ≤ ‖f (φ a) σ - f (φ a) (s n)‖ + ‖f (φ a) (s n) - f (φ b) (s n)‖ + ‖f (φ b) (s n) - f (φ b) σ‖ := norm_add₃_le
      _ < η := by linarith
  choose F hF using hconv
  exact ⟨fun g => F (toPairD g), fun g _ => hF (toPairD g)⟩
end auto

/-! ## the state along an arbitrary sequence of admissible tori (the library's `fsE` with the sides `nk k` in place of `(k+1) j 5^N`; same proofs) -/

section seq
open NewLeanTop HiggsIF
variable {δ₀ ℓ : ℝ} (hδ : 0 < δ₀) {j N : ℕ} (hj : 0 < j) (hje : Even j) (δm : ℕ → ℕ → ℝ) {nk : ℕ → ℕ} (hadm : ∀ k, Higgs3dCurv.Admissible j N (nk k)) (htd : Tendsto nk atTop atTop)

def sq [LamR] (δ₀ ℓ : ℝ) (N : ℕ) (δm : ℕ → ℕ → ℝ) (nk : ℕ → ℕ) (F : Cfg ℤ → ℂ) (k : ℕ) : ℂ := tmE δ₀ ℓ N (nk k) (δm N (nk k)) F
def ste [LamR] (δ₀ ℓ : ℝ) (N : ℕ) (δm : ℕ → ℕ → ℝ) (nk : ℕ → ℕ) (F : Cfg ℤ → ℂ) : ℂ := limUnder UE (sq δ₀ ℓ N δm nk F)

theorem UE_le : UE ≤ atTop := (Filter.hyperfilter_le_cofinite : (↑(Filter.hyperfilter ℕ) : Filter ℕ) ≤ Filter.cofinite).trans Nat.cofinite_eq_atTop.le

theorem sq_eq [LamR] (F : Cfg ℤ → ℂ) (k : ℕ) (h : nk k ≠ 0) : haveI : NeZero (nk k) := ⟨h⟩
    sq δ₀ ℓ N δm nk F k = torusExp (ZMod (nk k)) (goalCoeffs δ₀ ℓ N (δm N (nk k)) hδ) (fun x => F (per (nk k) x)) := by
  haveI : NeZero (nk k) := ⟨h⟩
  exact tmE_eq δ₀ ℓ hδ N _ _ F

include hδ hj hadm in
theorem ste_tendsto [LamR] (F : Cfg ℤ → ℂ) (hF : Measurable F) (hb : ∃ C : ℝ, ∀ x, ‖F x‖ ≤ C) : Tendsto (sq δ₀ ℓ N δm nk F) UE (𝓝 (ste δ₀ ℓ N δm nk F)) := by
  obtain ⟨C, hC⟩ := hb
  have hK : IsCompact (Metric.closedBall (0 : ℂ) C) := isCompact_closedBall 0 C
  have hmem : ↑(Ultrafilter.map (sq δ₀ ℓ N δm nk F) (Filter.hyperfilter ℕ)) ≤ 𝓟 (Metric.closedBall (0 : ℂ) C) := by
    rw [Ultrafilter.coe_map, le_principal_iff, mem_map]
    refine univ_mem' fun k => ?_
    have h0 := admissible_ne_zero j N _ hj (hadm k)
    haveI : NeZero (nk k) := ⟨h0⟩
    have : ‖sq δ₀ ℓ N δm nk F k‖ ≤ C := by
      rw [sq_eq hδ δm F k h0]
      exact TorusLib.torusExp_norm_le _ _ _ C (hF.comp (measurable_per_E _)) (fun x => hC _)
    simpa using this
  obtain ⟨x, -, hx⟩ := hK.ultrafilter_le_nhds _ hmem
  rw [Ultrafilter.coe_map] at hx
  exact tendsto_nhds_limUnder ⟨x, hx⟩

include hj hadm htd in
theorem ste_cluster [LamR] : IsClusterOfTorusMeans δ₀ ℓ hδ δm j N (ste δ₀ ℓ N δm nk) := by
  intro s hs η hη n₀
  have hev : ∀ᶠ k in UE, n₀ ≤ nk k ∧ ∀ F ∈ s, ‖sq δ₀ ℓ N δm nk F k - ste δ₀ ℓ N δm nk F‖ < η := by
    refine Filter.Eventually.and ((htd.eventually_ge_atTop n₀).filter_mono UE_le) ?_
    rw [Filter.eventually_all_finset]
    intro F hF
    have h2 := ste_tendsto (ℓ := ℓ) hδ hj δm hadm F (hs F hF).measurable (hs F hF).bounded
    exact (Metric.tendsto_nhds.mp h2 η hη).mono fun k hk => by rwa [dist_eq_norm] at hk
  obtain ⟨k, hk1, hk2⟩ := hev.exists
  refine ⟨nk k, hk1, hadm k, ?_⟩
  intro _ F hF
  have h3 := hk2 F hF
  unfold sq at h3
  rwa [tmE_eq δ₀ ℓ hδ] at h3

include hδ hj hadm in
theorem ste_isState [LamR] : IsState (Real.sqrt (Higgs3dCurv.rhof2 δ₀ ℓ N)) (ste δ₀ ℓ N δm nk) := by
  have hT : ∀ F, IsBBL F → Tendsto (sq δ₀ ℓ N δm nk F) UE (𝓝 (ste δ₀ ℓ N δm nk F)) := fun F hF => ste_tendsto hδ hj δm hadm F hF.measurable hF.bounded
  have nz : ∀ k, nk k ≠ 0 := fun k => admissible_ne_zero j N _ hj (hadm k)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro F G hF hG
    have hseq : sq δ₀ ℓ N δm nk (F + G) = sq δ₀ ℓ N δm nk F + sq δ₀ ℓ N δm nk G := by
      funext k
      have : NeZero (nk k) := ⟨nz k⟩
      rw [Pi.add_apply, sq_eq hδ δm _ k (nz k), sq_eq hδ δm _ k (nz k), sq_eq hδ δm _ k (nz k)]
      obtain ⟨CF, hCF⟩ := hF.bounded
      obtain ⟨CG, hCG⟩ := hG.bounded
      exact TorusLib.torusExp_add _ _ (fun x => F (per _ x)) (fun x => G (per _ x)) (hF.measurable.comp (measurable_per_E _)) ⟨CF, fun x => hCF _⟩
        (hG.measurable.comp (measurable_per_E _)) ⟨CG, fun x => hCG _⟩
    unfold ste
    rw [hseq]
    exact ((hT F hF).add (hT G hG)).limUnder_eq
  · intro z F hF
    have hseq : sq δ₀ ℓ N δm nk (z • F) = fun k => z * sq δ₀ ℓ N δm nk F k := by
      funext k
      have : NeZero (nk k) := ⟨nz k⟩
      rw [sq_eq hδ δm _ k (nz k), sq_eq hδ δm _ k (nz k)]
      exact TorusLib.torusExp_smul _ _ z (fun x => F (per _ x))
    unfold ste
    rw [hseq]
    exact ((hT F hF).const_mul z).limUnder_eq
  · have hseq : sq δ₀ ℓ N δm nk (fun _ => 1) = fun _ => 1 := by
      funext k
      have : NeZero (nk k) := ⟨nz k⟩
      rw [sq_eq hδ δm _ k (nz k)]
      exact TorusLib.torusExp_const _ _ 1
    unfold ste
    rw [hseq]
    exact tendsto_const_nhds.limUnder_eq
  · intro F hF hpos
    have hmem : ∀ k, sq δ₀ ℓ N δm nk F k ∈ {z : ℂ | 0 ≤ z.re ∧ z.im = 0} := by
      intro k
      have : NeZero (nk k) := ⟨nz k⟩
      rw [sq_eq hδ δm _ k (nz k)]
      obtain ⟨C, hC⟩ := hF.bounded
      obtain ⟨r, hr, hr'⟩ := TorusLib.torusExp_nonneg (goalCoeffs δ₀ ℓ N (δm N (nk k)) hδ) (nk k) (fun x => F (per _ x))
        (hF.measurable.comp (measurable_per_E _)) ⟨C, fun x => hC _⟩ (fun x hx => hpos (per (nk k) x) (fun y => hx (castSite _ y)))
      rw [hr']
      simp [hr]
    have hcl : IsClosed {z : ℂ | 0 ≤ z.re ∧ z.im = 0} := (isClosed_le continuous_const Complex.continuous_re).inter (isClosed_eq Complex.continuous_im continuous_const)
    have h1 := hcl.mem_of_tendsto (hT F hF) (Filter.Eventually.of_forall hmem)
    exact ⟨(ste δ₀ ℓ N δm nk F).re, h1.1, Complex.ext (by simp) (by simp [h1.2])⟩

include hδ hj hje hadm in
theorem ste_inv [LamR] : LatticeInvariant (ste δ₀ ℓ N δm nk) := by
  intro g F hF
  unfold ste
  congr 1
  funext k
  have nz := admissible_ne_zero j N _ hj (hadm k)
  have : NeZero (nk k) := ⟨nz⟩
  rw [sq_eq hδ δm _ k nz, sq_eq hδ δm _ k nz]
  have hev : Even (nk k) := admissible_even j N _ hje (hadm k)
  obtain ⟨C, hC⟩ := hF.bounded
  have hsym := interface_proved.torusSymmetry (goalCoeffs δ₀ ℓ N (δm N (nk k)) hδ) (nk k) hev (symCastE (nk k) g) (fun x => F (per (nk k) x))
    (hF.measurable.comp (measurable_per_E _)) ⟨C, fun x => hC _⟩
  rw [← hsym]
  congr 1
  funext x
  show F (pull g (per (nk k) x)) = F (per (nk k) (pull (symCastE (nk k) g) x))
  rw [pull_per_E]

include hδ hj hadm in
theorem ste_pair_le [LamR] (A B C : Cfg ℤ → ℂ) (hA : IsBBL A) (hB : IsBBL B) (hC : IsBBL C) (b : ℝ)
    (hev : ∀ᶠ k in atTop, ‖sq δ₀ ℓ N δm nk A k - sq δ₀ ℓ N δm nk B k * sq δ₀ ℓ N δm nk C k‖ ≤ b) :
    ‖ste δ₀ ℓ N δm nk A - ste δ₀ ℓ N δm nk B * ste δ₀ ℓ N δm nk C‖ ≤ b := by
  have tA := ste_tendsto (ℓ := ℓ) hδ hj δm hadm A hA.measurable hA.bounded
  have tB := ste_tendsto (ℓ := ℓ) hδ hj δm hadm B hB.measurable hB.bounded
  have tC := ste_tendsto (ℓ := ℓ) hδ hj δm hadm C hC.measurable hC.bounded
  exact le_of_tendsto (tA.sub (tB.mul tC)).norm (hev.filter_mono UE_le)

/-- the clustering of the library (`EG13T1.fineClustering_of_D3PosAtCC`) for the states along the given tori. -/
theorem fine_seq [LamR] (D : PaperData) (Fam : NewLeanP5.A0Family δ₀ hδ j) (hj : 0 < j) (m : ℝ) (hm : 0 < m)
    (hD3 : PR83CC.D3PosAtCl PR31CC.CurvComb Fam ℓ m) (hDj : D.j δ₀ = j) (hDN : D.N₀ δ₀ ℓ = Fam.N₀ ℓ) (hDm : D.m δ₀ ℓ = m)
    (sd : ℕ → ℕ → ℕ) (hsd : ∀ N k, Higgs3dCurv.Admissible j N (sd N k)) (hst : ∀ N, Tendsto (sd N) atTop atTop)
    (hDω : ∀ N : ℕ, D.ω δ₀ ℓ N = ste δ₀ ℓ N (Fam.δm ℓ) (sd N)) : FineClustering D δ₀ ℓ := by
  have hAll : PR83CC.D3AllAtCl PR31CC.CurvComb Fam ℓ m := PR83CC.d3All_of_d3PosCC Fam hj ℓ m hD3
  have hδne : δ₀ ≠ 0 := hδ.ne'
  refine ⟨by rw [hDm]; exact hm, fun N hN a ha => ?_⟩
  have hN' : Fam.N₀ ℓ ≤ N := by rw [← hDN]; exact hN
  have hε : 0 < HiggsIF.eps δ₀ N := HiggsIF.eps_pos hδ N
  obtain ⟨K, hK1, hK⟩ := hAll N hN' (fineObs δ₀ N a) (isBBL_iota_A a hε) (PR83CC.curvComb_fineObs δ₀ hδ N a)
  refine ⟨K, hK1, fun q hq => ?_⟩
  obtain ⟨M₁, hM₁⟩ := hK q hq
  have hs : sepTime D δ₀ q = (((q * j * 5 ^ N : ℕ) : ℤ) : ℝ) * HiggsIF.eps δ₀ N := by
    rw [sepTime, hDj, HiggsIF.eps]
    push_cast
    have h5 : (5 : ℝ) ^ N ≠ 0 := pow_ne_zero N (by norm_num)
    rw [mul_div_assoc', eq_div_iff h5]; ring
  have hT : fineObs δ₀ N (HiggsIF.tauA (sepTime D δ₀ q) a) = NewLeanGen.tauF ((q * j * 5 ^ N : ℕ) : ℤ) (fineObs δ₀ N a) := by
    rw [hs]; exact NewLeanGen.fineObs_tauA δ₀ N ((q * j * 5 ^ N : ℕ) : ℤ) a
  have hΘ : fineObs δ₀ N (HiggsIF.ThetaA a) = NewLeanGen.Theta0 (fineObs δ₀ N a) := NewLeanGen.fineObs_ThetaA δ₀ N a
  have hP : fineObs δ₀ N (HiggsIF.ThetaA a * HiggsIF.tauA (sepTime D δ₀ q) a) = NewLeanGen.Theta0 (fineObs δ₀ N a) * NewLeanGen.tauF ((q * j * 5 ^ N : ℕ) : ℤ) (fineObs δ₀ N a) := by
    rw [NewLeanGen.fineObs_mul hδ N, hΘ, hT]
  have hexp : -(D.m δ₀ ℓ / δ₀) * (sepTime D δ₀ q - δ₀) = -m * ((q : ℝ) * (j : ℝ) - 1) := by
    rw [hDm, sepTime, hDj]; field_simp
  rw [hDω N, hexp]
  refine ste_pair_le hδ hj (Fam.δm ℓ) (hsd N) (fineObs δ₀ N (HiggsIF.ThetaA a * HiggsIF.tauA (sepTime D δ₀ q) a)) (fineObs δ₀ N (HiggsIF.ThetaA a)) (fineObs δ₀ N (HiggsIF.tauA (sepTime D δ₀ q) a))
    (isBBL_iota_A _ hε) (isBBL_iota_A _ hε) (isBBL_iota_A _ hε) _ ?_
  filter_upwards [(hst N).eventually_ge_atTop (max M₁ (Fam.M₀ ℓ N) * 5 ^ N)] with k hk
  rw [hP, hΘ, hT]
  unfold sq
  obtain ⟨r, hr, hr'⟩ := hsd N k
  rw [hr'] at hk ⊢
  have hM := Nat.le_of_mul_le_mul_right hk (by positivity)
  haveI : NeZero (r * j) := ⟨by positivity⟩
  have hb := hM₁ (r * j) (Nat.dvd_mul_left j r) ((le_max_left _ _).trans hM) ((le_max_right _ _).trans hM)
  rw [EG13T1.torusCov_eq_tmE] at hb
  exact hb

end seq

/-- **every family of infinite-volume limits.** The proof of `goalNT_of` for an arbitrary family `Z_N` of level limits: it is the family of functionals of a family of states, and every continuum limit has the three properties. -/
theorem fam_every [LamR] (δbar : ℝ) (h0 : 0 < δbar) (h1 : δbar ≤ (10 : ℝ) ^ (-399 : ℤ)) (j : ℝ → ℕ) (m C₁ ℓmin : ℝ → ℝ)
    (H : ∀ (δ₀ : ℝ) (hδ : 0 < δ₀), δ₀ ≤ δbar → 0 < j δ₀ ∧ Even (j δ₀) ∧ 0 < m δ₀ ∧ ∀ ℓ : ℝ, ℓmin δ₀ ≤ ℓ → ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ N : ℕ, 1 ≤ N → ∃ (dm : ℕ → ℝ) (n₀ : ℕ),
      (∀ n, |dm n| ≤ C₁ δ₀ * Real.exp (-2 * ℓ) / 5 ^ N) ∧ R2.GapAt δ₀ hδ ℓ (j δ₀) N dm (m δ₀) ∧ FlucAt δ₀ hδ ℓ (j δ₀) N dm n₀ c₁) :
    ∀ (δ₀ : ℝ) (hδ : 0 < δ₀), δ₀ ≤ δbar → ∀ ℓ : ℝ, ℓmin δ₀ ≤ ℓ → ∃ δm : ℕ → ℕ → ℝ, (∀ N n, |δm N n| ≤ C₁ δ₀ * Real.exp (-2 * ℓ) / 5 ^ N) ∧
      (∀ N, IsLevelLimit δ₀ ℓ δm (j δ₀) N (R2.Zl δ₀ ℓ (j δ₀) δm N)) ∧
      ∀ (N₀ : ℕ) (Zlev : ℕ → Source → ℂ), (∀ N, N₀ ≤ N → IsLevelLimit δ₀ ℓ δm (j δ₀) N (Zlev N)) → ∃ w, Sts δ₀ ℓ hδ (j δ₀) δm w ∧ (∀ N, N₀ ≤ N → ∀ f, IsTest f → Zlev N f = Zo δ₀ w N f) ∧
        ∀ Z, IsContinuumLimit (Zo δ₀ w) Z → ReflectionPositive Z ∧ Gap (m δ₀ / δ₀) Z ∧ NonTriv Z := by
  classical
  have hC1 : ∀ δ₀ : ℝ, 0 < δ₀ → δ₀ ≤ δbar → 0 ≤ C₁ δ₀ := fun δ₀ hδ hle => by
    obtain ⟨-, -, -, a4⟩ := H δ₀ hδ hle
    obtain ⟨c₁, -, b2⟩ := a4 _ le_rfl
    obtain ⟨dm, n₀, e1, -⟩ := b2 1 le_rfl
    have e2 := (abs_nonneg _).trans (e1 0)
    by_contra h
    have : C₁ δ₀ * Real.exp (-2 * ℓmin δ₀) / 5 ^ 1 < 0 := div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (not_le.1 h) (Real.exp_pos _)) (by norm_num)
    linarith
  have g2 : ∀ δ₀ ℓ : ℝ, ∃ (c₁ : ℝ) (δm : ℕ → ℕ → ℝ) (n₀ : ℕ → ℕ), ∀ hδ : 0 < δ₀, δ₀ ≤ δbar → ℓmin δ₀ ≤ ℓ →
      0 < c₁ ∧ (∀ N n, |δm N n| ≤ C₁ δ₀ * Real.exp (-2 * ℓ) / 5 ^ N) ∧ ∀ N, 1 ≤ N → R2.GapAt δ₀ hδ ℓ (j δ₀) N (δm N) (m δ₀) ∧ FlucAt δ₀ hδ ℓ (j δ₀) N (δm N) (n₀ N) c₁ := fun δ₀ ℓ =>
    if hr : 0 < δ₀ ∧ δ₀ ≤ δbar ∧ ℓmin δ₀ ≤ ℓ then by
      obtain ⟨-, -, -, a4⟩ := H δ₀ hr.1 hr.2.1
      obtain ⟨c₁, b1, b2⟩ := a4 ℓ hr.2.2
      have b3 : ∀ N : ℕ, ∃ (dm : ℕ → ℝ) (n₀ : ℕ), (∀ n, |dm n| ≤ C₁ δ₀ * Real.exp (-2 * ℓ) / 5 ^ N) ∧ (1 ≤ N → R2.GapAt δ₀ hr.1 ℓ (j δ₀) N dm (m δ₀) ∧ FlucAt δ₀ hr.1 ℓ (j δ₀) N dm n₀ c₁) := fun N => by
        by_cases hN : 1 ≤ N
        · obtain ⟨dm, n₀, e1, e2, e3⟩ := b2 N hN
          exact ⟨dm, n₀, e1, fun _ => ⟨e2, e3⟩⟩
        · exact ⟨fun _ => 0, 0, fun n => by rw [abs_zero]; have := hC1 δ₀ hr.1 hr.2.1; positivity, fun h => absurd h hN⟩
      choose δm n₀ b4 b5 using b3
      exact ⟨c₁, δm, n₀, fun _ _ _ => ⟨b1, b4, b5⟩⟩
    else ⟨0, fun _ _ => 0, fun _ => 0, fun hδ hle hℓ => absurd ⟨hδ, hle, hℓ⟩ hr⟩
  choose c₁ δm n₀ hP using g2
  intro δ₀ hδ hle ℓ hℓ
  obtain ⟨hj0, hj2, hm, -⟩ := H δ₀ hδ hle
  obtain ⟨q1, q2, q3⟩ := hP δ₀ ℓ hδ hle hℓ
  refine ⟨δm δ₀ ℓ, q2, (R2.free_part δ₀ ℓ hδ (j δ₀) hj0 hj2 (δm δ₀ ℓ)).1, fun N₀ Zlev hZl => ?_⟩
  -- the tori of the given family; the standard ones below `N₀`
  have hsd : ∀ N, ∃ nk : ℕ → ℕ, Tendsto nk atTop atTop ∧ (∀ k, Admissible (j δ₀) N (nk k)) ∧ (N₀ ≤ N → ∀ f, IsTest f → Tendsto (fun k => Zbox δ₀ ℓ (δm δ₀ ℓ N (nk k)) N (nk k) f) atTop (𝓝 (Zlev N f))) := fun N => by
    by_cases hN : N₀ ≤ N
    · obtain ⟨nk, a, b, c⟩ := hZl N hN
      exact ⟨nk, a, b, fun _ => c⟩
    · exact ⟨NewLeanTop.sideE (j δ₀) N, tendsto_atTop_mono (fun k => NewLeanTop.le_sideE (j δ₀) N k hj0) tendsto_id, NewLeanTop.sideE_adm (j δ₀) N, fun h => absurd h hN⟩
  choose sd s1 s2 s3 using hsd
  let w : ℕ → (HiggsIF.Cfg ℤ → ℂ) → ℂ := fun N => ste δ₀ ℓ N (δm δ₀ ℓ) (sd N)
  have hw : Sts δ₀ ℓ hδ (j δ₀) (δm δ₀ ℓ) w := ⟨fun N => ste_isState hδ hj0 _ (s2 N), fun N => ste_inv hδ hj0 hj2 _ (s2 N), fun N => ste_cluster hδ hj0 _ (s2 N) (s1 N)⟩
  refine ⟨w, hw, fun N hN f hf => ?_, ?_⟩
  · have hε : 0 < HiggsIF.eps δ₀ N := HiggsIF.eps_pos hδ N
    obtain ⟨thr, hthr⟩ := fitsBound_B _ hε (toPair f hf)
    have t1 := (s3 N hN f hf).mono_left UE_le
    have t2 := ste_tendsto (ℓ := ℓ) hδ hj0 (δm δ₀ ℓ) (s2 N) (HiggsIF.expPhi (HiggsIF.eps δ₀ N) (fun _ => 0) (toPair f hf)) (isBBL_expPhi_B _ _).measurable (isBBL_expPhi_B _ _).bounded
    unfold Zo
    rw [toPairD_of_isTest f hf]
    refine tendsto_nhds_unique (t1.congr' ?_) t2
    filter_upwards [((s1 N).eventually_ge_atTop thr).filter_mono UE_le] with k hk
    have nz := admissible_ne_zero (j δ₀) N _ hj0 (s2 N k)
    haveI : NeZero (sd N k) := ⟨nz⟩
    rw [sq_eq hδ _ _ k nz]
    exact Zbox_eq_torusExp_B δ₀ ℓ hδ _ N _ (admissible_even (j δ₀) N _ hj2 (s2 N k)) f hf (hthr _ hk)
  -- the data with the states along the given tori at the pair `δ₀, ℓ`, and the standard ones elsewhere
  let om : ℝ → ℝ → ℕ → (HiggsIF.Cfg ℤ → ℂ) → ℂ := fun x y N => if x = δ₀ ∧ y = ℓ then w N else NewLeanTop.fsE x y (j x) N (δm x y)
  have om1 : ∀ N, om δ₀ ℓ N = w N := fun N => if_pos ⟨rfl, rfl⟩
  let D : PaperData := { δbar := δbar, ℓmin := ℓmin, N₀ := fun _ _ => 1, j := j, C := fun δ₀ ℓ => C₁ δ₀ * Real.exp (-2 * ℓ), m := fun δ₀ _ => m δ₀, δm := δm, ω := om }
  have hfs : ∀ (x y : ℝ) (hx : 0 < x), x ≤ δbar → ℓmin x ≤ y → ∀ N, HiggsIF.IsState (Real.sqrt (rhof2 x y N)) (om x y N) ∧ HiggsIF.LatticeInvariant (om x y N) ∧ IsClusterOfTorusMeans x y hx (δm x y) (j x) N (om x y N) := by
    intro x y hx hxl hy N
    by_cases h : x = δ₀ ∧ y = ℓ
    · obtain ⟨rfl, rfl⟩ := h
      rw [om1]; exact ⟨hw.st N, hw.inv N, hw.cl N⟩
    · have e : om x y N = NewLeanTop.fsE x y (j x) N (δm x y) := if_neg h
      rw [e]
      exact ⟨NewLeanTop.fsE_isState x y hx (j x) N (H x hx hxl).1 (δm x y), NewLeanTop.fsE_latticeInvariant interface_proved x y hx (j x) N (H x hx hxl).1 (H x hx hxl).2.1 (δm x y),
        NewLeanTop.fsE_cluster x y hx (j x) N (H x hx hxl).1 (δm x y)⟩
  have P4 : PaperFour D :=
    { regime := ⟨h0, h1, fun x hx hxl => ⟨(H x hx hxl).1, (H x hx hxl).2.1⟩⟩
      counterterm := fun x y hx hxl hy => (hP x y hx hxl hy).2.1
      fineState := fun x y hx hxl hy N _ => hfs x y hx hxl hy N
      reflectionPositive := fun x y hx hxl hy Z hZ => NewLeanTop.rp_E x hx 1 _ (D.ω x y) (fun N _ => (hfs x y hx hxl hy N).1)
        (fun N _ a ha => NewLeanTop.levelRP_E x y hx (j x) N (H x hx hxl).1 (H x hx hxl).2.1 (δm x y) _ (hfs x y hx hxl hy N).2.2 0 (Or.inl rfl) a ha) Z hZ }
  have hD3 : ∀ (x y : ℝ) (hx : 0 < x) (hxl : x ≤ δbar) (hy : ℓmin x ≤ y), PR83CC.D3PosAtCl PR31CC.CurvComb (ShipMain.plainFamily x hx (j x) (fun _ => 1) (fun _ _ => 0) (fun _ => δm x y)) y (m x) := by
    intro x y hx hxl hy N hN F hF hCl hPos
    obtain ⟨K, hK, h⟩ := ((hP x y hx hxl hy).2.2 N hN).1 F hF hCl hPos
    refine ⟨K, hK, fun q hq => ?_⟩
    obtain ⟨M₁, hM⟩ := h q hq
    exact ⟨M₁, fun M _ a1 a2 _ => hM M a1 a2⟩
  have hc : ∀ (x y : ℝ), 0 < x → x ≤ D.δbar → D.ℓmin x ≤ y → FineClustering D x y := by
    intro x y hx hxl hy
    by_cases h : x = δ₀ ∧ y = ℓ
    · obtain ⟨rfl, rfl⟩ := h
      exact fine_seq hx D _ (H x hx hxl).1 (m x) (H x hx hxl).2.2.1 (hD3 x y hx hxl hy) rfl rfl rfl sd s2 s1 fun N => om1 N
    · exact _root_.EG13T1.fineClustering_of_D3PosAtCC D x y hx (ShipMain.plainFamily x hx (j x) (fun _ => 1) (fun _ _ => 0) (fun _ => δm x y))
        (H x hx hxl).1 (m x) (H x hx hxl).2.2.1 (hD3 x y hx hxl hy) rfl rfl rfl fun N => if_neg h
  have eZ : D.Zlev δ₀ ℓ = Zo δ₀ w := by
    funext N f
    show om δ₀ ℓ N _ = w N _
    rw [om1]
  obtain ⟨ψ, ε₀, c₃, r1, r2, r3, r4⟩ := srcLow δ₀ hδ ℓ (j δ₀) hj0 hj2 (δm δ₀ ℓ) 1 (n₀ δ₀ ℓ) (c₁ δ₀ ℓ) q1 fun N hN => (q3 N hN).2
  intro Z hZ
  have hZ' : IsContinuumLimit (D.Zlev δ₀ ℓ) Z := by rw [eZ]; exact hZ
  exact ⟨P4.reflectionPositive δ₀ ℓ hδ hle hℓ Z hZ', (gap_of_fineClustering interface_proved P4 hc δ₀ ℓ hδ hle hℓ).2 Z hZ',
    limNT srcCont srcDeriv δ₀ hδ ℓ (j δ₀) hj0 hj2 (δm δ₀ ℓ) 1 (Zo δ₀ w) (fun N _ => levelLimit_of_fineState interface_proved δ₀ ℓ hδ (δm δ₀ ℓ) (j δ₀) N hj0 hj2 _ (hw.st N) (hw.cl N)) ψ ε₀ c₃ r1 r2 r3 r4 Z hZ⟩

/-- **what the proof gives beyond `GoalNT`, without a new estimate.** The numbers `j, m, C₁` depend on `δ₀` (and on the ratio of the couplings) only; `|δm| ≤ C₁ e^(-2ℓ) 5^(-N)`; level limits exist for all `N`; and for this counterterm,
for EVERY family `Z_N` (`N ≥ N₀`) of infinite-volume limits along tori whose sides are multiples of `j 5^N`: every subsequence has a convergent subsequence, and EVERY limit along a subsequence is invariant under all
translations, continuous in time, reflection positive, has the gap `m/δ₀`, satisfies `NonTriv`, has a finite mass, and has one source `f` at positive time with `|Z(f)|² < Z(f - θf)`. -/
def GoalSharp [LamR] : Prop :=
    ∃ δbar : ℝ, 0 < δbar ∧ δbar ≤ (10 : ℝ) ^ (-399 : ℤ) ∧ ∀ δ₀ : ℝ, 0 < δ₀ → δ₀ ≤ δbar → ∃ (j : ℕ) (m C₁ ℓmin : ℝ), 0 < j ∧ Even j ∧ 0 < m ∧ ∀ ℓ : ℝ, ℓmin ≤ ℓ →
    ∃ δm : ℕ → ℕ → ℝ, (∀ N n, |δm N n| ≤ C₁ * Real.exp (-2 * ℓ) / 5 ^ N) ∧ (∃ Zlev : ℕ → Source → ℂ, ∀ N, IsLevelLimit δ₀ ℓ δm j N (Zlev N)) ∧
      ∀ (N₀ : ℕ) (Zlev : ℕ → Source → ℂ), (∀ N, N₀ ≤ N → IsLevelLimit δ₀ ℓ δm j N (Zlev N)) →
      (∀ Nk : ℕ → ℕ, StrictMono Nk → ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ Z, IsLimit Zlev (Nk ∘ φ) Z) ∧
      ∀ Nk : ℕ → ℕ, StrictMono Nk → ∀ Z, IsLimit Zlev Nk Z →
        (∀ (v : R3) (f : Source), IsTest f → Z (fun x => f (x - v)) = Z f) ∧ TimeContinuous Z ∧ ReflectionPositive Z ∧ Gap (m / δ₀) Z ∧ NonTriv Z ∧
          (∃ μ₀ : ℝ, ∀ μ, μ₀ ≤ μ → ¬ Gap μ Z) ∧ ∃ f, IsTest f ∧ PositiveTime f ∧ ‖Z f‖ < 1 ∧ ‖Z f‖ ^ 2 < (Z (f - θ f)).re

/-- the stronger statement, from the same two inputs. -/
theorem goalNT_sharp [LamR] (hS : LitScalar) (hG : LitGauge) : GoalSharp := by
  classical
  obtain ⟨δbar, h0, h1, H⟩ := uniformNT hS hG flowHF goodEx obsLaw expEx locThm intThm convT formH thmCThm priceC
    (unitTilt (unitBulk gasBulk) abstOK boundsMono freeLabel) boundsMono intSumU rowH mdlMean avgShift avgForm (avgLow mdlMean)
  have g : ∀ δ₀ : ℝ, ∃ (j : ℕ) (m C₁ ℓmin : ℝ), ∀ hδ : 0 < δ₀, δ₀ ≤ δbar → 0 < j ∧ Even j ∧ 0 < m ∧ ∀ ℓ : ℝ, ℓmin ≤ ℓ → ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ N : ℕ, 1 ≤ N → ∃ (dm : ℕ → ℝ) (n₀ : ℕ),
      (∀ n, |dm n| ≤ C₁ * Real.exp (-2 * ℓ) / 5 ^ N) ∧ R2.GapAt δ₀ hδ ℓ j N dm m ∧ FlucAt δ₀ hδ ℓ j N dm n₀ c₁ := fun δ₀ =>
    if hr : 0 < δ₀ ∧ δ₀ ≤ δbar then by
      obtain ⟨j, m, C₁, ℓmin, a⟩ := H δ₀ hr.1 hr.2
      exact ⟨j, m, C₁, ℓmin, fun _ _ => a⟩
    else ⟨0, 0, 0, 0, fun hδ hle => absurd ⟨hδ, hle⟩ hr⟩
  choose j m C₁ ℓmin hj using g
  refine ⟨δbar, h0, h1, fun δ₀ hδ hle => ?_⟩
  obtain ⟨a1, a2, a3, -⟩ := hj δ₀ hδ hle
  refine ⟨j δ₀, m δ₀, C₁ δ₀, ℓmin δ₀, a1, a2, a3, fun ℓ hℓ => ?_⟩
  obtain ⟨δm, b1, b2, b3⟩ := fam_every δbar h0 h1 j m C₁ ℓmin hj δ₀ hδ hle ℓ hℓ
  refine ⟨δm, b1, ⟨_, b2⟩, fun N₀ Zlev hZl => ?_⟩
  obtain ⟨w, hw, e, b4⟩ := b3 N₀ Zlev hZl
  have conv : ∀ {Nk : ℕ → ℕ}, StrictMono Nk → ∀ {Z}, IsLimit Zlev Nk Z ↔ IsLimit (Zo δ₀ w) Nk Z := by
    intro Nk hN Z
    have hev : ∀ f, IsTest f → (fun k => Zlev (Nk k) f) =ᶠ[atTop] fun k => Zo δ₀ w (Nk k) f := fun f hf => by
      filter_upwards [hN.tendsto_atTop.eventually_ge_atTop N₀] with k hk
      exact e _ hk f hf
    exact ⟨fun h f hf => (h f hf).congr' (hev f hf), fun h f hf => (h f hf).congr' (hev f hf).symm⟩
  refine ⟨fun Nk hN => ?_, fun Nk hN Z hZ => ?_⟩
  · obtain ⟨φ, hφ, Z, hZ⟩ := limits_exist a1 a2 hw hN
    exact ⟨φ, hφ, Z, (conv (hN.comp hφ)).2 hZ⟩
  · obtain ⟨c1, c2⟩ := limits_auto a1 a2 hw hN ((conv hN).1 hZ)
    obtain ⟨p1, p2, p3⟩ := b4 Z c2
    obtain ⟨-, -, -, hTI, hTC⟩ := id c2
    obtain ⟨μ₀, -, hμ⟩ := (finite_mass p1 hTI hTC).1 p3
    have hlev : ∀ N, 0 ≤ N → IsLevelLimit δ₀ ℓ δm (j δ₀) N (Zo δ₀ w N) := fun N _ => levelLimit_of_fineState interface_proved δ₀ ℓ hδ δm (j δ₀) N a1 a2 _ (hw.st N) (hw.cl N)
    obtain ⟨f, f1, f2, f3, -, f4, -⟩ := (nonTriv_model hδ a1 hlev c2 p1).1 p3
    exact ⟨c1, hTC, p1, p2, p3, ⟨μ₀, hμ⟩, f, f1, f2, f3, f4⟩

/-- it contains `GoalNT`. -/
theorem goalNT_of_sharp [LamR] (h : GoalSharp) : GoalNT := by
  obtain ⟨δbar, h0, h1, H⟩ := h
  refine ⟨δbar, h0, h1, fun δ₀ hδ hle => ?_⟩
  obtain ⟨j, m, C₁, ℓmin, a1, a2, a3, H⟩ := H δ₀ hδ hle
  refine ⟨ℓmin, fun ℓ hℓ => ?_⟩
  obtain ⟨δm, b1, ⟨Zlev, b2⟩, b3⟩ := H ℓ hℓ
  obtain ⟨c1, c2⟩ := b3 0 Zlev fun N _ => b2 N
  refine ⟨0, j, _, m, δm, a1, a2, a3, b1, Zlev, fun N _ => b2 N, ?_, ?_⟩
  · obtain ⟨φ, hφ, Z, hZ⟩ := c1 id strictMono_id
    obtain ⟨d1, d2, -⟩ := c2 (id ∘ φ) (strictMono_id.comp hφ) Z hZ
    exact ⟨Z, id ∘ φ, strictMono_id.comp hφ, hZ, fun t f hf => by rw [shift_eq_tr]; exact d1 _ f hf, d2⟩
  · rintro Z ⟨Nk, hN, hZ, -, -⟩
    obtain ⟨-, -, d3, d4, d5, -⟩ := c2 Nk hN Z hZ
    exact ⟨d3, d4, d5⟩

/-! # PART 4: the clauses on `Z` do not exclude a Gaussian -/

section gauss
variable (μ : ℝ)

/-- the component 01 on the time axis. -/
def ln (f : Source) : ℝ → ℝ := fun s => f (Pi.single 2 s) 0 1

structure CC (u : ℝ → ℝ) : Prop where
  c : Continuous u
  s : HasCompactSupport u

theorem ln_cc {f : Source} (hf : IsTest f) : CC (ln f) := by
  constructor
  · have h1 : Continuous fun s : ℝ => f (Pi.single 2 s) := hf.1.continuous.comp (continuous_single (A := fun _ : Fin 3 => ℝ) 2)
    exact (continuous_apply 1).comp ((continuous_apply 0).comp h1)
  · refine HasCompactSupport.intro (hf.2.1.isCompact.image (continuous_apply (A := fun _ : Fin 3 => ℝ) 2)) fun s hs => ?_
    by_contra h
    refine hs ⟨Pi.single 2 s, subset_tsupport _ fun h0 => h ?_, by simp⟩
    show f _ 0 1 = 0
    rw [h0]; rfl

theorem ln_sub (f g : Source) : ln (f - g) = fun s => ln f s - ln g s := rfl
theorem ln_neg (f : Source) : ln (-f) = fun s => -ln f s := rfl
theorem ln_shift (t : ℝ) (f : Source) : ln (shift t f) = fun s => ln f (s - t) := by
  funext s
  show f _ 0 1 = f _ 0 1
  rw [← Pi.single_smul', smul_eq_mul, mul_one, Pi.single_sub]
theorem ln_theta (f : Source) : ln (θ f) = fun s => ln f (-s) := by
  funext s
  have h : timeRefl (Pi.single 2 s) = Pi.single 2 (-s) := by
    funext i; fin_cases i <;> simp [timeRefl, sgn]
  show sgn 0 * sgn 1 * f (timeRefl (Pi.single 2 s)) 0 1 = f _ 0 1
  rw [h]; simp [sgn]
theorem ln_pos {f : Source} (hf : PositiveTime f) {s : ℝ} (hs : s ≤ 0) : ln f s = 0 := by
  by_contra h
  have h1 : (Pi.single 2 s : R3) ∈ tsupport f := subset_tsupport _ fun h0 => h (by show f _ 0 1 = 0; rw [h0]; rfl)
  have h2 : 0 < (Pi.single 2 s : R3) 2 := hf h1
  simp at h2; linarith

/-- the covariance `e^(-μ|s-t|)`. -/
def K0 (u v : ℝ → ℝ) : ℝ := ∫ p : ℝ × ℝ, Real.exp (-μ * |p.1 - p.2|) * (u p.1 * v p.2)

theorem K0_int {u v : ℝ → ℝ} (hu : CC u) (hv : CC v) : Integrable fun p : ℝ × ℝ => Real.exp (-μ * |p.1 - p.2|) * (u p.1 * v p.2) := by
  refine Continuous.integrable_of_hasCompactSupport ?_ ?_
  · exact (by fun_prop : Continuous fun p : ℝ × ℝ => Real.exp (-μ * |p.1 - p.2|)).mul ((hu.c.comp continuous_fst).mul (hv.c.comp continuous_snd))
  · refine HasCompactSupport.intro (hu.s.isCompact.prod hv.s.isCompact) fun p hp => ?_
    rw [Set.mem_prod, not_and_or] at hp
    rcases hp with h | h
    · rw [image_eq_zero_of_notMem_tsupport h]; ring
    · rw [image_eq_zero_of_notMem_tsupport h]; ring

theorem K0_symm (u v : ℝ → ℝ) : K0 μ u v = K0 μ v u := by
  unfold K0
  rw [Measure.volume_eq_prod, ← integral_prod_swap]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  show Real.exp (-μ * |p.2 - p.1|) * (u p.2 * v p.1) = Real.exp (-μ * |p.1 - p.2|) * (v p.1 * u p.2)
  rw [abs_sub_comm]; ring

theorem K0_sub {u v : ℝ → ℝ} (hu : CC u) (hv : CC v) : K0 μ (fun s => u s - v s) (fun s => u s - v s) = K0 μ u u - 2 * K0 μ v u + K0 μ v v := by
  have h : K0 μ (fun s => u s - v s) (fun s => u s - v s) = K0 μ u u - K0 μ u v - K0 μ v u + K0 μ v v := by
    have hA := K0_int μ hu hu
    have hB := K0_int μ hu hv
    have hC := K0_int μ hv hu
    have hD := K0_int μ hv hv
    have hAB : Integrable fun p : ℝ × ℝ => Real.exp (-μ * |p.1 - p.2|) * (u p.1 * u p.2) - Real.exp (-μ * |p.1 - p.2|) * (u p.1 * v p.2) := hA.sub hB
    have hABC : Integrable fun p : ℝ × ℝ => Real.exp (-μ * |p.1 - p.2|) * (u p.1 * u p.2) - Real.exp (-μ * |p.1 - p.2|) * (u p.1 * v p.2) - Real.exp (-μ * |p.1 - p.2|) * (v p.1 * u p.2) := hAB.sub hC
    unfold K0
    rw [← integral_sub hA hB, ← integral_sub hAB hC, ← integral_add hABC hD]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    simp only; ring
  rw [h, K0_symm μ u v]; ring

theorem K0_tr (u v : ℝ → ℝ) (a : ℝ) : K0 μ (fun s => u (s - a)) (fun s => v (s - a)) = K0 μ u v := by
  unfold K0
  rw [← integral_sub_right_eq_self (fun p : ℝ × ℝ => Real.exp (-μ * |p.1 - p.2|) * (u p.1 * v p.2)) (a, a)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  simp only [Prod.fst_sub, Prod.snd_sub, sub_sub_sub_cancel_right]

theorem K0_ng (u v : ℝ → ℝ) : K0 μ (fun s => u (-s)) (fun s => v (-s)) = K0 μ u v := by
  unfold K0
  rw [← integral_neg_eq_self (fun p : ℝ × ℝ => Real.exp (-μ * |p.1 - p.2|) * (u p.1 * v p.2))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  simp only [Prod.fst_neg, Prod.snd_neg]
  rw [show -p.1 - -p.2 = -(p.1 - p.2) by ring, abs_neg]

def L0 (u : ℝ → ℝ) : ℝ := ∫ s, Real.exp (-μ * s) * u s

theorem cc_neg {u : ℝ → ℝ} (hu : CC u) : CC fun s => u (-s) := ⟨hu.c.comp continuous_neg, hu.s.comp_homeomorph (Homeomorph.neg ℝ)⟩

/-- the reflected field and the field: the covariance has rank one. -/
theorem K0_cross {u v : ℝ → ℝ} (hu : CC u) (hv : CC v) (pu : ∀ s ≤ 0, u s = 0) (pv : ∀ s ≤ 0, v s = 0) : K0 μ (fun s => u (-s)) v = L0 μ u * L0 μ v := by
  have h1 := K0_int μ (cc_neg hu) hv
  unfold K0 L0
  rw [Measure.volume_eq_prod] at h1 ⊢
  rw [integral_prod _ h1, ← integral_neg_eq_self, ← integral_mul_const]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
  show ∫ t, Real.exp (-μ * |-s - t|) * (u (- -s) * v t) = Real.exp (-μ * s) * u s * ∫ t, Real.exp (-μ * t) * v t
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  simp only [neg_neg]
  by_cases hs : s ≤ 0
  · rw [pu s hs]; ring
  · by_cases ht : t ≤ 0
    · rw [pv t ht]; ring
    · push_neg at hs ht
      rw [show -s - t = -(s + t) by ring, abs_neg, abs_of_pos (by linarith), show -μ * (s + t) = -μ * s + -μ * t by ring, Real.exp_add]; ring

theorem L0_tr (u : ℝ → ℝ) (a : ℝ) : L0 μ (fun s => u (s - a)) = Real.exp (-μ * a) * L0 μ u := by
  unfold L0
  rw [← integral_const_mul, ← integral_sub_right_eq_self (fun s => Real.exp (-μ * a) * (Real.exp (-μ * s) * u s)) a]
  refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
  show Real.exp (-μ * s) * u (s - a) = Real.exp (-μ * a) * (Real.exp (-μ * (s - a)) * u (s - a))
  rw [← mul_assoc, ← Real.exp_add]; congr 2; ring

/-- the characteristic functional of a Gaussian field with the covariance `e^(-μ|s-t|)`. -/
def Zg (f : Source) : ℂ := (Real.exp (-(1 / 2) * K0 μ (ln f) (ln f)) : ℝ)

def wt0 (f : Source) : ℝ := Real.exp (-(1 / 2) * K0 μ (ln f) (ln f))

theorem Zg_ti : TimeInvariant (Zg μ) := fun t f _ => by unfold Zg; rw [ln_shift, K0_tr]

theorem Zg_neg (f : Source) : Zg μ (-(θ f)) = (wt0 μ f : ℝ) := by
  unfold Zg wt0
  have h : K0 μ (ln (-θ f)) (ln (-θ f)) = K0 μ (ln f) (ln f) := by
    rw [ln_neg, ln_theta, ← K0_ng μ (ln f) (ln f)]
    unfold K0
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    show _ = _
    ring
  rw [h]

theorem Zg_pair {f g : Source} (hf : IsTest f) (hf' : PositiveTime f) (hg : IsTest g) (hg' : PositiveTime g) {t : ℝ} (ht : 0 ≤ t) :
    Zg μ (shift t g - θ f) = (wt0 μ f * wt0 μ g * Real.exp (Real.exp (-μ * t) * (L0 μ (ln f) * L0 μ (ln g))) : ℝ) := by
  have h : K0 μ (ln (shift t g - θ f)) (ln (shift t g - θ f)) = K0 μ (ln g) (ln g) - 2 * (Real.exp (-μ * t) * (L0 μ (ln f) * L0 μ (ln g))) + K0 μ (ln f) (ln f) := by
    have p1 := isTest_shift_B t g hg
    have p2 := shift_pos ht hg'
    rw [ln_sub, K0_sub μ (ln_cc p1) (ln_cc (isTest_theta_B f hf)), ln_theta, K0_cross μ (ln_cc hf) (ln_cc p1) (fun s hs => ln_pos hf' hs) (fun s hs => ln_pos p2 hs), K0_ng, ln_shift, K0_tr, L0_tr]
    ring
  unfold Zg wt0
  rw [h, ← Real.exp_add, ← Real.exp_add]
  congr 2; ring

theorem Zg_tc : TimeContinuous (Zg μ) := fun f₁ f₂ h1 h2 p1 p2 => by
  have hc : Continuous fun t : ℝ => ((wt0 μ f₁ * wt0 μ f₂ * Real.exp (Real.exp (-μ * t) * (L0 μ (ln f₁) * L0 μ (ln f₂))) : ℝ) : ℂ) := by fun_prop
  exact hc.continuousOn.congr fun t ht => Zg_pair μ h1 p1 h2 p2 ht

theorem star_re (r : ℝ) : star (r : ℂ) = (r : ℂ) := Complex.conj_ofReal r

/-- the moments of a finite sum. -/
def Am (a : Elt) (n : ℕ) : ℂ := ∑ i, a.c i * ((wt0 μ (a.f i) * L0 μ (ln (a.f i)) ^ n : ℝ) : ℂ)

theorem Zg_series {a b : Elt} (ha : a.IsPos) (hb : b.IsPos) {t : ℝ} (ht : 0 ≤ t) :
    HasSum (fun n : ℕ => ((Real.exp (-μ * t) ^ n / n.factorial : ℝ) : ℂ) * (star (Am μ a n) * Am μ b n)) (SformShift (Zg μ) t a b) := by
  have h1 : ∀ i j, HasSum (fun n : ℕ => star (a.c i) * b.c j * ((wt0 μ (a.f i) * wt0 μ (b.f j) * ((Real.exp (-μ * t) * (L0 μ (ln (a.f i)) * L0 μ (ln (b.f j)))) ^ n / n.factorial) : ℝ) : ℂ))
      (star (a.c i) * b.c j * Zg μ (shift t (b.f j) - θ (a.f i))) := fun i j => by
    rw [Zg_pair μ (ha i).1 (ha i).2 (hb j).1 (hb j).2 ht]
    refine HasSum.mul_left _ (Complex.hasSum_ofReal.2 (HasSum.mul_left _ ?_))
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  have h2 := hasSum_sum (s := Finset.univ) fun i _ => hasSum_sum (s := Finset.univ) fun j _ => h1 i j
  refine h2.congr_fun ?_
  intro n
  unfold Am
  rw [star_sum, Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [star_mul', star_re]
  push_cast
  rw [mul_pow, mul_pow]
  ring

theorem Sform_shift0 (Z : Source → ℂ) (a b : Elt) : SformShift Z 0 a b = Sform Z a b := by
  have h : ∀ f, shift 0 f = f := fun f => by funext x; simp [shift]
  unfold SformShift Sform; simp only [h]

theorem Zg_sq {a : Elt} (ha : a.IsPos) : HasSum (fun n : ℕ => ‖Am μ a n‖ ^ 2 / (n.factorial : ℝ)) (Sform (Zg μ) a a).re ∧ (Sform (Zg μ) a a).im = 0 := by
  have h := Zg_series μ ha ha le_rfl
  rw [Sform_shift0] at h
  have e : (fun n : ℕ => ((Real.exp (-μ * 0) ^ n / n.factorial : ℝ) : ℂ) * (star (Am μ a n) * Am μ a n)) = fun n : ℕ => ((‖Am μ a n‖ ^ 2 / (n.factorial : ℝ) : ℝ) : ℂ) := by
    funext n
    rw [mul_zero, Real.exp_zero, one_pow, Complex.star_def, mul_comm ((starRingEnd ℂ) _), Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast; ring
  rw [e] at h
  constructor
  · have h2 := Complex.hasSum_re h
    simp only [Complex.ofReal_re] at h2
    exact h2
  · have h2 := Complex.hasSum_im h
    simp only [Complex.ofReal_im] at h2
    exact h2.unique hasSum_zero

theorem Zg_rp : ReflectionPositive (Zg μ) := fun a ha => ⟨(Zg_sq μ ha).1.nonneg fun n => by positivity, (Zg_sq μ ha).2⟩

theorem Zg_gap (hμ : 0 ≤ μ) : Gap μ (Zg μ) := by
  intro a b ha hb t ht
  set q := Real.exp (-μ * t) with hq
  have q0 : 0 < q := Real.exp_pos _
  have q1 : q ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  obtain ⟨PA, -⟩ := Zg_sq μ ha
  obtain ⟨PB, -⟩ := Zg_sq μ hb
  set P := (Sform (Zg μ) a a).re
  set Q := (Sform (Zg μ) b b).re
  set D := SformShift (Zg μ) t a b - Sbar (Zg μ) a * Sval (Zg μ) b with hD
  have e0 : Sbar (Zg μ) a = star (Am μ a 0) := by
    unfold Sbar Am
    rw [star_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Zg_neg, star_mul', star_re, pow_zero, mul_one]
  have e1 : Sval (Zg μ) b = Am μ b 0 := by
    unfold Sval Am
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pow_zero, mul_one]; rfl
  have hs := Zg_series μ ha hb ht
  simp only [← hq] at hs
  -- the series without its first term
  have hs' : HasSum (fun n : ℕ => if n = 0 then (0 : ℂ) else ((q ^ n / n.factorial : ℝ) : ℂ) * (star (Am μ a n) * Am μ b n)) D := by
    have h1 := hs.sub (hasSum_ite_eq 0 (star (Am μ a 0) * Am μ b 0))
    rw [← e0, ← e1] at h1
    refine h1.congr_fun fun n => ?_
    by_cases hn : n = 0
    · subst hn; rw [e0, e1]; simp
    · simp [hn]
  have key : ∀ s : ℝ, 0 < s → ‖D‖ ≤ q * (s * P + s⁻¹ * Q) / 2 := by
    intro s hs0
    have hb1 : HasSum (fun n : ℕ => q * (s * (‖Am μ a n‖ ^ 2 / (n.factorial : ℝ)) + s⁻¹ * (‖Am μ b n‖ ^ 2 / (n.factorial : ℝ))) / 2) (q * (s * P + s⁻¹ * Q) / 2) :=
      (((PA.mul_left s).add (PB.mul_left s⁻¹)).mul_left q).div_const 2
    rw [← hs'.tsum_eq]
    refine tsum_of_norm_bounded hb1 fun n => ?_
    have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
    by_cases hn : n = 0
    · rw [if_pos hn, norm_zero]; positivity
    · rw [if_neg hn, norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have h1 : q ^ n ≤ q := pow_le_of_le_one q0.le q1 hn
      have h2 : ‖Am μ a n‖ * ‖Am μ b n‖ ≤ (s * ‖Am μ a n‖ ^ 2 + s⁻¹ * ‖Am μ b n‖ ^ 2) / 2 := by
        have h3 : 0 ≤ s⁻¹ * (s * ‖Am μ a n‖ - ‖Am μ b n‖) ^ 2 := by positivity
        have h4 : s⁻¹ * (s * ‖Am μ a n‖ - ‖Am μ b n‖) ^ 2 = s * ‖Am μ a n‖ ^ 2 + s⁻¹ * ‖Am μ b n‖ ^ 2 - 2 * (‖Am μ a n‖ * ‖Am μ b n‖) := by field_simp; ring
        linarith
      calc q ^ n / n.factorial * (‖Am μ a n‖ * ‖Am μ b n‖) ≤ q / n.factorial * ((s * ‖Am μ a n‖ ^ 2 + s⁻¹ * ‖Am μ b n‖ ^ 2) / 2) :=
            mul_le_mul (div_le_div_of_nonneg_right h1 hf.le) h2 (by positivity) (by positivity)
        _ = _ := by ring
  have P0 : 0 ≤ P := (Zg_rp μ a ha).1
  have Q0 : 0 ≤ Q := (Zg_rp μ b hb).1
  have hdisc := discrim_le_zero (a := q * P) (b := -2 * ‖D‖) (c := q * Q) fun s => by
    rcases le_or_gt s 0 with h | h
    · have : 0 ≤ -2 * ‖D‖ * s := by nlinarith [norm_nonneg D]
      have h1 : 0 ≤ q * P * (s * s) := mul_nonneg (mul_nonneg q0.le P0) (mul_self_nonneg s)
      have h2 : 0 ≤ q * Q := mul_nonneg q0.le Q0
      linarith
    · have h1 := mul_le_mul_of_nonneg_left (key s h) h.le
      have h2 : s * (q * (s * P + s⁻¹ * Q) / 2) = (q * P * (s * s) + q * Q) / 2 := by field_simp
      rw [h2] at h1; linarith
  unfold discrim at hdisc
  have e2 : Real.exp (-2 * μ * t) = q ^ 2 := by rw [hq, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [e2]
  nlinarith

/-- a source at positive time with a positive density on the time axis. -/
theorem good_source : ∃ f : Source, IsTest f ∧ PositiveTime f ∧ 0 < L0 μ (ln f) := by
  let c : R3 := Pi.single 2 5
  let b : ContDiffBump c := ⟨1, 2, one_pos, one_lt_two⟩
  let s : Fin 3 → Fin 3 → ℝ := fun i j => if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0
  have hs : ∀ i j, s i j = -s j i := by intro i j; fin_cases i <;> fin_cases j <;> simp [s]
  have ht : IsTest (fun x i j => b x * s i j) := by
    refine ⟨contDiff_pi.2 fun i => contDiff_pi.2 fun j => b.contDiff.mul contDiff_const, ?_, fun x i j => ?_⟩
    · refine b.hasCompactSupport.mono fun x hx hbx => hx ?_
      funext i j; show b x * s i j = 0; rw [hbx, zero_mul]
    · show b x * s i j = -(b x * s j i); rw [hs i j]; ring
  have hp : PositiveTime (fun x i j => b x * s i j) := by
    have h1 : tsupport (fun x i j => b x * s i j : Source) ⊆ tsupport b := closure_mono fun x hx hbx => hx (by funext i j; show b x * s i j = 0; rw [hbx, zero_mul])
    intro x hx
    have h2 : x ∈ Metric.closedBall c 2 := by have := h1 hx; rwa [b.tsupport_eq] at this
    have h3 : |x 2 - 5| ≤ 2 := by
      have := (dist_pi_le_iff (by norm_num : (0 : ℝ) ≤ 2)).1 (Metric.mem_closedBall.1 h2) 2
      rw [Real.dist_eq] at this
      simpa [c] using this
    show 0 < x 2
    have := (abs_le.1 h3).1
    linarith
  refine ⟨_, ht, hp, ?_⟩
  have hcc := ln_cc ht
  have e : ∀ x, ln (fun x i j => b x * s i j) x = b (Pi.single 2 x) := fun x => by show b _ * s 0 1 = _; simp [s]
  unfold L0
  refine Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero ((by fun_prop : Continuous fun x : ℝ => Real.exp (-μ * x)).mul hcc.c) hcc.s.mul_left (fun x => ?_) (x := 5) ?_
  · show 0 ≤ Real.exp (-μ * x) * _
    rw [e]; exact mul_nonneg (Real.exp_pos _).le b.nonneg
  · rw [e]
    have h2 : b c = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
    show Real.exp (-μ * 5) * b c ≠ 0
    rw [h2, mul_one]; exact (Real.exp_pos _).ne'

/-- **a Gaussian functional satisfies every clause on `Z` in `GoalNT`**, with the exact mass `μ`. So the clauses do not say that the limit is not Gaussian. (This functional is not invariant under space translations or rotations: the clauses do not say that either.) -/
theorem gaussian_ok (hμ : 0 < μ) : (∀ f, Zg μ f = (Real.exp (-(1 / 2) * ∫ p : ℝ × ℝ, Real.exp (-μ * |p.1 - p.2|) * (f (Pi.single 2 p.1) 0 1 * f (Pi.single 2 p.2) 0 1)) : ℝ)) ∧
    TimeInvariant (Zg μ) ∧ TimeContinuous (Zg μ) ∧ ReflectionPositive (Zg μ) ∧ Gap μ (Zg μ) ∧ NonTriv (Zg μ) := by
  refine ⟨fun f => rfl, Zg_ti μ, Zg_tc μ, Zg_rp μ, Zg_gap μ hμ.le, ?_⟩
  have h1 : Zg μ 0 = 1 := by
    have h : K0 μ (ln 0) (ln 0) = 0 := by
      unfold K0
      have : ∀ p : ℝ × ℝ, Real.exp (-μ * |p.1 - p.2|) * (ln 0 p.1 * ln 0 p.2) = 0 := fun p => by
        have : ln (0 : Source) p.1 = 0 := rfl
        rw [this]; ring
      simp only [this, integral_zero]
    unfold Zg; rw [h]; simp
  obtain ⟨f, hf, hf', hL⟩ := good_source μ
  refine (nonTriv_iff_single (Zg_rp μ) h1).2 ⟨f, hf, hf', ?_⟩
  have h2 := Zg_pair μ hf hf' hf hf' le_rfl
  have h3 : shift 0 f = f := by funext x; simp [shift]
  rw [h3, mul_zero, Real.exp_zero, one_mul] at h2
  have h4 : ‖Zg μ f‖ = wt0 μ f := by
    show ‖((wt0 μ f : ℝ) : ℂ)‖ = _
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (show 0 < wt0 μ f from Real.exp_pos _)]
  rw [h2, h4, Complex.ofReal_re]
  have h5 : 1 < Real.exp (L0 μ (ln f) * L0 μ (ln f)) := Real.one_lt_exp_iff.2 (by positivity)
  have h6 : 0 < wt0 μ f := Real.exp_pos _
  nlinarith [mul_pos h6 h6]

end gauss

end
end R3

#print axioms R3.old_witness_excluded
#print axioms R3.const_not_nonTriv
#print axioms R3.nonTriv_congr
#print axioms R3.nonTriv_iff_lt
#print axioms R3.nonTriv_iff_single
#print axioms R3.finite_mass
#print axioms R3.nonTriv_model
#print axioms R3.triv_iff_independent
#print axioms R3.Zbox_sc
#print axioms R3.goalNT_iff_fam
#print axioms R3.fam_shift
#print axioms R3.fam_base
#print axioms R3.fam_masses
#print axioms R3.goalNT_any_mass
#print axioms R3.interleave
#print axioms R3.goalNT_two_limits
#print axioms R3.limits_auto
#print axioms R3.limits_exist
#print axioms R3.fam_every
#print axioms R3.goalNT_sharp
#print axioms R3.goalNT_of_sharp
#print axioms R3.gaussian_ok
