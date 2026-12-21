import PaperPoly

/-!
# The algebra of one step: proofs of `NBCalc`, `NBMove`, `NBInt`, `MergeW`, `Merge`, `RatioBound`

The statements are those of the module `PaperPoly`. Steps: 1 elementary rules of the norm `Sys.NB`, 2 series, 3 change of the cube and mixed differences,
4 integrals, 5 merging along a graph, 6 the ratio of partition functions.
-/

set_option autoImplicit false

open Finset
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

variable {Q : Type}

/-! ## step 1: the elementary rules -/

theorem Sys.NB.nonneg {s : Sys Q} {q : Q} {F : s.Om → ℂ} {B : ℝ} (h : s.NB q F B) : 0 ≤ B := by
  obtain ⟨f, b, h1, -, -, h4⟩ := h
  refine le_trans (Finset.sum_nonneg fun T _ => ?_) h4
  exact mul_nonneg (zero_le_one.trans (s.one_le q T)) (h1 T).1

theorem Sys.NB.norm_le {s : Sys Q} {q : Q} {F : s.Om → ℂ} {B : ℝ} (h : s.NB q F B) (ω : s.Om) : ‖F ω‖ ≤ B := by
  obtain ⟨f, b, h1, h2, h3, h4⟩ := h
  rw [h3 ω]
  refine le_trans (norm_sum_le _ _) (le_trans (Finset.sum_le_sum fun T _ => ?_) h4)
  exact (h2 T ω).trans (le_mul_of_one_le_left (h1 T).1 (s.one_le q T))

theorem Sys.NB.mono {s : Sys Q} {q : Q} {F : s.Om → ℂ} {B B' : ℝ} (h : s.NB q F B) (hB : B ≤ B') : s.NB q F B' := by
  obtain ⟨f, b, h1, h2, h3, h4⟩ := h
  exact ⟨f, b, h1, h2, h3, h4.trans hB⟩

/-- replace the function by an equal one. -/
theorem Sys.NB.congr {s : Sys Q} {q : Q} {F G : s.Om → ℂ} {B : ℝ} (h : s.NB q F B) (hFG : ∀ ω, G ω = F ω) : s.NB q G B := by
  have : G = F := funext hFG
  rw [this]; exact h

theorem Sys.NB.of_reads {s : Sys Q} (q : Q) (T : Finset s.I) {F : s.Om → ℂ} {M : ℝ} (hM : 0 ≤ M) (hr : s.Reads T F)
    (hF : ∀ ω, ‖F ω‖ ≤ M) : s.NB q F (s.wt q T * M) := by
  refine ⟨fun U ω => if U = T then F ω else 0, fun U => if U = T then M else 0, fun U => ?_, fun U ω => ?_, fun ω => ?_, ?_⟩
  · by_cases hU : U = T
    · subst hU
      refine ⟨by simpa using hM, fun ω ω' h => ?_⟩
      simpa using hr ω ω' h
    · refine ⟨by simp [hU], fun ω ω' h => ?_⟩
      simp [hU]
  · by_cases hU : U = T
    · simpa [hU] using hF ω
    · simp [hU]
  · simp
  · simp

theorem Sys.NB.sum {s : Sys Q} {q : Q} {ι : Type*} (J : Finset ι) {F : ι → s.Om → ℂ} {B : ι → ℝ} (h : ∀ i ∈ J, s.NB q (F i) (B i)) :
    s.NB q (fun ω => ∑ i ∈ J, F i ω) (∑ i ∈ J, B i) := by
  choose! f b h1 h2 h3 h4 using h
  refine ⟨fun T ω => ∑ i ∈ J, f i T ω, fun T => ∑ i ∈ J, b i T, fun T => ⟨?_, fun ω ω' hω => ?_⟩, fun T ω => ?_, fun ω => ?_, ?_⟩
  · exact Finset.sum_nonneg fun i hi => (h1 i hi T).1
  · exact Finset.sum_congr rfl fun i hi => (h1 i hi T).2 ω ω' hω
  · exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => h2 i hi T ω)
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i hi => h3 i hi ω
  · have : ∑ T, s.wt q T * ∑ i ∈ J, b i T = ∑ i ∈ J, ∑ T, s.wt q T * b i T := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun T _ => Finset.mul_sum _ _ _
    rw [this]
    exact Finset.sum_le_sum fun i hi => h4 i hi

theorem Sys.NB.add {s : Sys Q} {q : Q} {F G : s.Om → ℂ} {A B : ℝ} (hF : s.NB q F A) (hG : s.NB q G B) :
    s.NB q (fun ω => F ω + G ω) (A + B) := by
  have h := Sys.NB.sum (s := s) (q := q) (Finset.univ : Finset Bool) (F := fun i => if i then F else G) (B := fun i => if i then A else B)
    (by intro i _; cases i <;> simpa)
  refine (h.congr fun ω => ?_).mono (le_of_eq ?_) <;> simp

theorem Sys.NB.const {s : Sys Q} (q : Q) (c : ℂ) : s.NB q (fun _ => c) ‖c‖ := by
  have h := Sys.NB.of_reads (s := s) q ∅ (F := fun _ => c) (M := ‖c‖) (norm_nonneg _) (fun _ _ _ => rfl) (fun _ => le_rfl)
  rwa [s.wt_empty, one_mul] at h

theorem Sys.NB.one {s : Sys Q} (q : Q) : s.NB q (fun _ => (1 : ℂ)) 1 := by
  simpa using Sys.NB.const (s := s) q 1

theorem Sys.Reads.mono {s : Sys Q} {S T : Finset s.I} {f : s.Om → ℂ} (h : s.Reads S f) (hST : S ⊆ T) : s.Reads T f :=
  fun ω ω' hω => h ω ω' fun i hi => hω i (hST hi)

theorem Sys.NB.mul {s : Sys Q} {q : Q} {F G : s.Om → ℂ} {A B : ℝ} (hF : s.NB q F A) (hG : s.NB q G B) :
    s.NB q (fun ω => F ω * G ω) (A * B) := by
  have hA := hF.nonneg
  obtain ⟨f, a, h1, h2, h3, h4⟩ := hF
  obtain ⟨g, b, k1, k2, k3, k4⟩ := hG
  have key := Sys.NB.sum (s := s) (q := q) ((Finset.univ : Finset (Finset s.I)) ×ˢ (Finset.univ : Finset (Finset s.I)))
    (F := fun p ω => f p.1 ω * g p.2 ω) (B := fun p => s.wt q (p.1 ∪ p.2) * (a p.1 * b p.2)) (by
      rintro ⟨S, T⟩ -
      refine Sys.NB.of_reads q (S ∪ T) (mul_nonneg (h1 S).1 (k1 T).1) (fun ω ω' hω => ?_) (fun ω => ?_)
      · show f S ω * g T ω = f S ω' * g T ω'
        rw [(h1 S).2.mono Finset.subset_union_left ω ω' hω, (k1 T).2.mono Finset.subset_union_right ω ω' hω]
      · show ‖f S ω * g T ω‖ ≤ a S * b T
        rw [norm_mul]
        exact mul_le_mul (h2 S ω) (k2 T ω) (norm_nonneg _) (h1 S).1)
  refine (key.congr fun ω => ?_).mono ?_
  · rw [h3 ω, k3 ω, Finset.sum_mul_sum, Finset.sum_product]
  · calc _ ≤ ∑ p ∈ (Finset.univ : Finset (Finset s.I)) ×ˢ (Finset.univ : Finset (Finset s.I)), (s.wt q p.1 * a p.1) * (s.wt q p.2 * b p.2) := by
          refine Finset.sum_le_sum fun p _ => ?_
          calc _ ≤ (s.wt q p.1 * s.wt q p.2) * (a p.1 * b p.2) :=
                mul_le_mul_of_nonneg_right (s.wt_union q p.1 p.2) (mul_nonneg (h1 _).1 (k1 _).1)
            _ = _ := by ring
      _ = (∑ T, s.wt q T * a T) * ∑ T, s.wt q T * b T := by rw [Finset.sum_mul_sum, Finset.sum_product]
      _ ≤ A * B := mul_le_mul h4 k4 (Finset.sum_nonneg fun T _ => mul_nonneg (zero_le_one.trans (s.one_le q T)) (k1 T).1) hA

theorem Sys.NB.const_mul {s : Sys Q} {q : Q} {F : s.Om → ℂ} {B : ℝ} (c : ℂ) (h : s.NB q F B) : s.NB q (fun ω => c * F ω) (‖c‖ * B) :=
  (Sys.NB.const q c).mul h

theorem Sys.NB.neg {s : Sys Q} {q : Q} {F : s.Om → ℂ} {B : ℝ} (h : s.NB q F B) : s.NB q (fun ω => - F ω) B := by
  refine ((h.const_mul (-1)).congr fun ω => ?_).mono (le_of_eq ?_) <;> simp

theorem Sys.NB.sub {s : Sys Q} {q : Q} {F G : s.Om → ℂ} {A B : ℝ} (hF : s.NB q F A) (hG : s.NB q G B) :
    s.NB q (fun ω => F ω - G ω) (A + B) :=
  (hF.add hG.neg).congr fun _ => sub_eq_add_neg _ _

theorem Sys.NB.prod {s : Sys Q} {q : Q} {ι : Type*} (J : Finset ι) {F : ι → s.Om → ℂ} {B : ι → ℝ} (h : ∀ i ∈ J, s.NB q (F i) (B i)) :
    s.NB q (fun ω => ∏ i ∈ J, F i ω) (∏ i ∈ J, B i) := by
  induction J using Finset.induction_on with
  | empty => simpa using Sys.NB.one (s := s) q
  | insert i J hi ih =>
    have h1 := h i (Finset.mem_insert_self i J)
    have h2 := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    refine ((h1.mul h2).congr fun ω => ?_).mono (le_of_eq ?_)
    · rw [Finset.prod_insert hi]
    · rw [Finset.prod_insert hi]

theorem Sys.NB.pow {s : Sys Q} {q : Q} {F : s.Om → ℂ} {B : ℝ} (h : s.NB q F B) (n : ℕ) : s.NB q (fun ω => F ω ^ n) (B ^ n) := by
  simpa using Sys.NB.prod (Finset.range n) (F := fun _ => F) (B := fun _ => B) fun _ _ => h

/-! ## step 2: series -/

theorem Sys.NB.tsum {s : Sys Q} {q : Q} {F : ℕ → s.Om → ℂ} {B : ℕ → ℝ} (h : ∀ n, s.NB q (F n) (B n)) (hB : Summable B) :
    s.NB q (fun ω => ∑' n, F n ω) (∑' n, B n) := by
  choose f b h1 h2 h3 h4 using h
  have hw : ∀ T, 0 ≤ s.wt q T := fun T => zero_le_one.trans (s.one_le q T)
  have hbB : ∀ T n, s.wt q T * b n T ≤ B n := fun T n =>
    (Finset.single_le_sum (f := fun T => s.wt q T * b n T) (fun U _ => mul_nonneg (hw U) (h1 n U).1) (Finset.mem_univ T)).trans (h4 n)
  have hbB' : ∀ T n, b n T ≤ B n := fun T n => (le_mul_of_one_le_left (h1 n T).1 (s.one_le q T)).trans (hbB T n)
  have hsb : ∀ T, Summable fun n => b n T := fun T => Summable.of_nonneg_of_le (fun n => (h1 n T).1) (hbB' T) hB
  have hsf : ∀ T ω, Summable fun n => f n T ω := fun T ω => Summable.of_norm_bounded (hsb T) fun n => h2 n T ω
  refine ⟨fun T ω => ∑' n, f n T ω, fun T => ∑' n, b n T, fun T => ⟨tsum_nonneg fun n => (h1 n T).1, fun ω ω' hω => ?_⟩,
    fun T ω => tsum_of_norm_bounded (hsb T).hasSum fun n => h2 n T ω, fun ω => ?_, ?_⟩
  · exact tsum_congr fun n => (h1 n T).2 ω ω' hω
  · rw [← Summable.tsum_finsetSum fun T _ => hsf T ω]
    exact tsum_congr fun n => h3 n ω
  · have e : ∑ T, s.wt q T * ∑' n, b n T = ∑' n, ∑ T, s.wt q T * b n T := by
      rw [Summable.tsum_finsetSum fun T _ => (hsb T).mul_left _]
      exact Finset.sum_congr rfl fun T _ => tsum_mul_left.symm
    show ∑ T, s.wt q T * ∑' n, b n T ≤ _
    rw [e]
    exact Summable.tsum_le_tsum h4 (summable_sum fun T _ => (hsb T).mul_left _) hB

theorem Sys.NB.exp_term {s : Sys Q} {q : Q} {F : s.Om → ℂ} {B : ℝ} (h : s.NB q F B) (n : ℕ) :
    s.NB q (fun ω => F ω ^ n / (n.factorial : ℂ)) (B ^ n / (n.factorial : ℝ)) := by
  refine (((h.pow n).const_mul ((n.factorial : ℂ)⁻¹)).congr fun ω => ?_).mono (le_of_eq ?_)
  · rw [div_eq_inv_mul]
  · rw [div_eq_inv_mul, norm_inv, Complex.norm_natCast]

theorem Sys.NB.exp {s : Sys Q} {q : Q} {F : s.Om → ℂ} {B : ℝ} (h : s.NB q F B) : s.NB q (fun ω => Complex.exp (F ω)) (Real.exp B) := by
  have h1 := Sys.NB.tsum (fun n => h.exp_term n) (Real.summable_pow_div_factorial B)
  refine (h1.congr fun ω => ?_).mono (le_of_eq ?_)
  · rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
  · rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

theorem Sys.NB.exp_sub_one {s : Sys Q} {q : Q} {F : s.Om → ℂ} {B : ℝ} (h : s.NB q F B) :
    s.NB q (fun ω => Complex.exp (F ω) - 1) (Real.exp B - 1) := by
  have h1 := Sys.NB.tsum (fun n => h.exp_term (n + 1)) ((summable_nat_add_iff 1).2 (Real.summable_pow_div_factorial B))
  refine (h1.congr fun ω => ?_).mono (le_of_eq ?_)
  · have e : Summable fun n : ℕ => F ω ^ n / (n.factorial : ℂ) := NormedSpace.expSeries_div_summable (F ω)
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
    show ∑' n : ℕ, F ω ^ n / (n.factorial : ℂ) - 1 = _
    rw [e.tsum_eq_zero_add]
    simp
  · have e : Summable fun n : ℕ => B ^ n / (n.factorial : ℝ) := Real.summable_pow_div_factorial B
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    show _ = ∑' n : ℕ, B ^ n / (n.factorial : ℝ) - 1
    rw [e.tsum_eq_zero_add]
    simp

theorem Sys.NB.one_sub_ne_zero {s : Sys Q} {q : Q} {F : s.Om → ℂ} {B : ℝ} (h : s.NB q F B) (hB : B < 1) (ω : s.Om) : 1 - F ω ≠ 0 := by
  intro h0
  have h1 : F ω = 1 := (sub_eq_zero.1 h0).symm
  have h2 := h.norm_le ω
  rw [h1, norm_one] at h2
  linarith

theorem Sys.NB.inv {s : Sys Q} {q : Q} {F : s.Om → ℂ} {B : ℝ} (h : s.NB q F B) (hB : B < 1) :
    s.NB q (fun ω => (1 - F ω)⁻¹) (1 - B)⁻¹ := by
  have h1 := Sys.NB.tsum (fun n => h.pow n) (summable_geometric_of_lt_one h.nonneg hB)
  refine (h1.congr fun ω => ?_).mono (le_of_eq ?_)
  · exact (tsum_geometric_of_norm_lt_one ((h.norm_le ω).trans_lt hB)).symm
  · exact tsum_geometric_of_lt_one h.nonneg hB

theorem Sys.NB.inv_sub_one {s : Sys Q} {q : Q} {F : s.Om → ℂ} {B : ℝ} (h : s.NB q F B) (hB : B < 1) :
    s.NB q (fun ω => (1 - F ω)⁻¹ - 1) ((1 - B)⁻¹ - 1) := by
  refine ((h.mul (h.inv hB)).congr fun ω => ?_).mono (le_of_eq ?_)
  · have := h.one_sub_ne_zero hB ω
    field_simp
    ring
  · have : 1 - B ≠ 0 := by linarith
    field_simp
    ring

theorem nbCalc : NBCalc := by
  intro Q s q
  refine ⟨fun F B h => ⟨h.nonneg, h.norm_le⟩, fun F B B' h hB => h.mono hB, fun T F M hM hr hF => Sys.NB.of_reads q T hM hr hF,
    fun F G A B hF hG => ⟨hF.add hG, hF.mul hG⟩, fun F c B h => h.const_mul c, fun J F B h => ⟨Sys.NB.sum J h, Sys.NB.prod J h⟩,
    fun F B h hB => Sys.NB.tsum h hB, fun F B h => ⟨h.exp, h.exp_sub_one⟩, fun F B h hB => ⟨h.one_sub_ne_zero hB, h.inv hB⟩⟩

/-! ## step 3: the change of the cube, mixed differences -/

theorem Sys.NB.move {s : Sys Q} {d : Q → Q → ℕ} {A γ : ℝ} (hd : s.Lip d A γ) (q q' : Q) {F : s.Om → ℂ} {B : ℝ}
    (hA : 0 ≤ A) (h : s.NB q' F B) : s.NB q F (A * Real.exp (γ * (d q q' : ℝ)) * B) := by
  obtain ⟨f, b, h1, h2, h3, h4⟩ := h
  refine ⟨f, b, h1, h2, h3, ?_⟩
  calc ∑ T, s.wt q T * b T ≤ ∑ T, A * Real.exp (γ * (d q q' : ℝ)) * (s.wt q' T * b T) := by
        refine Finset.sum_le_sum fun T _ => ?_
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hd q q' T) (h1 T).1
    _ = A * Real.exp (γ * (d q q' : ℝ)) * ∑ T, s.wt q' T * b T := (Finset.mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left h4 (mul_nonneg hA (Real.exp_pos _).le)

/-- the alternating sum of a function that does not read one of the parameters of `T` is zero. -/
theorem NmP.alt_zero {s : Sys Q} {U : Finset s.I} {f : s.Om → ℂ} (hf : s.Reads U f) (T : Finset s.I) (i : s.I) (hiT : i ∈ T) (hiU : i ∉ U)
    (ω ω' : s.Om) : ∑ S ∈ T.powerset, (-1 : ℂ) ^ (T.card - S.card) * f (fun j => if j ∈ S then ω' j else ω j) = 0 := by
  obtain ⟨R, hiR, rfl⟩ : ∃ R : Finset s.I, i ∉ R ∧ insert i R = T := ⟨T.erase i, Finset.notMem_erase i T, Finset.insert_erase hiT⟩
  rw [Finset.sum_powerset_insert hiR, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun S hS => ?_
  have hSR := Finset.mem_powerset.1 hS
  have hiS : i ∉ S := fun h => hiR (hSR h)
  have hc := Finset.card_le_card hSR
  rw [Finset.card_insert_of_notMem hiR, Finset.card_insert_of_notMem hiS]
  have e1 : R.card + 1 - S.card = (R.card - S.card) + 1 := by omega
  have e2 : R.card + 1 - (S.card + 1) = R.card - S.card := by omega
  have e3 : f (fun j => if j ∈ insert i S then ω' j else ω j) = f (fun j => if j ∈ S then ω' j else ω j) := by
    refine hf _ _ fun j hj => ?_
    have hji : j ≠ i := fun h => hiU (h ▸ hj)
    simp [Finset.mem_insert, hji]
  rw [e1, e2, e3, pow_succ]
  ring

theorem Sys.NB.mixed {s : Sys Q} {q : Q} {F : s.Om → ℂ} {B : ℝ} (h : s.NB q F B) (T : Finset s.I) (ω ω' : s.Om) :
    ‖∑ S ∈ T.powerset, (-1 : ℂ) ^ (T.card - S.card) * F (fun i => if i ∈ S then ω' i else ω i)‖ * s.wt q T ≤ 2 ^ T.card * B := by
  obtain ⟨f, b, h1, h2, h3, h4⟩ := h
  have e : ∑ S ∈ T.powerset, (-1 : ℂ) ^ (T.card - S.card) * F (fun i => if i ∈ S then ω' i else ω i) =
      ∑ U, ∑ S ∈ T.powerset, (-1 : ℂ) ^ (T.card - S.card) * f U (fun i => if i ∈ S then ω' i else ω i) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [h3, Finset.mul_sum]
  have hwT : 0 ≤ s.wt q T := zero_le_one.trans (s.one_le q T)
  have hU : ∀ U, ‖∑ S ∈ T.powerset, (-1 : ℂ) ^ (T.card - S.card) * f U (fun i => if i ∈ S then ω' i else ω i)‖ * s.wt q T ≤
      2 ^ T.card * (s.wt q U * b U) := by
    intro U
    by_cases hTU : T ⊆ U
    · have h5 : ‖∑ S ∈ T.powerset, (-1 : ℂ) ^ (T.card - S.card) * f U (fun i => if i ∈ S then ω' i else ω i)‖ ≤ 2 ^ T.card * b U := by
        refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => b U) fun S _ => ?_).trans (le_of_eq ?_))
        · rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
          exact h2 U _
        · rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul]
          push_cast; ring
      calc _ ≤ (2 ^ T.card * b U) * s.wt q U :=
            mul_le_mul h5 (s.wt_mono q T U hTU) hwT (mul_nonneg (by positivity) (h1 U).1)
        _ = _ := by ring
    · obtain ⟨i, hiT, hiU⟩ := Finset.not_subset.1 hTU
      rw [NmP.alt_zero (h1 U).2 T i hiT hiU ω ω', norm_zero, zero_mul]
      exact mul_nonneg (by positivity) (mul_nonneg (zero_le_one.trans (s.one_le q U)) (h1 U).1)
  rw [e]
  calc _ ≤ (∑ U, ‖∑ S ∈ T.powerset, (-1 : ℂ) ^ (T.card - S.card) * f U (fun i => if i ∈ S then ω' i else ω i)‖) * s.wt q T :=
        mul_le_mul_of_nonneg_right (norm_sum_le _ _) hwT
    _ ≤ ∑ U, 2 ^ T.card * (s.wt q U * b U) := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun U _ => hU U
    _ = 2 ^ T.card * ∑ U, s.wt q U * b U := (Finset.mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left h4 (by positivity)

theorem nbMove : NBMove := by
  intro Q s
  exact ⟨fun d A γ hA hd q q' F B h => h.move hd q q' hA, fun q F B h T ω ω' => h.mixed T ω ω'⟩

/-! ## step 4: integrals -/

theorem Sys.NB.int {α : Type*} [MeasurableSpace α] (μ : MeasureTheory.Measure α) (s : Sys Q) (q : Q) {g : Finset s.I → α → s.Om → ℂ}
    {b : Finset s.I → α → ℝ} (hr : ∀ T x, s.Reads T (g T x)) (hm : ∀ T ω, MeasureTheory.AEStronglyMeasurable (fun x => g T x ω) μ)
    (hb : ∀ T, MeasureTheory.Integrable (b T) μ) (h0 : ∀ T x, 0 ≤ b T x) (hg : ∀ T x ω, ‖g T x ω‖ ≤ b T x) :
    s.NB q (fun ω => ∫ x, ∑ T, g T x ω ∂μ) (∑ T, s.wt q T * ∫ x, b T x ∂μ) := by
  have hi : ∀ T ω, MeasureTheory.Integrable (fun x => g T x ω) μ := fun T ω =>
    (hb T).mono' (hm T ω) (Filter.Eventually.of_forall fun x => hg T x ω)
  refine ⟨fun T ω => ∫ x, g T x ω ∂μ, fun T => ∫ x, b T x ∂μ, fun T => ⟨MeasureTheory.integral_nonneg (h0 T), fun ω ω' hω => ?_⟩,
    fun T ω => MeasureTheory.norm_integral_le_of_norm_le (hb T) (Filter.Eventually.of_forall fun x => hg T x ω), fun ω => ?_, le_rfl⟩
  · exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => hr T x ω ω' hω)
  · exact MeasureTheory.integral_finsetSum _ fun T _ => hi T ω

theorem nbInt : NBInt := by
  intro Q α _ μ s q g b hr hm hb h0 hg
  exact Sys.NB.int μ s q hr hm hb h0 hg

/-! ## step 5: merging along a graph -/

/-- two cubes are connected by the edges of `G`. -/
def NmP.Conn (G : Finset (Q × Q)) : Q → Q → Prop := Relation.ReflTransGen (fun x y => (x, y) ∈ G ∨ (y, x) ∈ G)

theorem NmP.Conn.symm {G : Finset (Q × Q)} {x y : Q} (h : NmP.Conn G x y) : NmP.Conn G y x :=
  have : Std.Symm (fun x y : Q => (x, y) ∈ G ∨ (y, x) ∈ G) := ⟨fun _ _ h => h.symm⟩
  Relation.ReflTransGen.stdSymm.symm _ _ h

/-- a set of edges without an edge at `x` connects `x` to `x` only. -/
theorem NmP.Conn.eq_of_no_edge {G : Finset (Q × Q)} {x : Q} (hG : ∀ e ∈ G, e.1 ≠ x ∧ e.2 ≠ x) {y : Q} (h : NmP.Conn G x y) : y = x := by
  rcases Relation.ReflTransGen.cases_head h with h | ⟨z, h | h, -⟩
  · exact h.symm
  · exact absurd rfl (hG _ h).1
  · exact absurd rfl (hG _ h).2

/-- without one edge at `x` every cube connected to `x` is connected to one of the two ends. -/
theorem NmP.Conn.erase {G : Finset (Q × Q)} {e : Q × Q} {x y z : Q} (he : e = (x, y) ∨ e = (y, x)) (h : NmP.Conn G x z) :
    NmP.Conn (G.erase e) x z ∨ NmP.Conn (G.erase e) y z := by
  induction h with
  | refl => exact Or.inl Relation.ReflTransGen.refl
  | @tail b c _ hbc ih =>
    by_cases h1 : e = (b, c) ∨ e = (c, b)
    · have hc : c = x ∨ c = y := by
        rcases he with rfl | rfl <;> rcases h1 with h1 | h1 <;> simp only [Prod.mk.injEq] at h1 <;> tauto
      rcases hc with rfl | rfl
      · exact Or.inl Relation.ReflTransGen.refl
      · exact Or.inr Relation.ReflTransGen.refl
    · push Not at h1
      have h2 : (b, c) ∈ G.erase e ∨ (c, b) ∈ G.erase e := by
        rcases hbc with h | h
        · exact Or.inl (Finset.mem_erase.2 ⟨h1.1.symm, h⟩)
        · exact Or.inr (Finset.mem_erase.2 ⟨h1.2.symm, h⟩)
      exact ih.imp (fun h => h.tail h2) fun h => h.tail h2

/-- a path from `x` uses only edges that are connected to `x`. -/
theorem NmP.Conn.comp {G : Finset (Q × Q)} {x z : Q} (h : NmP.Conn G x z) : NmP.Conn (G.filter fun e => NmP.Conn G x e.1) x z := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c h1 hbc ih =>
    refine ih.tail ?_
    rcases hbc with h | h
    · exact Or.inl (Finset.mem_filter.2 ⟨h, h1⟩)
    · exact Or.inr (Finset.mem_filter.2 ⟨h, h1.tail (Or.inr h)⟩)

/-- the weight of a union, for all sets of cubes connected to `q₀`. -/
theorem NmP.mergeW_aux (s : Sys Q) (d : Q → Q → ℕ) (A γ : ℝ) (hA : 1 ≤ A) (hγ : 0 ≤ γ) (hd : s.Lip d A γ) (hs : ∀ q q', d q q' = d q' q)
    (T : Q → Finset s.I) : ∀ (n : ℕ) (G : Finset (Q × Q)), G.card ≤ n → ∀ (q₀ : Q) (c : Finset Q), (∀ q ∈ c, NmP.Conn G q₀ q) →
      s.wt q₀ (c.biUnion T) ≤ (∏ e ∈ G, A * Real.exp (γ * (d e.1 e.2 : ℝ))) * ∏ q ∈ c, s.wt q (T q) := by
  have hw : ∀ q T, 0 ≤ s.wt q T := fun q T => zero_le_one.trans (s.one_le q T)
  have hf : ∀ e : Q × Q, 1 ≤ A * Real.exp (γ * (d e.1 e.2 : ℝ)) := fun e =>
    one_le_mul_of_one_le_of_one_le hA (Real.one_le_exp (mul_nonneg hγ (Nat.cast_nonneg _)))
  have hf0 : ∀ e : Q × Q, 0 ≤ A * Real.exp (γ * (d e.1 e.2 : ℝ)) := fun e => zero_le_one.trans (hf e)
  have hP1 : ∀ G : Finset (Q × Q), 1 ≤ ∏ e ∈ G, A * Real.exp (γ * (d e.1 e.2 : ℝ)) := fun G => Finset.one_le_prod₀ fun e _ => hf e
  have hW0 : ∀ c : Finset Q, 0 ≤ ∏ q ∈ c, s.wt q (T q) := fun c => Finset.prod_nonneg fun q _ => hw _ _
  intro n
  induction n with
  | zero =>
    intro G hG q₀ c hc
    have hG0 : G = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 hG)
    subst hG0
    have hc' : ∀ q ∈ c, q = q₀ := fun q hq => (hc q hq).eq_of_no_edge (by simp)
    rcases Finset.subset_singleton_iff.1 (fun q hq => Finset.mem_singleton.2 (hc' q hq) : c ⊆ {q₀}) with rfl | rfl
    · simp [s.wt_empty]
    · simp
  | succ n ih =>
    intro G hG q₀ c hc
    by_cases hG1 : ∀ e ∈ G, e.1 ≠ q₀ ∧ e.2 ≠ q₀
    · have hc' : ∀ q ∈ c, q = q₀ := fun q hq => (hc q hq).eq_of_no_edge hG1
      rcases Finset.subset_singleton_iff.1 (fun q hq => Finset.mem_singleton.2 (hc' q hq) : c ⊆ {q₀}) with rfl | rfl
      · simpa [s.wt_empty] using hP1 G
      · simpa using le_mul_of_one_le_left (hw q₀ (T q₀)) (hP1 G)
    · obtain ⟨e, heG, y, he⟩ : ∃ e ∈ G, ∃ y, e = (q₀, y) ∨ e = (y, q₀) := by
        push Not at hG1
        obtain ⟨e, heG, h⟩ := hG1
        by_cases h1 : e.1 = q₀
        · exact ⟨e, heG, e.2, Or.inl (Prod.ext h1 rfl)⟩
        · exact ⟨e, heG, e.1, Or.inr (Prod.ext rfl (h h1))⟩
      have hde : d e.1 e.2 = d q₀ y := by
        rcases he with rfl | rfl
        · rfl
        · exact hs _ _
      have hcard : (G.erase e).card ≤ n := by rw [Finset.card_erase_of_mem heG]; omega
      have hprod := Finset.mul_prod_erase G (fun e : Q × Q => A * Real.exp (γ * (d e.1 e.2 : ℝ))) heG
      have hsplit : ∀ q ∈ c, NmP.Conn (G.erase e) q₀ q ∨ NmP.Conn (G.erase e) y q := fun q hq => (hc q hq).erase he
      set G' := G.erase e with hG'
      by_cases hy : NmP.Conn G' q₀ y
      · refine (ih G' hcard q₀ c fun q hq => ?_).trans (mul_le_mul_of_nonneg_right ?_ (hW0 c))
        · rcases hsplit q hq with h | h
          · exact h
          · exact hy.trans h
        · rw [← hprod]
          exact le_mul_of_one_le_left (zero_le_one.trans (hP1 G')) (hf e)
      · set c0 := c.filter fun q => NmP.Conn G' q₀ q with hc0
        set c1 := c.filter fun q => ¬ NmP.Conn G' q₀ q with hc1
        set G0 := G'.filter fun e => NmP.Conn G' q₀ e.1 with hG0
        set G1 := G'.filter fun e => NmP.Conn G' y e.1 with hG1
        have i0 := ih G0 ((Finset.card_filter_le _ _).trans hcard) q₀ c0 fun q hq => (Finset.mem_filter.1 hq).2.comp
        have i1 := ih G1 ((Finset.card_filter_le _ _).trans hcard) y c1 fun q hq =>
          ((hsplit q (Finset.mem_filter.1 hq).1).resolve_left (Finset.mem_filter.1 hq).2).comp
        have hdis : Disjoint G0 G1 := Finset.disjoint_left.2 fun e h0 h1 =>
          hy ((Finset.mem_filter.1 h0).2.trans (Finset.mem_filter.1 h1).2.symm)
        have hsub : G0 ∪ G1 ⊆ G' := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        have hG01 : (∏ e ∈ G0, A * Real.exp (γ * (d e.1 e.2 : ℝ))) * ∏ e ∈ G1, A * Real.exp (γ * (d e.1 e.2 : ℝ)) ≤
            ∏ e ∈ G', A * Real.exp (γ * (d e.1 e.2 : ℝ)) := by
          rw [← Finset.prod_union hdis, ← Finset.prod_sdiff hsub]
          exact le_mul_of_one_le_left (zero_le_one.trans (hP1 _)) (hP1 _)
        have hU : c.biUnion T = c0.biUnion T ∪ c1.biUnion T := by
          rw [← Finset.union_biUnion, Finset.filter_union_filter_not_eq]
        have hWc : (∏ q ∈ c0, s.wt q (T q)) * ∏ q ∈ c1, s.wt q (T q) = ∏ q ∈ c, s.wt q (T q) := Finset.prod_filter_mul_prod_filter_not c _ _
        have hy1 : s.wt q₀ (c1.biUnion T) ≤ A * Real.exp (γ * (d e.1 e.2 : ℝ)) *
            ((∏ e ∈ G1, A * Real.exp (γ * (d e.1 e.2 : ℝ))) * ∏ q ∈ c1, s.wt q (T q)) := by
          rw [hde]
          have := hf0 e
          rw [hde] at this
          exact (hd q₀ y _).trans (mul_le_mul_of_nonneg_left i1 this)
        calc s.wt q₀ (c.biUnion T) ≤ s.wt q₀ (c0.biUnion T) * s.wt q₀ (c1.biUnion T) := by rw [hU]; exact s.wt_union _ _ _
          _ ≤ ((∏ e ∈ G0, A * Real.exp (γ * (d e.1 e.2 : ℝ))) * ∏ q ∈ c0, s.wt q (T q)) * (A * Real.exp (γ * (d e.1 e.2 : ℝ)) *
            ((∏ e ∈ G1, A * Real.exp (γ * (d e.1 e.2 : ℝ))) * ∏ q ∈ c1, s.wt q (T q))) :=
              mul_le_mul i0 hy1 (hw _ _) (mul_nonneg (zero_le_one.trans (hP1 _)) (hW0 _))
          _ = (A * Real.exp (γ * (d e.1 e.2 : ℝ)) * ((∏ e ∈ G0, A * Real.exp (γ * (d e.1 e.2 : ℝ))) *
              ∏ e ∈ G1, A * Real.exp (γ * (d e.1 e.2 : ℝ)))) * ((∏ q ∈ c0, s.wt q (T q)) * ∏ q ∈ c1, s.wt q (T q)) := by ring
          _ ≤ (A * Real.exp (γ * (d e.1 e.2 : ℝ)) * ∏ e ∈ G', A * Real.exp (γ * (d e.1 e.2 : ℝ))) * ∏ q ∈ c, s.wt q (T q) := by
              rw [hWc]
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hG01 (hf0 e)) (hW0 c)
          _ = _ := by rw [hprod]

theorem mergeW : MergeW := by
  intro Q s d A γ hA hγ hd hs c G hG T q₀ hq₀
  exact NmP.mergeW_aux s d A γ hA hγ hd hs T G.card G le_rfl q₀ c fun q hq => hG q₀ hq₀ q hq

theorem merge : Merge := by
  intro Q s d A γ hA hγ hd hs c G hG H B hH q₀ hq₀
  have hf0 : ∀ e : Q × Q, 0 ≤ A * Real.exp (γ * (d e.1 e.2 : ℝ)) := fun e => mul_nonneg (zero_le_one.trans hA) (Real.exp_pos _).le
  have hP0 : 0 ≤ ∏ e ∈ G, A * Real.exp (γ * (d e.1 e.2 : ℝ)) := Finset.prod_nonneg fun e _ => hf0 e
  choose! f b h1 h2 h3 h4 using hH
  have key := Sys.NB.sum (s := s) (q := q₀) (Fintype.piFinset fun _ : c => (Finset.univ : Finset (Finset s.I)))
    (F := fun τ ω => ∏ q : c, f q (τ q) ω)
    (B := fun τ => s.wt q₀ (c.biUnion fun q => if h : q ∈ c then τ ⟨q, h⟩ else ∅) * ∏ q : c, b q (τ q)) (by
      intro τ _
      refine Sys.NB.of_reads q₀ _ (Finset.prod_nonneg fun q _ => (h1 q q.2 _).1) (fun ω ω' hω => ?_) (fun ω => ?_)
      · refine Finset.prod_congr rfl fun q _ => (h1 q q.2 (τ q)).2 ω ω' fun i hi => hω i ?_
        refine Finset.mem_biUnion.2 ⟨q, q.2, ?_⟩
        rw [dite_eq_left q.2]; exact hi
      · rw [norm_prod]
        exact Finset.prod_le_prod₀ (fun q _ => norm_nonneg _) fun q _ => h2 q q.2 (τ q) ω)
  refine (key.congr fun ω => ?_).mono ?_
  · have e : ∏ q ∈ c, H q ω = ∏ q : c, ∑ T, f q T ω := by
      rw [← Finset.prod_coe_sort]
      exact Finset.prod_congr rfl fun q _ => h3 q q.2 ω
    rw [e, Finset.prod_univ_sum]
  · calc _ ≤ ∑ τ ∈ Fintype.piFinset fun _ : c => (Finset.univ : Finset (Finset s.I)),
          (∏ e ∈ G, A * Real.exp (γ * (d e.1 e.2 : ℝ))) * ∏ q : c, s.wt q (τ q) * b q (τ q) := by
          refine Finset.sum_le_sum fun τ _ => ?_
          have hm := mergeW s d A γ hA hγ hd hs c G hG (fun q => if h : q ∈ c then τ ⟨q, h⟩ else ∅) q₀ hq₀
          rw [← Finset.prod_coe_sort c] at hm
          have e : ∏ q : c, s.wt q (if h : (q : Q) ∈ c then τ ⟨q, h⟩ else ∅) = ∏ q : c, s.wt q (τ q) :=
            Finset.prod_congr rfl fun q _ => by rw [dite_eq_left q.2]
          rw [e] at hm
          have e2 : ∏ q : c, s.wt q (τ q) * b q (τ q) = (∏ q : c, s.wt q (τ q)) * ∏ q : c, b q (τ q) := Finset.prod_mul_distrib
          rw [e2, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right hm (Finset.prod_nonneg fun q _ => (h1 q q.2 _).1)
      _ = (∏ e ∈ G, A * Real.exp (γ * (d e.1 e.2 : ℝ))) * ∏ q : c, ∑ T, s.wt q T * b q T := by
          rw [← Finset.mul_sum, Finset.prod_univ_sum]
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ hP0
          rw [← Finset.prod_coe_sort c]
          exact Finset.prod_le_prod₀ (fun q _ => Finset.sum_nonneg fun T _ => mul_nonneg (zero_le_one.trans (s.one_le _ T)) (h1 q q.2 T).1)
            fun q _ => h4 q q.2

/-! ## step 6: the ratio of partition functions -/

/-- pairwise compatible polymers. -/
def NmP.Cp {P : Type} (inc : P → P → Prop) (A : Finset P) : Prop := ∀ X ∈ A, ∀ Y ∈ A, X ≠ Y → ¬ inc X Y

theorem NmP.polyZ_eq {P Ω : Type} (inc : P → P → Prop) (z : P → Ω → ℂ) (Λ : Finset P) (ω : Ω) :
    polyZ inc z Λ ω = ∑ A ∈ Λ.powerset, if NmP.Cp inc A then ∏ X ∈ A, z X ω else 0 := by
  rw [← Finset.sum_filter]
  unfold polyZ NmP.Cp
  congr!

theorem NmP.polyZ_empty {P Ω : Type} (inc : P → P → Prop) (z : P → Ω → ℂ) (ω : Ω) : polyZ inc z ∅ ω = 1 := by
  rw [NmP.polyZ_eq]
  simp [NmP.Cp]

/-- one polymer removed. -/
theorem NmP.polyZ_insert {P Ω : Type} (inc : P → P → Prop) (hs : ∀ X Y, inc X Y → inc Y X) (z : P → Ω → ℂ) (R : Finset P) (Y : P) (hY : Y ∉ R)
    (ω : Ω) : polyZ inc z (insert Y R) ω = polyZ inc z R ω + z Y ω * polyZ inc z (R.filter fun X => ¬ inc Y X) ω := by
  rw [NmP.polyZ_eq, NmP.polyZ_eq, NmP.polyZ_eq, Finset.sum_powerset_insert hY, Finset.mul_sum]
  congr 1
  have hsub : (R.filter fun X => ¬ inc Y X).powerset ⊆ R.powerset := Finset.powerset_mono.2 (Finset.filter_subset _ _)
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun A hA => ?_
    have hAR := Finset.mem_powerset.1 hA
    have hYA : Y ∉ A := fun h => hY (Finset.mem_filter.1 (hAR h)).1
    have hc : NmP.Cp inc (insert Y A) ↔ NmP.Cp inc A := by
      constructor
      · intro h X hX X' hX' hne
        exact h X (Finset.mem_insert_of_mem hX) X' (Finset.mem_insert_of_mem hX') hne
      · intro h X hX X' hX' hne
        rcases Finset.mem_insert.1 hX with e1 | h1 <;> rcases Finset.mem_insert.1 hX' with e2 | h2
        · exact absurd (e1.trans e2.symm) hne
        · rw [e1]; exact (Finset.mem_filter.1 (hAR h2)).2
        · rw [e2]; exact fun h3 => (Finset.mem_filter.1 (hAR h1)).2 (hs _ _ h3)
        · exact h X h1 X' h2 hne
    by_cases h : NmP.Cp inc A
    · rw [ite_eq_left (hc.2 h), ite_eq_left h, Finset.prod_insert hYA]
    · rw [ite_eq_right (fun h' => h (hc.1 h')), ite_eq_right h, mul_zero]
  · intro A hA hA'
    rw [ite_eq_right]
    intro h
    refine hA' (Finset.mem_powerset.2 fun X hX => Finset.mem_filter.2 ⟨Finset.mem_powerset.1 hA hX, ?_⟩)
    refine h Y (Finset.mem_insert_self _ _) X (Finset.mem_insert_of_mem hX) fun h1 => hY ?_
    rw [h1]
    exact Finset.mem_powerset.1 hA hX

/-- the product of functions close to 1 is close to 1. -/
theorem Sys.NB.prod_sub_one {s : Sys Q} {q : Q} {ι : Type*} (J : Finset ι) {F : ι → s.Om → ℂ} {B : ι → ℝ}
    (h : ∀ i ∈ J, s.NB q (fun ω => F i ω - 1) (B i - 1)) : s.NB q (fun ω => ∏ i ∈ J, F i ω - 1) (∏ i ∈ J, B i - 1) := by
  induction J using Finset.induction_on with
  | empty => simpa using Sys.NB.const (s := s) q 0
  | insert i J hi ih =>
    have h1 := h i (Finset.mem_insert_self i J)
    have h2 := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    refine ((((h1.mul h2).add h1).add h2).congr fun ω => ?_).mono (le_of_eq ?_)
    · rw [Finset.prod_insert hi]; ring
    · rw [Finset.prod_insert hi]; ring

theorem NmP.inv_le_exp {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1 / 2) : (1 - v)⁻¹ ≤ Real.exp (2 * v) := by
  have h2 : 0 < 1 - v := by linarith
  rw [inv_le_iff_one_le_mul₀ h2]
  have h3 := Real.add_one_le_exp (2 * v)
  nlinarith [mul_nonneg h0 (by linarith : (0 : ℝ) ≤ 1 - 2 * v), mul_le_mul_of_nonneg_right h3 h2.le]

/-- the statement of the ratio bound for one set of polymers. -/
def NmP.Good {P : Type} (s : Sys Q) (inc : P → P → Prop) (z : P → s.Om → ℂ) (c : P → Finset Q) (M : P → ℝ) (a : ℝ) (Λ : Finset P) : Prop :=
  (∀ ω, polyZ inc z Λ ω ≠ 0) ∧ ∀ X, ∀ q₀ ∈ c X,
      s.NB q₀ (fun ω => polyZ inc z (Λ.filter fun Y => ¬ inc X Y) ω / polyZ inc z Λ ω) (M X * Real.exp (a * ((c X).card : ℝ))) ∧
      s.NB q₀ (fun ω => polyZ inc z (Λ.filter fun Y => ¬ inc X Y) ω / polyZ inc z Λ ω - 1) (M X * (Real.exp (a * ((c X).card : ℝ)) - 1))

/-- one step of the telescoping product. -/
theorem NmP.step {P : Type} (s : Sys Q) (inc : P → P → Prop) (hs : ∀ X Y, inc X Y → inc Y X) (z : P → s.Om → ℂ) (c : P → Finset Q) (ρ M : P → ℝ)
    (a : ℝ) (hz : ∀ X, ∀ q ∈ c X, s.NB q (z X) (ρ X)) (R : Finset P) (Y : P) (hY : Y ∉ R) (hR : NmP.Good s inc z c M a R) :
    ∃ u : s.Om → ℂ, (∀ q ∈ c Y, s.NB q u (ρ Y * (M Y * Real.exp (a * ((c Y).card : ℝ))))) ∧
      ∀ ω, polyZ inc z (insert Y R) ω = polyZ inc z R ω * (1 + u ω) := by
  refine ⟨fun ω => z Y ω * (polyZ inc z (R.filter fun X => ¬ inc Y X) ω / polyZ inc z R ω), fun q hq => (hz Y q hq).mul (hR.2 Y q hq).1, fun ω => ?_⟩
  rw [NmP.polyZ_insert inc hs z R Y hY ω]
  have := hR.1 ω
  field_simp

/-- the telescoping product: the polymers of `D` are removed one after the other. -/
theorem NmP.tele {P : Type} (s : Sys Q) (inc : P → P → Prop) (hs : ∀ X Y, inc X Y → inc Y X) (z : P → s.Om → ℂ) (c : P → Finset Q) (ρ M : P → ℝ)
    (a : ℝ) (hz : ∀ X, ∀ q ∈ c X, s.NB q (z X) (ρ X)) (Λ : Finset P) (hΛ : ∀ R, R ⊂ Λ → NmP.Good s inc z c M a R) (D : Finset P) (hD : D ⊆ Λ) :
    ∃ u : P → s.Om → ℂ, (∀ Y ∈ D, ∀ q ∈ c Y, s.NB q (u Y) (ρ Y * (M Y * Real.exp (a * ((c Y).card : ℝ))))) ∧
      ∀ ω, polyZ inc z Λ ω = polyZ inc z (Λ \ D) ω * ∏ Y ∈ D, (1 + u Y ω) := by
  induction D using Finset.induction_on with
  | empty => exact ⟨fun _ _ => 0, by simp, by simp⟩
  | insert Y D hY ih =>
    obtain ⟨u, h1, h2⟩ := ih ((Finset.subset_insert _ _).trans hD)
    have hYL : Y ∈ Λ := hD (Finset.mem_insert_self _ _)
    have hYR : Y ∉ Λ \ insert Y D := fun h => (Finset.mem_sdiff.1 h).2 (Finset.mem_insert_self _ _)
    have e : insert Y (Λ \ insert Y D) = Λ \ D := by
      ext X
      simp only [Finset.mem_insert, Finset.mem_sdiff, not_or]
      constructor
      · rintro (rfl | h)
        · exact ⟨hYL, hY⟩
        · exact ⟨h.1, h.2.2⟩
      · intro h
        by_cases hX : X = Y
        · exact Or.inl hX
        · exact Or.inr ⟨h.1, hX, h.2⟩
    have hss : Λ \ insert Y D ⊂ Λ := (Finset.ssubset_iff_of_subset Finset.sdiff_subset).2 ⟨Y, hYL, hYR⟩
    obtain ⟨w, k1, k2⟩ := NmP.step s inc hs z c ρ M a hz _ Y hYR (hΛ _ hss)
    rw [e] at k2
    refine ⟨fun X => if X = Y then w else u X, fun X hX q hq => ?_, fun ω => ?_⟩
    · by_cases hXY : X = Y
      · subst hXY
        simpa using k1 q hq
      · simpa [hXY] using h1 X ((Finset.mem_insert.1 hX).resolve_left hXY) q hq
    · have e2 : ∏ X ∈ D, (1 + (if X = Y then w else u X) ω) = ∏ X ∈ D, (1 + u X ω) :=
        Finset.prod_congr rfl fun X hX => by rw [ite_eq_right (ne_of_mem_of_not_mem hX hY)]
      rw [Finset.prod_insert hY]
      show _ = _ * ((1 + (if Y = Y then w else u Y) ω) * ∏ X ∈ D, (1 + (if X = Y then w else u X) ω))
      rw [e2, ite_eq_left rfl, h2 ω, k2 ω]
      ring

/-- merging functions close to 1. -/
theorem NmP.merge_sub_one (s : Sys Q) (c : Finset Q) (M : ℝ) (q₀ : Q)
    (hm : ∀ (H : Q → s.Om → ℂ) (B : Q → ℝ), (∀ q ∈ c, s.NB q (H q) (B q)) → s.NB q₀ (fun ω => ∏ q ∈ c, H q ω) (M * ∏ q ∈ c, B q))
    (H : Q → s.Om → ℂ) (B : Q → ℝ) (h : ∀ q ∈ c, s.NB q (fun ω => H q ω - 1) (B q - 1)) :
    s.NB q₀ (fun ω => ∏ q ∈ c, H q ω - 1) (M * (∏ q ∈ c, B q - 1)) := by
  have hS : ∀ S ∈ c.powerset.erase ∅, s.NB q₀ (fun ω => ∏ q ∈ S, (H q ω - 1)) (M * ∏ q ∈ S, (B q - 1)) := by
    intro S hS
    have hSc : S ⊆ c := Finset.mem_powerset.1 (Finset.mem_erase.1 hS).2
    have h1 := hm (fun q ω => if q ∈ S then H q ω - 1 else 1) (fun q => if q ∈ S then B q - 1 else 1) (by
      intro q hq
      by_cases hqS : q ∈ S
      · simpa [hqS] using h q hq
      · simpa [hqS] using Sys.NB.one (s := s) q)
    refine (h1.congr fun ω => ?_).mono (le_of_eq ?_)
    · rw [Finset.prod_ite_mem, Finset.inter_eq_right.2 hSc]
    · rw [Finset.prod_ite_mem, Finset.inter_eq_right.2 hSc]
  have key := Sys.NB.sum (c.powerset.erase ∅) hS
  have hmem : ∅ ∈ c.powerset := Finset.empty_mem_powerset c
  refine (key.congr fun ω => ?_).mono (le_of_eq ?_)
  · have e := Finset.prod_one_add (f := fun q => H q ω - 1) c
    simp only [add_sub_cancel] at e
    rw [e, ← Finset.add_sum_erase _ _ hmem, Finset.prod_empty, add_sub_cancel_left]
  · have e := Finset.prod_one_add (f := fun q => B q - 1) c
    simp only [add_sub_cancel] at e
    rw [← Finset.mul_sum, e, ← Finset.add_sum_erase _ _ hmem, Finset.prod_empty, add_sub_cancel_left]

theorem ratioBound : RatioBound := by
  intro Q P _ s inc z c nr ρ M t a hrefl hs hρ hM ht ha hz hnr hmove hm hhalf hKP
  suffices h : ∀ (n : ℕ) (Λ : Finset P), Λ.card = n → NmP.Good s inc z c M a Λ from fun Λ => h _ Λ rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro Λ hn
  have hΛ : ∀ R, R ⊂ Λ → NmP.Good s inc z c M a R := fun R hR => ih R.card (hn ▸ Finset.card_lt_card hR) R rfl
  set v : P → ℝ := fun Y => t * ρ Y * M Y * Real.exp (a * ((c Y).card : ℝ)) with hv
  have hw0 : ∀ Y, 0 ≤ ρ Y * (M Y * Real.exp (a * ((c Y).card : ℝ))) := fun Y =>
    mul_nonneg (hρ Y) (mul_nonneg (zero_le_one.trans (hM Y)) (Real.exp_pos _).le)
  have hvw : ∀ Y, t * (ρ Y * (M Y * Real.exp (a * ((c Y).card : ℝ)))) = v Y := fun Y => by simp only [hv]; ring
  have hv0 : ∀ Y, 0 ≤ v Y := fun Y => by rw [← hvw]; exact mul_nonneg (zero_le_one.trans ht) (hw0 Y)
  have hv1 : ∀ Y, v Y ≤ 1 / 2 := hhalf
  -- no partition function vanishes
  have hne : ∀ ω, polyZ inc z Λ ω ≠ 0 := by
    intro ω
    rcases Λ.eq_empty_or_nonempty with rfl | ⟨Y, hY⟩
    · rw [NmP.polyZ_empty]; exact one_ne_zero
    · obtain ⟨u, h1, h2⟩ := NmP.step s inc hs z c ρ M a hz _ Y (Finset.notMem_erase Y Λ) (hΛ _ (Finset.erase_ssubset hY))
      rw [Finset.insert_erase hY] at h2
      rw [h2 ω]
      refine mul_ne_zero ((hΛ _ (Finset.erase_ssubset hY)).1 ω) ?_
      obtain ⟨q, hq, -⟩ := hnr Y Y (hrefl Y)
      have h3 := (h1 q hq).neg.one_sub_ne_zero (B := ρ Y * (M Y * Real.exp (a * ((c Y).card : ℝ)))) (by
        have := le_mul_of_one_le_left (hw0 Y) ht
        have h4 := hv1 Y
        rw [← hvw] at h4
        linarith) ω
      simpa using h3
  refine ⟨hne, fun X q₀ hq₀ => ?_⟩
  -- the polymers that are incompatible with `X` are removed
  set D := Λ.filter fun Y => inc X Y with hD
  have hDΛ : Λ \ D = Λ.filter fun Y => ¬ inc X Y := (Finset.filter_not _ _).symm
  obtain ⟨u, h1, h2⟩ := NmP.tele s inc hs z c ρ M a hz Λ hΛ D (Finset.filter_subset _ _)
  rw [hDΛ] at h2
  have : Nonempty Q := ⟨q₀⟩
  choose! qf hqf1 hqf2 using fun Y (hY : Y ∈ D) => hnr X Y (Finset.mem_filter.1 hY).2
  have hu : ∀ Y ∈ D, s.NB (qf Y) (u Y) (v Y) := by
    intro Y hY
    obtain ⟨q', hq', hmv⟩ := hmove (qf Y) Y (hqf2 Y hY)
    rw [← hvw]
    exact hmv _ _ (h1 Y hY q' hq')
  have hlt : ∀ Y, v Y < 1 := fun Y => (hv1 Y).trans_lt (by norm_num)
  have hG : ∀ Y ∈ D, s.NB (qf Y) (fun ω => (1 + u Y ω)⁻¹) (1 - v Y)⁻¹ := fun Y hY =>
    ((hu Y hY).neg.inv (hlt Y)).congr fun ω => by rw [sub_neg_eq_add]
  have hG1 : ∀ Y ∈ D, s.NB (qf Y) (fun ω => (1 + u Y ω)⁻¹ - 1) ((1 - v Y)⁻¹ - 1) := fun Y hY =>
    ((hu Y hY).neg.inv_sub_one (hlt Y)).congr fun ω => by rw [sub_neg_eq_add]
  have hratio : ∀ ω, polyZ inc z (Λ.filter fun Y => ¬ inc X Y) ω / polyZ inc z Λ ω =
      ∏ q ∈ c X, ∏ Y ∈ D.filter fun Y => qf Y = q, (1 + u Y ω)⁻¹ := by
    intro ω
    rw [Finset.prod_fiberwise_of_maps_to hqf1, Finset.prod_inv_distrib]
    have h3 := hne ω
    rw [h2 ω] at h3 ⊢
    have h4 := left_ne_zero_of_mul h3
    have h5 := right_ne_zero_of_mul h3
    field_simp
  have hE : ∀ q, ∏ Y ∈ D.filter (fun Y => qf Y = q), (1 - v Y)⁻¹ ≤ Real.exp a := by
    intro q
    calc _ ≤ ∏ Y ∈ D.filter (fun Y => qf Y = q), Real.exp (2 * v Y) :=
          Finset.prod_le_prod₀ (fun Y _ => inv_nonneg.2 (by linarith [hlt Y])) fun Y _ => NmP.inv_le_exp (hv0 Y) (hv1 Y)
      _ = Real.exp (2 * ∑ Y ∈ D.filter (fun Y => qf Y = q), v Y) := by rw [← Real.exp_sum, Finset.mul_sum]
      _ ≤ Real.exp (2 * ∑ Y ∈ univ.filter (nr q), v Y) := by
          refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (fun Y hY => ?_) fun Y _ _ => hv0 Y) (by norm_num))
          have hY' := Finset.mem_filter.1 hY
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hY'.2 ▸ hqf2 Y hY'.1⟩
      _ ≤ Real.exp a := Real.exp_le_exp.2 (hKP q)
  have hH : ∀ q ∈ c X, s.NB q (fun ω => ∏ Y ∈ D.filter fun Y => qf Y = q, (1 + u Y ω)⁻¹) (Real.exp a) := fun q _ =>
    (Sys.NB.prod _ fun Y hY => (Finset.mem_filter.1 hY).2 ▸ hG Y (Finset.mem_filter.1 hY).1).mono (hE q)
  have hH1 : ∀ q ∈ c X, s.NB q (fun ω => ∏ Y ∈ D.filter fun Y => qf Y = q, (1 + u Y ω)⁻¹ - 1) (Real.exp a - 1) := fun q _ =>
    (Sys.NB.prod_sub_one _ fun Y hY => (Finset.mem_filter.1 hY).2 ▸ hG1 Y (Finset.mem_filter.1 hY).1).mono (sub_le_sub_right (hE q) 1)
  have hpow : ∏ _q ∈ c X, Real.exp a = Real.exp (a * ((c X).card : ℝ)) := by
    rw [Finset.prod_const, ← Real.exp_nat_mul, mul_comm]
  constructor
  · have h3 := hm X (fun q ω => ∏ Y ∈ D.filter fun Y => qf Y = q, (1 + u Y ω)⁻¹) (fun _ => Real.exp a) hH q₀ hq₀
    rw [hpow] at h3
    exact h3.congr hratio
  · have h3 := NmP.merge_sub_one s (c X) (M X) q₀ (fun H B hHB => hm X H B hHB q₀ hq₀)
      (fun q ω => ∏ Y ∈ D.filter fun Y => qf Y = q, (1 + u Y ω)⁻¹) (fun _ => Real.exp a) hH1
    rw [hpow] at h3
    exact h3.congr fun ω => by rw [hratio]

end

end PaperLean

#print axioms PaperLean.nbCalc
#print axioms PaperLean.nbMove
#print axioms PaperLean.nbInt
#print axioms PaperLean.mergeW
#print axioms PaperLean.merge
#print axioms PaperLean.ratioBound
