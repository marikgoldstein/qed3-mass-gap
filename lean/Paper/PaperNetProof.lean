import PaperNety
import PaperPolyProof
import PaperToolProof

/-!
# Proofs of `NetLow`, `ProdNB`, `NetSum`, `TaylorNB`, `SchwarzNB`, `BoxSwitch`, `Interp`

The statements are those of the module `PaperNety`.
* paths in networks (`dist_le`), alternating sums (`alt_zero`), products of systems (`fst_NB`, `snd_NB`, `fix_NB`, `mixed`).
* `Tour`: closed walks through the places of a set of parameters. `tour_exists`: a network is walked with at most twice its length. `V`: the sum over all tours,
  one parameter after the other; `V_geom`: its geometric bound.
* `multi_reads`, `multi_lip`: the interpolation reads what the data read, and moves with the point. `Mx_unit`: mixed differences over the unit cube, cell by cell.
* `avL`: averages over circles, one variable after the other; `cauchyL`: the Cauchy formula; `cf`: the Taylor coefficients, `cf_alt`: they see mixed differences only.
  The Schwarz lemma follows from the Taylor coefficients by summation over the exponents.
-/

set_option autoImplicit false

open Finset MeasureTheory
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

/-! ## paths in networks -/

/-- a path costs at most the whole network. -/
theorem NeP.dist_le {Q : Type} [Fintype Q] {d : Q → Q → ℕ} (hQ : Cubes Q d) : ∀ (n : ℕ) (G : Finset (Q × Q)), G.card ≤ n → ∀ q z : Q, NmP.Conn G q z →
    d q z ≤ ∑ e ∈ G, d e.1 e.2 := by
  intro n
  induction n with
  | zero =>
    intro G hG q z h
    have hG0 : G = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 hG)
    subst hG0
    rw [h.eq_of_no_edge (by simp), hQ.self]
    exact Nat.zero_le _
  | succ n ih =>
    intro G hG q z h
    by_cases hG1 : ∀ e ∈ G, e.1 ≠ q ∧ e.2 ≠ q
    · rw [h.eq_of_no_edge hG1, hQ.self]
      exact Nat.zero_le _
    · obtain ⟨e, heG, y, he⟩ : ∃ e ∈ G, ∃ y, e = (q, y) ∨ e = (y, q) := by
        push Not at hG1
        obtain ⟨e, heG, h⟩ := hG1
        by_cases h1 : e.1 = q
        · exact ⟨e, heG, e.2, Or.inl (Prod.ext h1 rfl)⟩
        · exact ⟨e, heG, e.1, Or.inr (Prod.ext rfl (h h1))⟩
      have hde : d e.1 e.2 = d q y := by
        rcases he with rfl | rfl
        · rfl
        · exact hQ.symm _ _
      have hcard : (G.erase e).card ≤ n := by rw [Finset.card_erase_of_mem heG]; omega
      have hsum := Finset.add_sum_erase G (fun e : Q × Q => d e.1 e.2) heG

      rcases h.erase he with h1 | h1
      · have := ih _ hcard q z h1
        omega
      · have h2 := ih _ hcard y z h1
        have h3 := hQ.tri q y z
        omega

theorem netLow : NetLow := by
  intro Q I _ d pl hQ hne q T i hi
  obtain ⟨G, h1, h2⟩ := netp_spec (d := d) hne q T
  obtain ⟨z, hz, h⟩ := h2 i hi
  exact ⟨z, hz, h1 ▸ NeP.dist_le hQ _ G le_rfl q z h⟩

/-! ## alternating sums -/

/-- an alternating sum over the subsets of `T` of a function that does not see `i ∈ T` is zero. -/
theorem NeP.alt_zero {L : Type} (T : Finset L) (g : Finset L → ℂ) (i : L) (hi : i ∈ T) (hg : ∀ S ⊆ T, i ∉ S → g (insert i S) = g S) :
    ∑ S ∈ T.powerset, (-1 : ℂ) ^ (T.card - S.card) * g S = 0 := by
  obtain ⟨R, hiR, rfl⟩ : ∃ R : Finset L, i ∉ R ∧ insert i R = T := ⟨T.erase i, Finset.notMem_erase i T, Finset.insert_erase hi⟩
  rw [Finset.sum_powerset_insert hiR, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun S hS => ?_
  have hSR := Finset.mem_powerset.1 hS
  have hiS : i ∉ S := fun h => hiR (hSR h)
  have hc := Finset.card_le_card hSR
  rw [Finset.card_insert_of_notMem hiR, Finset.card_insert_of_notMem hiS, hg S (hSR.trans (Finset.subset_insert _ _)) hiS]
  have e1 : R.card + 1 - S.card = (R.card - S.card) + 1 := by omega
  have e2 : R.card + 1 - (S.card + 1) = R.card - S.card := by omega
  rw [e1, e2, pow_succ]
  ring

theorem NeP.alt_norm {L : Type} (T : Finset L) (g : Finset L → ℂ) (b : ℝ) (hg : ∀ S ⊆ T, ‖g S‖ ≤ b) :
    ‖∑ S ∈ T.powerset, (-1 : ℂ) ^ (T.card - S.card) * g S‖ ≤ 2 ^ T.card * b := by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => b) fun S hS => ?_).trans (le_of_eq ?_))
  · rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    exact hg S (Finset.mem_powerset.1 hS)
  · rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul]
    push_cast; ring

/-! ## products of systems -/

section prod

variable {Q : Type} {s s' : Sys Q}

/-- the parameters of the first factor, in the product. -/
def NeP.inL (s s' : Sys Q) (T : Finset s.I) : Finset (s.prod s').I := T.map ⟨Sum.inl, Sum.inl_injective⟩
def NeP.inR (s s' : Sys Q) (T : Finset s'.I) : Finset (s.prod s').I := T.map ⟨Sum.inr, Sum.inr_injective⟩

theorem NeP.mem_lft {I I' : Type} [Fintype I] {T : Finset (I ⊕ I')} {i : I} : i ∈ lft T ↔ Sum.inl i ∈ T := by simp [lft]
theorem NeP.mem_rgt {I I' : Type} [Fintype I'] {T : Finset (I ⊕ I')} {i : I'} : i ∈ rgt T ↔ Sum.inr i ∈ T := by simp [rgt]

theorem NeP.lft_mapL {I I' : Type} [Fintype I] (T : Finset I) : lft (T.map ⟨Sum.inl, Sum.inl_injective⟩ : Finset (I ⊕ I')) = T := by
  ext i; simp [NeP.mem_lft]
theorem NeP.rgt_mapL {I I' : Type} [Fintype I'] (T : Finset I) : rgt (T.map ⟨Sum.inl, Sum.inl_injective⟩ : Finset (I ⊕ I')) = ∅ := by
  ext i; simp [NeP.mem_rgt]
theorem NeP.lft_mapR {I I' : Type} [Fintype I] (T : Finset I') : lft (T.map ⟨Sum.inr, Sum.inr_injective⟩ : Finset (I ⊕ I')) = ∅ := by
  ext i; simp [NeP.mem_lft]
theorem NeP.rgt_mapR {I I' : Type} [Fintype I'] (T : Finset I') : rgt (T.map ⟨Sum.inr, Sum.inr_injective⟩ : Finset (I ⊕ I')) = T := by
  ext i; simp [NeP.mem_rgt]

theorem NeP.wt_inL (q : Q) (T : Finset s.I) : (s.prod s').wt q (NeP.inL s s' T) = s.wt q T := by
  show s.wt q (lft (NeP.inL s s' T)) * s'.wt q (rgt (NeP.inL s s' T)) = _
  have h1 : lft (NeP.inL s s' T) = T := NeP.lft_mapL T
  have h2 : rgt (NeP.inL s s' T) = ∅ := NeP.rgt_mapL T
  rw [h1, h2, s'.wt_empty, mul_one]

theorem NeP.wt_inR (q : Q) (T : Finset s'.I) : (s.prod s').wt q (NeP.inR s s' T) = s'.wt q T := by
  show s.wt q (lft (NeP.inR s s' T)) * s'.wt q (rgt (NeP.inR s s' T)) = _
  have h1 : lft (NeP.inR s s' T) = ∅ := NeP.lft_mapR T
  have h2 : rgt (NeP.inR s s' T) = T := NeP.rgt_mapR T
  rw [h1, h2, s.wt_empty, one_mul]

theorem NeP.fst_NB {q : Q} {F : s.Om → ℂ} {B : ℝ} (h : s.NB q F B) : (s.prod s').NB q (fun ω => F (fstO ω)) B := by
  obtain ⟨f, b, h1, h2, h3, h4⟩ := h
  have key := Sys.NB.sum (s := s.prod s') (q := q) (Finset.univ : Finset (Finset s.I)) (F := fun T ω => f T (fstO ω))
    (B := fun T => (s.prod s').wt q (NeP.inL s s' T) * b T) fun T _ =>
      Sys.NB.of_reads q (NeP.inL s s' T) (h1 T).1 (fun ω ω' hω => (h1 T).2 _ _ fun i hi => hω (Sum.inl i) (Finset.mem_map_of_mem _ hi)) fun ω => h2 T _
  refine (key.congr fun ω => h3 _).mono ((le_of_eq ?_).trans h4)
  exact Finset.sum_congr rfl fun T _ => by rw [NeP.wt_inL]

theorem NeP.snd_NB {q : Q} {F : s'.Om → ℂ} {B : ℝ} (h : s'.NB q F B) : (s.prod s').NB q (fun ω => F (sndO ω)) B := by
  obtain ⟨f, b, h1, h2, h3, h4⟩ := h
  have key := Sys.NB.sum (s := s.prod s') (q := q) (Finset.univ : Finset (Finset s'.I)) (F := fun T ω => f T (sndO ω))
    (B := fun T => (s.prod s').wt q (NeP.inR s s' T) * b T) fun T _ =>
      Sys.NB.of_reads q (NeP.inR s s' T) (h1 T).1 (fun ω ω' hω => (h1 T).2 _ _ fun i hi => hω (Sum.inr i) (Finset.mem_map_of_mem _ hi)) fun ω => h2 T _
  refine (key.congr fun ω => h3 _).mono ((le_of_eq ?_).trans h4)
  exact Finset.sum_congr rfl fun T _ => by rw [NeP.wt_inR]

/-- mixed differences in the second factor. -/
theorem NeP.mixed {q : Q} {F : (s.prod s').Om → ℂ} {B : ℝ} (h : (s.prod s').NB q F B) (S : Finset s'.I) (g : Finset s'.I → s'.Om)
    (hg : ∀ T : Finset s'.I, ¬ S ⊆ T → ∃ i ∈ S, ∀ S' ⊆ S, i ∉ S' → ∀ j ∈ T, g (insert i S') j = g S' j) :
    s.NB q (fun ω => ∑ S' ∈ S.powerset, (-1 : ℂ) ^ (S.card - S'.card) * F (pairO ω (g S'))) (2 ^ S.card * B / s'.wt q S) := by
  obtain ⟨f, b, h1, h2, h3, h4⟩ := h
  have hw : ∀ T, 0 ≤ s.wt q T := fun T => zero_le_one.trans (s.one_le q T)
  have hw' : 0 < s'.wt q S := zero_lt_one.trans_le (s'.one_le q S)
  have hwT : ∀ T, (s.prod s').wt q T = s.wt q (lft T) * s'.wt q (rgt T) := fun T => rfl
  have key := Sys.NB.sum (s := s) (q := q) (Finset.univ : Finset (Finset (s.prod s').I))
    (F := fun T ω => ∑ S' ∈ S.powerset, (-1 : ℂ) ^ (S.card - S'.card) * f T (pairO ω (g S')))
    (B := fun T => 2 ^ S.card * ((s.prod s').wt q T * b T) / s'.wt q S) (by
      intro T _
      by_cases hST : S ⊆ rgt T
      · refine (Sys.NB.of_reads (s := s) q (lft T) (M := 2 ^ S.card * b T) (mul_nonneg (by positivity) (h1 T).1) (fun ω ω' hω => ?_) fun ω => ?_).mono ?_
        · refine Finset.sum_congr rfl fun S' _ => ?_
          congr 1
          refine (h1 T).2 _ _ fun i hi => ?_
          rcases i with i | i
          · exact hω i (NeP.mem_lft.2 hi)
          · rfl
        · exact NeP.alt_norm S (fun S' => f T (pairO ω (g S'))) (b T) fun S' _ => h2 T _
        · rw [le_div_iff₀ hw', hwT]
          have h5 := s'.wt_mono q S (rgt T) hST
          have h6 : 0 ≤ s.wt q (lft T) * (2 ^ S.card * b T) := mul_nonneg (hw _) (mul_nonneg (by positivity) (h1 T).1)
          calc _ ≤ s.wt q (lft T) * (2 ^ S.card * b T) * s'.wt q (rgt T) := mul_le_mul_of_nonneg_left h5 h6
            _ = _ := by ring
      · have h0 : ∀ ω : s.Om, ∑ S' ∈ S.powerset, (-1 : ℂ) ^ (S.card - S'.card) * f T (pairO ω (g S')) = 0 := by
          intro ω
          obtain ⟨i, hi, hgi⟩ := hg (rgt T) hST
          refine NeP.alt_zero S (fun S' => f T (pairO ω (g S'))) i hi fun S' hS' hiS' => (h1 T).2 _ _ fun j hj => ?_
          rcases j with j | j
          · rfl
          · exact hgi S' hS' hiS' j (NeP.mem_rgt.2 hj)
        refine ((Sys.NB.const (s := s) q 0).congr h0).mono ?_
        rw [norm_zero]
        exact div_nonneg (mul_nonneg (by positivity) (mul_nonneg (zero_le_one.trans ((s.prod s').one_le q T)) (h1 T).1)) hw'.le)
  refine (key.congr fun ω => ?_).mono ?_
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun S' _ => ?_
    rw [h3, Finset.mul_sum]
  · rw [← Finset.sum_div, ← Finset.mul_sum]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h4 (by positivity)) hw'.le

theorem NeP.fix_NB {q : Q} {F : (s.prod s').Om → ℂ} {B : ℝ} (h : (s.prod s').NB q F B) (ω' : s'.Om) : s.NB q (fun ω => F (pairO ω ω')) B := by
  refine ((NeP.mixed h ∅ (fun _ => ω') fun T hT => absurd (Finset.empty_subset T) hT).congr fun ω => ?_).mono (le_of_eq ?_)
  · simp
  · simp [s'.wt_empty]

end prod

theorem prodNB : ProdNB := by
  intro Q s s' q
  refine ⟨fun F B h => NeP.fst_NB h, fun F B h => NeP.snd_NB h, fun F B ω' h => NeP.fix_NB h ω', fun d A A' g g' hA hA' h h' q q' T => ?_, fun F B h S α β => ?_⟩
  · have h1 := h q q' (lft T)
    have h2 := h' q q' (rgt T)
    show s.wt q (lft T) * s'.wt q (rgt T) ≤ A * A' * Real.exp ((g + g') * (d q q' : ℝ)) * (s.wt q' (lft T) * s'.wt q' (rgt T))
    refine (mul_le_mul h1 h2 (zero_le_one.trans (s'.one_le q _)) (mul_nonneg (mul_nonneg hA (Real.exp_pos _).le) (zero_le_one.trans (s.one_le q' _)))).trans (le_of_eq ?_)
    rw [add_mul, Real.exp_add]; ring
  · refine NeP.mixed h S _ fun T hT => ?_
    obtain ⟨i, hiS, hiT⟩ := Finset.not_subset.1 hT
    refine ⟨i, hiS, fun S' _ _ j hj => ?_⟩
    have hji : j ≠ i := fun h => hiT (h ▸ hj)
    simp [Finset.mem_insert, hji]

/-! ## tours -/

/-- a tour from `q` through one place of every parameter in `S`, then to `y`, of length at most `L`. -/
inductive NeP.Tour {Q I : Type} (d : Q → Q → ℕ) (pl : I → Finset Q) : Q → Finset I → ℕ → Q → Prop
  | nil {q y : Q} {L : ℕ} : d q y ≤ L → NeP.Tour d pl q ∅ L y
  | cons {q z y : Q} {i : I} {S : Finset I} {L L' : ℕ} : i ∉ S → z ∈ pl i → NeP.Tour d pl z S L y → d q z + L ≤ L' → NeP.Tour d pl q (insert i S) L' y

section tour

variable {Q I : Type} [Fintype Q] {d : Q → Q → ℕ} {pl : I → Finset Q}

omit [Fintype Q] in
theorem NeP.Tour.mono {q y : Q} {S : Finset I} {L L' : ℕ} (h : NeP.Tour d pl q S L y) (hL : L ≤ L') : NeP.Tour d pl q S L' y := by
  cases h with
  | nil h => exact .nil (h.trans hL)
  | cons h1 h2 h3 h4 => exact .cons h1 h2 h3 (h4.trans hL)

theorem NeP.Tour.shift (hQ : Cubes Q d) {q y : Q} {S : Finset I} {L : ℕ} (h : NeP.Tour d pl q S L y) (q' : Q) : NeP.Tour d pl q' S (d q' q + L) y := by
  cases h with
  | nil h => exact .nil ((hQ.tri q' q y).trans (Nat.add_le_add_left h _))
  | @cons _ z _ _ _ _ _ h1 h2 h3 h4 =>
    refine .cons h1 h2 h3 ?_
    have := hQ.tri q' q z
    omega

theorem NeP.Tour.shiftEnd (hQ : Cubes Q d) {q y : Q} {S : Finset I} {L : ℕ} (h : NeP.Tour d pl q S L y) (y' : Q) : NeP.Tour d pl q S (L + d y y') y' := by
  induction h with
  | @nil q y L h =>
    refine .nil ?_
    have := hQ.tri q y y'
    omega
  | cons h1 h2 _ h4 ih => exact .cons h1 h2 ih (by omega)

theorem NeP.Tour.concat (hQ : Cubes Q d) {q y y' : Q} {S S' : Finset I} {L L' : ℕ} (h : NeP.Tour d pl q S L y) (h' : NeP.Tour d pl y S' L' y') (hS : Disjoint S S') :
    NeP.Tour d pl q (S ∪ S') (L + L') y' := by
  induction h with
  | @nil q y L h =>
    rw [Finset.empty_union]
    exact (h'.shift hQ q).mono (by omega)
  | @cons q z y i S L L1 h1 h2 _ h4 ih =>
    rw [Finset.disjoint_insert_left] at hS
    rw [Finset.insert_union]
    exact .cons (by rw [Finset.mem_union, not_or]; exact ⟨h1, hS.1⟩) h2 (ih h' hS.2) (by omega)

theorem NeP.Tour.stay (hQ : Cubes Q d) (q : Q) (S : Finset I) (h : ∀ i ∈ S, q ∈ pl i) : NeP.Tour d pl q S 0 q := by
  induction S using Finset.induction_on with
  | empty => exact .nil (hQ.self q).le
  | insert i S hi ih =>
    exact .cons hi (h i (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj)) (by rw [hQ.self])

/-- a network can be walked through and back with at most twice its length. -/
theorem NeP.tour_exists (hQ : Cubes Q d) : ∀ (n : ℕ) (G : Finset (Q × Q)), G.card ≤ n → ∀ (q : Q) (S : Finset I), (∀ i ∈ S, ∃ z ∈ pl i, NmP.Conn G q z) →
    NeP.Tour d pl q S (2 * ∑ e ∈ G, d e.1 e.2) q := by
  intro n
  induction n with
  | zero =>
    intro G hG q S hS
    have hG0 : G = ∅ := Finset.card_eq_zero.1 (Nat.le_zero.1 hG)
    subst hG0
    refine (NeP.Tour.stay hQ q S fun i hi => ?_).mono (Nat.zero_le _)
    obtain ⟨z, hz, h⟩ := hS i hi
    rwa [← h.eq_of_no_edge (by simp)]
  | succ n ih =>
    intro G hG q S hS
    by_cases hG1 : ∀ e ∈ G, e.1 ≠ q ∧ e.2 ≠ q
    · refine (NeP.Tour.stay hQ q S fun i hi => ?_).mono (Nat.zero_le _)
      obtain ⟨z, hz, h⟩ := hS i hi
      rwa [← h.eq_of_no_edge hG1]
    · obtain ⟨e, heG, y, he⟩ : ∃ e ∈ G, ∃ y, e = (q, y) ∨ e = (y, q) := by
        push Not at hG1
        obtain ⟨e, heG, h⟩ := hG1
        by_cases h1 : e.1 = q
        · exact ⟨e, heG, e.2, Or.inl (Prod.ext h1 rfl)⟩
        · exact ⟨e, heG, e.1, Or.inr (Prod.ext rfl (h h1))⟩
      have hde : d e.1 e.2 = d q y := by
        rcases he with rfl | rfl
        · rfl
        · exact hQ.symm _ _
      have hcard : (G.erase e).card ≤ n := by rw [Finset.card_erase_of_mem heG]; omega
      have hsum := Finset.add_sum_erase G (fun e : Q × Q => d e.1 e.2) heG
      set G' := G.erase e with hG'
      by_cases hy : NmP.Conn G' q y
      · refine (ih G' hcard q S fun i hi => ?_).mono (by omega)
        obtain ⟨z, hz, h⟩ := hS i hi
        rcases h.erase he with h1 | h1
        · exact ⟨z, hz, h1⟩
        · exact ⟨z, hz, hy.trans h1⟩
      · set S0 := S.filter fun i => ∃ z ∈ pl i, NmP.Conn G' q z with hS0
        set S1 := S.filter fun i => ¬ ∃ z ∈ pl i, NmP.Conn G' q z with hS1
        set G0 := G'.filter fun e => NmP.Conn G' q e.1 with hG0
        set G1 := G'.filter fun e => NmP.Conn G' y e.1 with hG1
        have i0 := ih G0 ((Finset.card_filter_le _ _).trans hcard) q S0 fun i hi => by
          obtain ⟨z, hz, h⟩ := (Finset.mem_filter.1 hi).2
          exact ⟨z, hz, h.comp⟩
        have i1 := ih G1 ((Finset.card_filter_le _ _).trans hcard) y S1 fun i hi => by
          obtain ⟨hi1, hi2⟩ := Finset.mem_filter.1 hi
          obtain ⟨z, hz, h⟩ := hS i hi1
          exact ⟨z, hz, ((h.erase he).resolve_left fun h => hi2 ⟨z, hz, h⟩).comp⟩
        have hdis : Disjoint G0 G1 := Finset.disjoint_left.2 fun e h0 h1 =>
          hy ((Finset.mem_filter.1 h0).2.trans (Finset.mem_filter.1 h1).2.symm)
        have hsub : G0 ∪ G1 ⊆ G' := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        have hG01 : ∑ e ∈ G0, d e.1 e.2 + ∑ e ∈ G1, d e.1 e.2 ≤ ∑ e ∈ G', d e.1 e.2 := by
          rw [← Finset.sum_union hdis]
          exact Finset.sum_le_sum_of_subset hsub
        have h2 := i0.concat hQ ((i1.shift hQ q).shiftEnd hQ q) (Finset.disjoint_filter_filter_not S S _)
        rw [Finset.filter_union_filter_not_eq] at h2
        refine h2.mono ?_
        have := hQ.symm y q
        omega

omit [Fintype Q] in
/-- cut a tour at the place of `i`. -/
theorem NeP.Tour.split {q y : Q} {S : Finset I} {L : ℕ} (h : NeP.Tour d pl q S L y) (i : I) (hi : i ∈ S) :
    ∃ (S₁ S₂ : Finset I) (z : Q) (L₁ L₂ : ℕ), z ∈ pl i ∧ i ∉ S₁ ∧ i ∉ S₂ ∧ Disjoint S₁ S₂ ∧ S = insert i (S₁ ∪ S₂) ∧ NeP.Tour d pl q S₁ L₁ z ∧ NeP.Tour d pl z S₂ L₂ y ∧ L₁ + L₂ ≤ L := by
  induction h with
  | nil h => exact absurd hi (Finset.notMem_empty i)
  | @cons q z y j S L L1 h1 h2 h3 h4 ih =>
    by_cases hij : i = j
    · subst hij
      exact ⟨∅, S, z, d q z, L, h2, Finset.notMem_empty _, h1, Finset.disjoint_empty_left _, by rw [Finset.empty_union], .nil le_rfl, h3, h4⟩
    · obtain ⟨S₁, S₂, z', L₁, L₂, k1, k2, k3, k4, k5, k6, k7, k8⟩ := ih ((Finset.mem_insert.1 hi).resolve_left hij)
      subst k5
      simp only [Finset.mem_insert, Finset.mem_union, not_or] at h1
      refine ⟨insert j S₁, S₂, z', d q z + L₁, L₂, k1, ?_, k3, ?_, ?_, .cons h1.2.1 h2 k6 le_rfl, k7, by omega⟩
      · rw [Finset.mem_insert, not_or]; exact ⟨hij, k2⟩
      · rw [Finset.disjoint_insert_left]; exact ⟨h1.2.2, k4⟩
      · rw [Finset.insert_union, Finset.insert_comm]

theorem NeP.netp_tour (hQ : Cubes Q d) (hne : ∀ i, (pl i).Nonempty) (q : Q) (S : Finset I) : NeP.Tour d pl q S (2 * netp d pl q S) q := by
  obtain ⟨G, h1, h2⟩ := netp_spec (d := d) hne q S
  rw [← h1]
  exact NeP.tour_exists hQ _ G le_rfl q S h2

end tour

/-! ## the sum over the tours -/

section sums

variable {Q I : Type} {d : Q → Q → ℕ} {pl : I → Finset Q}

/-- the sum over all tours through the parameters of `S` with the end factor `φ`. -/
def NeP.V (d : Q → Q → ℕ) (pl : I → Finset Q) (t : ℝ) (φ : Q → ℝ) : ℕ → Q → Finset I → ℝ
  | 0, q, _ => φ q
  | n + 1, q, S => ∑ i ∈ S, ∑ z ∈ pl i, Real.exp (-t * (d q z : ℝ)) * NeP.V d pl t φ n z (S.erase i)

theorem NeP.V_nonneg (t : ℝ) {φ : Q → ℝ} (hφ : ∀ q, 0 ≤ φ q) (n : ℕ) : ∀ (q : Q) (S : Finset I), 0 ≤ NeP.V d pl t φ n q S := by
  induction n with
  | zero => intro q S; exact hφ q
  | succ n ih => intro q S; exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun z _ => mul_nonneg (Real.exp_pos _).le (ih _ _)

theorem NeP.V_sum {ι : Type} (J : Finset ι) (t : ℝ) (φ : ι → Q → ℝ) (n : ℕ) : ∀ (q : Q) (S : Finset I), NeP.V d pl t (fun q => ∑ j ∈ J, φ j q) n q S = ∑ j ∈ J, NeP.V d pl t (φ j) n q S := by
  induction n with
  | zero => intro q S; rfl
  | succ n ih =>
    intro q S
    show ∑ i ∈ S, ∑ z ∈ pl i, Real.exp (-t * (d q z : ℝ)) * NeP.V d pl t (fun q => ∑ j ∈ J, φ j q) n z (S.erase i) =
      ∑ j ∈ J, ∑ i ∈ S, ∑ z ∈ pl i, Real.exp (-t * (d q z : ℝ)) * NeP.V d pl t (φ j) n z (S.erase i)
    rw [Finset.sum_comm (s := J)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm (s := J)]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [ih, Finset.mul_sum]

theorem NeP.Tour.le_V {t : ℝ} (ht : 0 ≤ t) {φ : Q → ℝ} (hφ : ∀ q, 0 ≤ φ q) {q y : Q} {S : Finset I} {L : ℕ} (h : NeP.Tour d pl q S L y)
    (hy : ∀ q, Real.exp (-t * (d q y : ℝ)) ≤ φ q) : Real.exp (-t * (L : ℝ)) ≤ NeP.V d pl t φ S.card q S := by
  induction h with
  | @nil q y L h =>
    refine le_trans (Real.exp_le_exp.2 ?_) (hy q)
    have h' : (d q y : ℝ) ≤ L := by exact_mod_cast h
    nlinarith
  | @cons q z y i S L L' h1 h2 h3 h4 ih =>
    rw [Finset.card_insert_of_notMem h1]
    show _ ≤ ∑ j ∈ insert i S, ∑ z ∈ pl j, Real.exp (-t * (d q z : ℝ)) * NeP.V d pl t φ S.card z ((insert i S).erase j)
    have h5 : ∀ j ∈ insert i S, 0 ≤ ∑ z ∈ pl j, Real.exp (-t * (d q z : ℝ)) * NeP.V d pl t φ S.card z ((insert i S).erase j) := fun j _ =>
      Finset.sum_nonneg fun z _ => mul_nonneg (Real.exp_pos _).le (NeP.V_nonneg t hφ _ _ _)
    refine le_trans ?_ (Finset.single_le_sum h5 (Finset.mem_insert_self i S))
    refine le_trans ?_ (Finset.single_le_sum (fun z _ => mul_nonneg (Real.exp_pos _).le (NeP.V_nonneg t hφ _ _ _)) h2)
    rw [Finset.erase_insert h1]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (ih hy) (Real.exp_pos _).le)
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h' : (d q z : ℝ) + L ≤ L' := by exact_mod_cast h4
    nlinarith

/-- reorganize the sum over the sets with `n + 1` elements by the first parameter. -/
theorem NeP.sum_first (A : Finset I) (n : ℕ) (h : I → Finset I → ℝ) :
    ∑ S ∈ A.powersetCard (n + 1), ∑ i ∈ S, h i (S.erase i) = ∑ i ∈ A, ∑ S ∈ (A.erase i).powersetCard n, h i S := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij' (fun x _ => ⟨x.2, x.1.erase x.2⟩) (fun x _ => ⟨insert x.1 x.2, x.1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨S, i⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_powersetCard] at hx ⊢
    exact ⟨hx.1.1 hx.2, Finset.erase_subset_erase _ hx.1.1, by rw [Finset.card_erase_of_mem hx.2, hx.1.2]; rfl⟩
  · rintro ⟨i, S⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_powersetCard] at hx ⊢
    have hi : i ∉ S := fun h => Finset.notMem_erase i A (hx.2.1 h)
    exact ⟨⟨Finset.insert_subset hx.1 (hx.2.1.trans (Finset.erase_subset _ _)), by rw [Finset.card_insert_of_notMem hi, hx.2.2]⟩, Finset.mem_insert_self _ _⟩
  · rintro ⟨S, i⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_powersetCard] at hx ⊢
    simp [Finset.insert_erase hx.2]
  · rintro ⟨i, S⟩ hx
    simp only [Finset.mem_sigma, Finset.mem_powersetCard] at hx ⊢
    have hi : i ∉ S := fun h => Finset.notMem_erase i A (hx.2.1 h)
    simp [Finset.erase_insert hi]
  · rintro ⟨S, i⟩ _
    rfl

variable [Fintype Q] [Fintype I]

/-- one step of a tour. -/
theorem NeP.step {g K : ℝ} {m : ℕ} (hK : ∀ q, ∑ z, Real.exp (-(g / 4) * (d q z : ℝ)) ≤ K) (hm : ∀ q, (univ.filter fun i => q ∈ pl i).card ≤ m) (A : Finset I) (q : Q) :
    ∑ i ∈ A, ∑ z ∈ pl i, Real.exp (-(g / 4) * (d q z : ℝ)) ≤ m * K := by
  have h1 : ∑ i ∈ A, ∑ z ∈ pl i, Real.exp (-(g / 4) * (d q z : ℝ)) ≤ ∑ i, ∑ z ∈ pl i, Real.exp (-(g / 4) * (d q z : ℝ)) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) fun i _ _ => Finset.sum_nonneg fun z _ => (Real.exp_pos _).le
  refine h1.trans ?_
  have h2 : ∑ i, ∑ z ∈ pl i, Real.exp (-(g / 4) * (d q z : ℝ)) = ∑ z, ((univ.filter fun i => z ∈ pl i).card : ℝ) * Real.exp (-(g / 4) * (d q z : ℝ)) := by
    have : ∀ i, ∑ z ∈ pl i, Real.exp (-(g / 4) * (d q z : ℝ)) = ∑ z, if z ∈ pl i then Real.exp (-(g / 4) * (d q z : ℝ)) else 0 := fun i => by
      rw [← Finset.sum_filter]; congr 1; ext z; simp
    simp_rw [this]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [h2]
  calc _ ≤ ∑ z, (m : ℝ) * Real.exp (-(g / 4) * (d q z : ℝ)) :=
        Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (by exact_mod_cast hm z) (Real.exp_pos _).le
    _ = m * ∑ z, Real.exp (-(g / 4) * (d q z : ℝ)) := (Finset.mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (hK q) (Nat.cast_nonneg _)

theorem NeP.V_step {g K b ρ β : ℝ} {m : ℕ} (hK : ∀ q, ∑ z, Real.exp (-(g / 4) * (d q z : ℝ)) ≤ K) (hm : ∀ q, (univ.filter fun i => q ∈ pl i).card ≤ m)
    (hb : 0 ≤ b) (hρ : 0 ≤ ρ) (hβ : 0 ≤ β) {φ : Q → ℝ} (hφ : ∀ q, 0 ≤ φ q) (n : ℕ) (q : Q) (A : Finset I)
    (h1 : ∀ i ∈ A, ∀ z ∈ pl i, Real.exp (-(g / 2) * (d q z : ℝ)) ≤ ρ * Real.exp (-(g / 4) * (d q z : ℝ)))
    (h2 : ∀ i ∈ A, ∀ z ∈ pl i, ∑ S ∈ (A.erase i).powersetCard n, b ^ n * NeP.V d pl (g / 2) φ n z S ≤ β) :
    ∑ S ∈ A.powersetCard (n + 1), b ^ (n + 1) * NeP.V d pl (g / 2) φ (n + 1) q S ≤ ρ * (b * m * K) * β := by
  have e1 : ∀ S, b ^ (n + 1) * NeP.V d pl (g / 2) φ (n + 1) q S = ∑ i ∈ S, ∑ z ∈ pl i, b * Real.exp (-(g / 2) * (d q z : ℝ)) * (b ^ n * NeP.V d pl (g / 2) φ n z (S.erase i)) := by
    intro S
    show b ^ (n + 1) * ∑ i ∈ S, ∑ z ∈ pl i, Real.exp (-(g / 2) * (d q z : ℝ)) * NeP.V d pl (g / 2) φ n z (S.erase i) = _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ => by ring
  simp_rw [e1]
  rw [NeP.sum_first A n fun i S => ∑ z ∈ pl i, b * Real.exp (-(g / 2) * (d q z : ℝ)) * (b ^ n * NeP.V d pl (g / 2) φ n z S)]
  calc _ = ∑ i ∈ A, ∑ z ∈ pl i, b * Real.exp (-(g / 2) * (d q z : ℝ)) * ∑ S ∈ (A.erase i).powersetCard n, b ^ n * NeP.V d pl (g / 2) φ n z S := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun z _ => (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ i ∈ A, ∑ z ∈ pl i, b * ρ * β * Real.exp (-(g / 4) * (d q z : ℝ)) := by
        refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun z hz => ?_
        calc _ ≤ b * (ρ * Real.exp (-(g / 4) * (d q z : ℝ))) * β :=
              mul_le_mul (mul_le_mul_of_nonneg_left (h1 i hi z hz) hb) (h2 i hi z hz)
                (Finset.sum_nonneg fun S _ => mul_nonneg (pow_nonneg hb _) (NeP.V_nonneg _ hφ _ _ _)) (mul_nonneg hb (mul_nonneg hρ (Real.exp_pos _).le))
          _ = _ := by ring
    _ = b * ρ * β * ∑ i ∈ A, ∑ z ∈ pl i, Real.exp (-(g / 4) * (d q z : ℝ)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    _ ≤ b * ρ * β * (m * K) := mul_le_mul_of_nonneg_left (NeP.step hK hm A q) (mul_nonneg (mul_nonneg hb hρ) hβ)
    _ = _ := by ring

/-- the sum over the tours with `n` parameters, when every step has the factor `ρ`. -/
theorem NeP.V_geom {g K b ρ c : ℝ} {m : ℕ} (hK : ∀ q, ∑ z, Real.exp (-(g / 4) * (d q z : ℝ)) ≤ K) (hm : ∀ q, (univ.filter fun i => q ∈ pl i).card ≤ m)
    (hK0 : 0 ≤ K) (hb : 0 ≤ b) (hρ : 0 ≤ ρ) (hc : 0 ≤ c) {φ : Q → ℝ} (hφ : ∀ q, 0 ≤ φ q) (hφc : ∀ q, φ q ≤ c) (P : Q → Finset I → Prop)
    (hP : ∀ q A, P q A → ∀ i ∈ A, ∀ z ∈ pl i, Real.exp (-(g / 2) * (d q z : ℝ)) ≤ ρ * Real.exp (-(g / 4) * (d q z : ℝ)) ∧ P z (A.erase i)) (n : ℕ) :
    ∀ (q : Q) (A : Finset I), P q A → ∑ S ∈ A.powersetCard n, b ^ n * NeP.V d pl (g / 2) φ n q S ≤ c * (ρ * (b * m * K)) ^ n := by
  have hx : 0 ≤ ρ * (b * m * K) := mul_nonneg hρ (mul_nonneg (mul_nonneg hb (Nat.cast_nonneg _)) hK0)
  induction n with
  | zero =>
    intro q A _
    rw [Finset.powersetCard_zero, Finset.sum_singleton, pow_zero, pow_zero, one_mul, mul_one]
    exact hφc q
  | succ n ih =>
    intro q A hA
    refine (NeP.V_step hK hm hb hρ (mul_nonneg hc (pow_nonneg hx n)) hφ n q A (fun i hi z hz => (hP q A hA i hi z hz).1) fun i hi z hz =>
      ih z (A.erase i) (hP q A hA i hi z hz).2).trans (le_of_eq ?_)
    ring

/-- a sum over all sets, by their numbers of elements. -/
theorem NeP.sum_all {x c : ℝ} (hx : 0 ≤ x) (hx2 : x ≤ 1 / 2) (hc : 0 ≤ c) (f : Finset I → ℝ) (hf : ∀ n, ∑ S ∈ (univ : Finset I).powersetCard n, f S ≤ c * x ^ n) : ∑ S, f S ≤ 2 * c := by
  rw [← Finset.powerset_univ, Finset.sum_powerset]
  calc _ ≤ ∑ n ∈ Finset.range ((univ : Finset I).card + 1), c * (1 / 2) ^ n :=
        Finset.sum_le_sum fun n _ => (hf n).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hx2 n) hc)
    _ = c * ∑ n ∈ Finset.range ((univ : Finset I).card + 1), (1 / 2) ^ n := (Finset.mul_sum _ _ _).symm
    _ ≤ c * 2 := mul_le_mul_of_nonneg_left (sum_geometric_two_le _) hc
    _ = _ := mul_comm _ _

end sums

theorem netSum : NetSum := by
  intro g hg
  have hg4 : 0 < g / 4 := by positivity
  refine ⟨max 1 (ToP.Ssh (g / 4)), le_max_left _ _, ?_⟩
  intro Q I _ _ d pl m r b hQ hne hm hr hb hsm
  set K : ℝ := max 1 (ToP.Ssh (g / 4)) with hKdef
  have hK1 : 1 ≤ K := le_max_left _ _
  have hK0 : 0 ≤ K := zero_le_one.trans hK1
  have hK : ∀ q, ∑ z, Real.exp (-(g / 4) * (d q z : ℝ)) ≤ K := fun q => (ToP.shell hQ hg4 q).trans (le_max_right _ _)
  have hx0 : 0 ≤ b * m * K := mul_nonneg (mul_nonneg hb (Nat.cast_nonneg _)) hK0
  have hhalf : ∀ q z, Real.exp (-(g / 2) * (d q z : ℝ)) ≤ 1 * Real.exp (-(g / 4) * (d q z : ℝ)) := fun q z => by
    rw [one_mul]
    refine Real.exp_le_exp.2 ?_
    have : (0 : ℝ) ≤ d q z := Nat.cast_nonneg _
    nlinarith
  have hE : ∀ n : ℕ, Real.exp (-g * (n : ℝ)) = Real.exp (-(g / 2) * ((2 * n : ℕ) : ℝ)) := fun n => by
    congr 1; push_cast; ring
  have hone : ∀ y q : Q, Real.exp (-(g / 2) * (d q y : ℝ)) ≤ 1 := fun y q => by
    refine Real.exp_le_one_iff.2 ?_
    have : (0 : ℝ) ≤ d q y := Nat.cast_nonneg _
    nlinarith
  constructor
  · intro q
    have hρ : 0 ≤ Real.exp (-(g / 4) * (r : ℝ)) := (Real.exp_pos _).le
    set ρ := Real.exp (-(g / 4) * (r : ℝ)) with hρdef
    have h1 : ∀ S : Finset I, b ^ S.card * Real.exp (-g * (netp d pl q S : ℝ)) ≤ b ^ S.card * NeP.V d pl (g / 2) (fun _ => 1) S.card q S := fun S => by
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hb _)
      rw [hE]
      exact (NeP.netp_tour hQ hne q S).le_V (by positivity) (fun _ => zero_le_one) (hone q)
    have h2 : ∀ n, ∑ S ∈ (univ : Finset I).powersetCard (n + 1), b ^ (n + 1) * NeP.V d pl (g / 2) (fun _ => 1) (n + 1) q S ≤ (b * m * K) * (1 / 2) ^ n := by
      intro n
      refine (NeP.V_step hK hm hb zero_le_one (β := (1 / 2) ^ n) (by positivity) (fun _ => zero_le_one) n q univ (fun i _ z _ => hhalf q z) fun i _ z hz => ?_).trans (le_of_eq (by ring))
      refine (NeP.V_geom (ρ := ρ) (c := 1) hK hm hK0 hb hρ zero_le_one (fun _ => zero_le_one) (fun _ => le_rfl) (fun q A => ∃ j, j ∉ A ∧ q ∈ pl j) ?_ n z _
        ⟨i, Finset.notMem_erase _ _, hz⟩).trans ?_
      · rintro q A ⟨j, hj, hq⟩ i hi z hz
        refine ⟨?_, i, Finset.notMem_erase _ _, hz⟩
        rw [hρdef, ← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have h3 : (r : ℝ) ≤ d q z := by exact_mod_cast hr j i (fun h => hj (h ▸ hi)) q hq z hz
        nlinarith
      · rw [one_mul]
        refine pow_le_pow_left₀ (mul_nonneg hρ hx0) ?_ n
        rw [mul_comm]; exact hsm
    have h3 : ∑ S ∈ (univ : Finset (Finset I)).filter (fun S => S.Nonempty), b ^ S.card * Real.exp (-g * (netp d pl q S : ℝ)) ≤
        ∑ n ∈ Finset.range (univ : Finset I).card, (b * m * K) * (1 / 2) ^ n := by
      rw [Finset.sum_filter, ← Finset.powerset_univ, Finset.sum_powerset, Finset.sum_range_succ']
      have h4 : ∑ S ∈ (univ : Finset I).powersetCard 0, (if S.Nonempty then b ^ S.card * Real.exp (-g * (netp d pl q S : ℝ)) else 0) = 0 := by simp
      rw [h4, add_zero]
      refine Finset.sum_le_sum fun n _ => le_trans (Finset.sum_le_sum fun S hS => ?_) (h2 n)
      have hc := (Finset.mem_powersetCard.1 hS).2
      have hS1 : S.Nonempty := Finset.card_pos.1 (by omega)
      rw [ite_eq_left hS1, ← hc]
      exact h1 S
    refine h3.trans ?_
    rw [← Finset.mul_sum, mul_comm 2]
    exact mul_le_mul_of_nonneg_left (sum_geometric_two_le _) hx0
  · intro hs hx2 i
    choose p hp using hs
    have hA : ∀ q, ∑ S : Finset I, b ^ S.card * NeP.V d pl (g / 2) (fun _ => 1) S.card q S ≤ 2 * 1 := fun q => by
      refine NeP.sum_all hx0 hx2 zero_le_one _ fun n => ?_
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun S hS => ?_)) ((NeP.V_geom (ρ := 1) (c := 1) hK hm hK0 hb zero_le_one zero_le_one (fun _ => zero_le_one) (fun _ => le_rfl)
        (fun _ _ => True) (fun q A _ i _ z _ => ⟨hhalf q z, trivial⟩) n q univ trivial).trans (le_of_eq (by simp only [one_mul])))
      rw [(Finset.mem_powersetCard.1 hS).2]
    have hφ0 : ∀ q z : Q, 0 ≤ Real.exp (-(g / 2) * (d z q : ℝ)) := fun q z => (Real.exp_pos _).le
    have hB : ∑ q, ∑ S : Finset I, b ^ S.card * NeP.V d pl (g / 2) (fun z => Real.exp (-(g / 2) * (d z q : ℝ))) S.card (p i) S ≤ 2 * K := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, ← NeP.V_sum]
      refine NeP.sum_all hx0 hx2 hK0 _ fun n => ?_
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun S hS => ?_)) ((NeP.V_geom (ρ := 1) (c := K) hK hm hK0 hb zero_le_one hK0
        (φ := fun z => ∑ q, Real.exp (-(g / 2) * (d z q : ℝ))) (fun z => Finset.sum_nonneg fun q _ => hφ0 q z)
        (fun z => (Finset.sum_le_sum fun q _ => (hhalf z q).trans (by rw [one_mul])).trans (hK z))
        (fun _ _ => True) (fun q A _ i _ z _ => ⟨hhalf q z, trivial⟩) n (p i) univ trivial).trans (le_of_eq (by simp only [one_mul])))
      rw [(Finset.mem_powersetCard.1 hS).2]
    have hAB : ∀ q, ∑ S ∈ (univ : Finset (Finset I)).filter (fun S => i ∈ S), b ^ S.card * Real.exp (-g * (netp d pl q S : ℝ)) ≤
        b * (2 * ∑ S : Finset I, b ^ S.card * NeP.V d pl (g / 2) (fun z => Real.exp (-(g / 2) * (d z q : ℝ))) S.card (p i) S) := by
      intro q
      have hsp : ∀ S : Finset I, ∃ x : Finset I × Finset I, i ∈ S → S = insert i (x.1 ∪ x.2) ∧ b ^ S.card * Real.exp (-g * (netp d pl q S : ℝ)) ≤
          b * ((b ^ x.1.card * NeP.V d pl (g / 2) (fun _ => 1) x.1.card q x.1) * (b ^ x.2.card * NeP.V d pl (g / 2) (fun z => Real.exp (-(g / 2) * (d z q : ℝ))) x.2.card (p i) x.2)) := by
        intro S
        by_cases hi : i ∈ S
        · obtain ⟨S₁, S₂, z, L₁, L₂, k1, k2, k3, k4, k5, k6, k7, k8⟩ := (NeP.netp_tour hQ hne q S).split i hi
          rw [hp i, Finset.mem_singleton] at k1
          subst k1
          refine ⟨(S₁, S₂), fun _ => ⟨k5, ?_⟩⟩
          have hcard : S.card = S₁.card + S₂.card + 1 := by
            rw [k5, Finset.card_insert_of_notMem (by rw [Finset.mem_union, not_or]; exact ⟨k2, k3⟩), Finset.card_union_of_disjoint k4]
          have e1 := k6.le_V (t := g / 2) (by positivity) (φ := fun _ => 1) (fun _ => zero_le_one) (hone _)
          have e2 := k7.le_V (t := g / 2) (by positivity) (φ := fun z => Real.exp (-(g / 2) * (d z q : ℝ))) (hφ0 q) (fun _ => le_rfl)
          have e3 : Real.exp (-g * (netp d pl q S : ℝ)) ≤ Real.exp (-(g / 2) * (L₁ : ℝ)) * Real.exp (-(g / 2) * (L₂ : ℝ)) := by
            rw [hE, ← Real.exp_add]
            refine Real.exp_le_exp.2 ?_
            have : (L₁ : ℝ) + L₂ ≤ ((2 * netp d pl q S : ℕ) : ℝ) := by exact_mod_cast k8
            nlinarith
          calc _ ≤ b ^ S.card * (Real.exp (-(g / 2) * (L₁ : ℝ)) * Real.exp (-(g / 2) * (L₂ : ℝ))) := mul_le_mul_of_nonneg_left e3 (pow_nonneg hb _)
            _ ≤ b ^ S.card * (NeP.V d pl (g / 2) (fun _ => 1) S₁.card q S₁ * NeP.V d pl (g / 2) (fun z => Real.exp (-(g / 2) * (d z q : ℝ))) S₂.card (p i) S₂) :=
                mul_le_mul_of_nonneg_left (mul_le_mul e1 e2 (Real.exp_pos _).le (NeP.V_nonneg _ (fun _ => zero_le_one) _ _ _)) (pow_nonneg hb _)
            _ = _ := by rw [hcard, pow_succ, pow_add]; ring
        · exact ⟨(∅, ∅), fun h => absurd h hi⟩
      choose x hx using hsp
      set H : Finset I × Finset I → ℝ := fun x =>
        b * ((b ^ x.1.card * NeP.V d pl (g / 2) (fun _ => 1) x.1.card q x.1) * (b ^ x.2.card * NeP.V d pl (g / 2) (fun z => Real.exp (-(g / 2) * (d z q : ℝ))) x.2.card (p i) x.2)) with hH
      have hV1 : ∀ S : Finset I, 0 ≤ b ^ S.card * NeP.V d pl (g / 2) (fun _ => 1) S.card q S := fun S => mul_nonneg (pow_nonneg hb _) (NeP.V_nonneg _ (fun _ => zero_le_one) _ _ _)
      have hV2 : ∀ S : Finset I, 0 ≤ b ^ S.card * NeP.V d pl (g / 2) (fun z => Real.exp (-(g / 2) * (d z q : ℝ))) S.card (p i) S := fun S =>
        mul_nonneg (pow_nonneg hb _) (NeP.V_nonneg _ (hφ0 q) _ _ _)
      have hH0 : ∀ x, 0 ≤ H x := fun x => mul_nonneg hb (mul_nonneg (hV1 _) (hV2 _))
      calc _ ≤ ∑ S ∈ (univ : Finset (Finset I)).filter (fun S => i ∈ S), H (x S) := Finset.sum_le_sum fun S hS => (hx S (Finset.mem_filter.1 hS).2).2
        _ = ∑ y ∈ ((univ : Finset (Finset I)).filter (fun S => i ∈ S)).image x, H y := by
            refine (Finset.sum_image fun S hS S' hS' h => ?_).symm
            have h1 := (hx S (Finset.mem_filter.1 (Finset.mem_coe.1 hS)).2).1
            have h2 := (hx S' (Finset.mem_filter.1 (Finset.mem_coe.1 hS')).2).1
            rw [h1, h2, h]
        _ ≤ ∑ y, H y := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun y _ _ => hH0 y
        _ = b * ((∑ S : Finset I, b ^ S.card * NeP.V d pl (g / 2) (fun _ => 1) S.card q S) *
              ∑ S : Finset I, b ^ S.card * NeP.V d pl (g / 2) (fun z => Real.exp (-(g / 2) * (d z q : ℝ))) S.card (p i) S) := by
            rw [hH, ← Finset.mul_sum, Fintype.sum_prod_type, Finset.sum_mul_sum]
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ((hA q).trans (by norm_num)) (Finset.sum_nonneg fun S _ => hV2 S)) hb
    calc _ ≤ ∑ q, b * (2 * ∑ S : Finset I, b ^ S.card * NeP.V d pl (g / 2) (fun z => Real.exp (-(g / 2) * (d z q : ℝ))) S.card (p i) S) := Finset.sum_le_sum fun q _ => hAB q
      _ = b * (2 * ∑ q, ∑ S : Finset I, b ^ S.card * NeP.V d pl (g / 2) (fun z => Real.exp (-(g / 2) * (d z q : ℝ))) S.card (p i) S) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ b * (2 * (2 * K)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hB (by norm_num)) hb
      _ = _ := by ring

/-! ## interpolation of data -/

section multi

variable {J : Type} [Fintype J]

/-- the weight of a corner. -/
def NeP.pw (z : J → ℝ) (K : J → Bool) : ℝ := ∏ j, if K j then z j else 1 - z j
/-- the same without the factor of `j`. -/
def NeP.pwE (j : J) (z : J → ℝ) (K : J → Bool) : ℝ := ∏ i ∈ univ.erase j, if K i then z i else 1 - z i
/-- the switch `j` is changed. -/
def NeP.flip (j : J) (K : J → Bool) : J → Bool := Function.update K j (!K j)

omit [Fintype J] in
theorem NeP.flip_inv (j : J) : Function.Involutive (NeP.flip j) := by
  intro K
  funext i
  by_cases h : i = j
  · subst h; simp [NeP.flip]
  · simp [NeP.flip, h]

theorem NeP.multi_eq (f : (J → Bool) → ℂ) (z : J → ℝ) : multi f z = ∑ K, (NeP.pw z K : ℂ) * f K := rfl

theorem NeP.pw_eq (j : J) (z : J → ℝ) (K : J → Bool) : NeP.pw z K = (if K j then z j else 1 - z j) * NeP.pwE j z K :=
  (Finset.mul_prod_erase univ (fun j => if K j then z j else 1 - z j) (Finset.mem_univ j)).symm

theorem NeP.pwE_flip (j : J) (z : J → ℝ) (K : J → Bool) : NeP.pwE j z (NeP.flip j K) = NeP.pwE j z K := by
  refine Finset.prod_congr rfl fun i hi => ?_
  have h := Finset.ne_of_mem_erase hi
  simp [NeP.flip, h]

theorem NeP.pwE_update (j : J) (z : J → ℝ) (x : ℝ) (K : J → Bool) : NeP.pwE j (Function.update z j x) K = NeP.pwE j z K := by
  refine Finset.prod_congr rfl fun i hi => ?_
  have h := Finset.ne_of_mem_erase hi
  simp [h]

theorem NeP.pw_nonneg {z : J → ℝ} (hz : ∀ j, 0 ≤ z j ∧ z j ≤ 1) (K : J → Bool) : 0 ≤ NeP.pw z K :=
  Finset.prod_nonneg fun j _ => by
    split_ifs
    · exact (hz j).1
    · linarith [(hz j).2]

theorem NeP.pwE_nonneg (j : J) {z : J → ℝ} (hz : ∀ j, 0 ≤ z j ∧ z j ≤ 1) (K : J → Bool) : 0 ≤ NeP.pwE j z K :=
  Finset.prod_nonneg fun j _ => by
    split_ifs
    · exact (hz j).1
    · linarith [(hz j).2]

theorem NeP.pw_sum (z : J → ℝ) : ∑ K : J → Bool, NeP.pw z K = 1 := by
  have h := Finset.prod_univ_sum (fun _ : J => (Finset.univ : Finset Bool)) (fun j ε => if ε then z j else 1 - z j)
  rw [Fintype.piFinset_univ] at h
  show ∑ K : J → Bool, ∏ j, (if K j then z j else 1 - z j) = 1
  rw [← h]
  refine Finset.prod_eq_one fun j _ => ?_
  simp

/-- for a function that does not read the switch `j`, the sum without the factor of `j` is twice the interpolation. -/
theorem NeP.half (j : J) (h : (J → Bool) → ℂ) (hh : ∀ K, h (NeP.flip j K) = h K) (z : J → ℝ) : ∑ K, (NeP.pwE j z K : ℂ) * h K = 2 * multi h z := by
  have h1 : multi h z = ∑ K, (NeP.pw z (NeP.flip j K) : ℂ) * h (NeP.flip j K) := by
    rw [NeP.multi_eq]
    exact (Equiv.sum_comp (NeP.flip_inv j).toPerm fun K => (NeP.pw z K : ℂ) * h K).symm
  rw [two_mul]
  nth_rewrite 2 [h1]
  rw [NeP.multi_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun K _ => ?_
  rw [hh, ← add_mul, NeP.pw_eq j z K, NeP.pw_eq j z (NeP.flip j K), NeP.pwE_flip]
  congr 1
  have h2 : NeP.flip j K j = !K j := by simp [NeP.flip]
  rw [h2]
  cases K j <;> simp <;> ring

theorem NeP.multi_update_eq (j : J) (h : (J → Bool) → ℂ) (hh : ∀ K, h (NeP.flip j K) = h K) (z : J → ℝ) (x : ℝ) : multi h (Function.update z j x) = multi h z := by
  have h1 := NeP.half j h hh z
  have h2 := NeP.half j h hh (Function.update z j x)
  simp_rw [NeP.pwE_update] at h2
  exact mul_left_cancel₀ two_ne_zero (h2.symm.trans h1)

theorem NeP.pwE_sum (j : J) (z : J → ℝ) : ∑ K, NeP.pwE j z K = 2 := by
  have h1 := NeP.half j (fun _ => 1) (fun _ => rfl) z
  have h2 := NeP.pw_sum z
  rw [NeP.multi_eq] at h1
  simp only [mul_one] at h1
  rw [← Complex.ofReal_sum, ← Complex.ofReal_sum, h2] at h1
  have h3 : ((∑ K, NeP.pwE j z K : ℝ) : ℂ) = ((2 : ℝ) : ℂ) := by rw [h1]; simp
  exact_mod_cast h3

theorem NeP.multi_norm {g : (J → Bool) → ℂ} {b : ℝ} (hg : ∀ K, ‖g K‖ ≤ b) {z : J → ℝ} (hz : ∀ j, 0 ≤ z j ∧ z j ≤ 1) : ‖multi g z‖ ≤ b := by
  rw [NeP.multi_eq]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun K => NeP.pw z K * b) fun K _ => ?_).trans (le_of_eq ?_))
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (NeP.pw_nonneg hz K)]
    exact mul_le_mul_of_nonneg_left (hg K) (NeP.pw_nonneg hz K)
  · rw [← Finset.sum_mul, NeP.pw_sum, one_mul]

theorem NeP.multi_update_sub (j : J) {g : (J → Bool) → ℂ} {b : ℝ} (hg : ∀ K, ‖g K‖ ≤ b) {z : J → ℝ} (hz : ∀ j, 0 ≤ z j ∧ z j ≤ 1) (x : ℝ) :
    ‖multi g (Function.update z j x) - multi g z‖ ≤ |x - z j| * (2 * b) := by
  rw [NeP.multi_eq, NeP.multi_eq, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun K => NeP.pwE j z K * (|x - z j| * b)) fun K _ => ?_).trans (le_of_eq ?_))
  · rw [← sub_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, NeP.pw_eq j, NeP.pw_eq j z, NeP.pwE_update, ← sub_mul, norm_mul, Real.norm_of_nonneg (NeP.pwE_nonneg j hz K)]
    have h1 : ‖(if K j then Function.update z j x j else 1 - Function.update z j x j) - (if K j then z j else 1 - z j)‖ = |x - z j| := by
      rw [Function.update_self, Real.norm_eq_abs]
      split_ifs
      · rfl
      · rw [← abs_neg]; congr 1; ring
    rw [h1, mul_comm |x - z j|, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hg K) (abs_nonneg _)) (NeP.pwE_nonneg j hz K)
  · rw [← Finset.sum_mul, NeP.pwE_sum]; ring

theorem NeP.multi_reads {S : Finset J} {g : (J → Bool) → ℂ} (hg : ∀ K K' : J → Bool, (∀ j ∈ S, K j = K' j) → g K = g K') {z z' : J → ℝ} (hz : ∀ j ∈ S, z j = z' j) :
    multi g z = multi g z' := by
  have key : ∀ T : Finset J, Disjoint T S → multi g (T.piecewise z' z) = multi g z := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro _; rw [Finset.piecewise_empty]
    | insert j T hj ih =>
      intro hT
      rw [Finset.disjoint_insert_left] at hT
      rw [Finset.piecewise_insert, NeP.multi_update_eq j g fun K => hg _ _ fun i hi => ?_, ih hT.2]
      have hij : i ≠ j := fun h => hT.1 (h ▸ hi)
      simp [NeP.flip, hij]
  have h1 := key (univ \ S) Finset.sdiff_disjoint
  rw [← h1]
  congr 1
  funext j
  by_cases hj : j ∈ S
  · rw [Finset.piecewise_eq_of_notMem _ _ _ (by simp [hj]), hz j hj]
  · rw [Finset.piecewise_eq_of_mem _ _ _ (by simp [hj])]

theorem NeP.multi_lip {S : Finset J} {g : (J → Bool) → ℂ} {b τ : ℝ} (hg : ∀ K K' : J → Bool, (∀ j ∈ S, K j = K' j) → g K = g K') (hb : ∀ K, ‖g K‖ ≤ b) {z z' : J → ℝ}
    (hz : ∀ j, 0 ≤ z j ∧ z j ≤ 1) (hz' : ∀ j, 0 ≤ z' j ∧ z' j ≤ 1) (hτ : ∀ j, |z' j - z j| ≤ τ) : ‖multi g z' - multi g z‖ ≤ (S.card : ℝ) * (τ * (2 * b)) := by
  have hb0 : 0 ≤ b := (norm_nonneg _).trans (hb fun _ => false)
  have key : ∀ T : Finset J, ‖multi g (T.piecewise z' z) - multi g z‖ ≤ (T.card : ℝ) * (τ * (2 * b)) := by
    intro T
    induction T using Finset.induction_on with
    | empty => rw [Finset.piecewise_empty]; simp
    | insert j T hj ih =>
      rw [Finset.piecewise_insert, Finset.card_insert_of_notMem hj]
      have h1 := NeP.multi_update_sub j hb (z := T.piecewise z' z) (fun i => by
        by_cases hi : i ∈ T
        · rw [Finset.piecewise_eq_of_mem _ _ _ hi]; exact hz' i
        · rw [Finset.piecewise_eq_of_notMem _ _ _ hi]; exact hz i) (z' j)
      rw [Finset.piecewise_eq_of_notMem _ _ _ hj] at h1
      have h2 : |z' j - z j| * (2 * b) ≤ τ * (2 * b) := mul_le_mul_of_nonneg_right (hτ j) (by positivity)
      have h3 := norm_sub_le_norm_sub_add_norm_sub (multi g (Function.update (T.piecewise z' z) j (z' j))) (multi g (T.piecewise z' z)) (multi g z)
      push_cast
      linarith
  rw [NeP.multi_reads hg (z := z') (z' := S.piecewise z' z) fun j hj => (Finset.piecewise_eq_of_mem _ _ _ hj).symm]
  exact key S

end multi

theorem NeP.two_mul_le_two_pow (n : ℕ) : 2 * (n : ℝ) ≤ 2 ^ n := by
  have h : 2 * n ≤ 2 ^ n := by
    rcases n with _ | n
    · simp
    · have := Nat.lt_two_pow_self (n := n)
      rw [pow_succ]
      omega
  exact_mod_cast h

/-- the parts of a function of the parameters and of the switches. -/
theorem NeP.swi_parts {Q J : Type} [Fintype J] {s : Sys Q} {w : Wts Q J} {q : Q} {f : (J → Bool) → s.Om → ℂ} {B : ℝ} (h : (s.prod w.swi).NB q (fun ω => f (swiV w ω) (fstO ω)) B) :
    ∃ (g : Finset (s.I ⊕ J) → (J → Bool) → s.Om → ℂ) (b : Finset (s.I ⊕ J) → ℝ), (∀ T, 0 ≤ b T) ∧
      (∀ T K K' ω ω', (∀ i ∈ lft T, ω i = ω' i) → (∀ j ∈ rgt T, K j = K' j) → g T K ω = g T K' ω') ∧ (∀ T K ω, ‖g T K ω‖ ≤ b T) ∧ (∀ K ω, f K ω = ∑ T, g T K ω) ∧
      ∑ T, s.wt q (lft T) * w.wt q (rgt T) * b T ≤ B := by
  obtain ⟨g, b, h1, h2, h3, h4⟩ := h
  refine ⟨fun T K ω => g T (pairO (s' := w.swi) ω K), b, fun T => (h1 T).1, fun T K K' ω ω' hω hK => (h1 T).2 _ _ fun i hi => ?_, fun T K ω => h2 T _, fun K ω => h3 (pairO (s' := w.swi) ω K), h4⟩
  rcases i with i | i
  · exact hω i (NeP.mem_lft.2 hi)
  · exact hK i (NeP.mem_rgt.2 hi)

/-- a function of the parameters and of the points of a box, from its parts. -/
theorem NeP.box_mk {Q J : Type} [Fintype J] {s : Sys Q} (w : Wts Q J) (q : Q) (τ : ℝ) (z : J → ℝ) (G : (J → ℝ) → s.Om → ℂ) (g : Finset (s.I ⊕ J) → (J → ℝ) → s.Om → ℂ)
    (b : Finset (s.I ⊕ J) → ℝ) {B : ℝ} (h0 : ∀ T, 0 ≤ b T) (hr : ∀ T x x' ω ω', (∀ i ∈ lft T, ω i = ω' i) → (∀ j ∈ rgt T, x j = x' j) → g T x ω = g T x' ω')
    (hb : ∀ T x ω, (∀ j, 0 ≤ x j ∧ x j ≤ 1) → (∀ j, |x j - z j| ≤ τ) → ‖g T x ω‖ ≤ b T) (hG : ∀ x ω, G x ω = ∑ T, g T x ω)
    (hB : ∑ T, s.wt q (lft T) * w.wt q (rgt T) * b T ≤ B) : (s.prod (w.box τ z)).NB q (fun ω => G (boxV w τ z ω) (fstO ω)) B := by
  refine ⟨fun T ω => g T (boxV w τ z ω) (fstO ω), b, fun T => ⟨h0 T, fun ω ω' hω => ?_⟩, fun T ω => ?_, fun ω => hG _ _, hB⟩
  · exact hr T _ _ _ _ (fun i hi => hω (Sum.inl i) (NeP.mem_lft.1 hi)) fun j hj => congrArg Subtype.val (hω (Sum.inr j) (NeP.mem_rgt.1 hj))
  · exact hb T _ _ (fun j => (show Box τ z j from sndO ω j).2.2) fun j => (show Box τ z j from sndO ω j).2.1

theorem interp : Interp := by
  intro Q J _ s w q f B
  refine ⟨fun K ω => ?_, fun h τ z hτ hz => ?_, fun w₂ hw h τ z hτ hz => ?_⟩
  · unfold multi
    rw [Finset.sum_eq_single K]
    · have h1 : ∏ j, (if K j then (if K j then (1 : ℝ) else 0) else 1 - (if K j then (1 : ℝ) else 0)) = 1 := Finset.prod_eq_one fun j _ => by
        cases K j <;> simp
      rw [h1]; simp
    · intro K' _ hK
      obtain ⟨j, hj⟩ := Function.ne_iff.1 hK
      have h1 : ∏ j, (if K' j then (if K j then (1 : ℝ) else 0) else 1 - (if K j then (1 : ℝ) else 0)) = 0 := Finset.prod_eq_zero (Finset.mem_univ j) (by
        revert hj
        cases K j <;> cases K' j <;> simp)
      rw [h1]; simp
    · intro h; exact absurd (Finset.mem_univ K) h
  · obtain ⟨g, b, h0, hr, hb, hf, hB⟩ := NeP.swi_parts h
    refine NeP.box_mk w q τ z (fun x ω => multi (fun K => f K ω) x) (fun T x ω => multi (fun K => g T K ω) x) b h0 (fun T x x' ω ω' hω hx => ?_)
      (fun T x ω hx _ => NeP.multi_norm (fun K => hb T K ω) hx) (fun x ω => ?_) hB
    · have e1 : (fun K => g T K ω) = fun K => g T K ω' := funext fun K => hr T K K ω ω' hω fun _ _ => rfl
      show multi (fun K => g T K ω) x = multi (fun K => g T K ω') x'
      rw [e1]
      exact NeP.multi_reads (S := rgt T) (fun K K' hK => hr T K K' ω' ω' (fun _ _ => rfl) hK) hx
    · simp_rw [NeP.multi_eq, hf, Finset.mul_sum]
      exact Finset.sum_comm
  · obtain ⟨g, b, h0, hr, hb, hf, hB⟩ := NeP.swi_parts h
    refine NeP.box_mk w q τ z (fun x ω => multi (fun K => f K ω) x - multi (fun K => f K ω) z) (fun T x ω => multi (fun K => g T K ω) x - multi (fun K => g T K ω) z)
      (fun T => τ * (2 ^ (rgt T).card * b T)) (fun T => mul_nonneg hτ (mul_nonneg (by positivity) (h0 T))) (fun T x x' ω ω' hω hx => ?_)
      (fun T x ω hx hxz => ?_) (fun x ω => ?_) ?_
    · have e1 : (fun K => g T K ω) = fun K => g T K ω' := funext fun K => hr T K K ω ω' hω fun _ _ => rfl
      show multi (fun K => g T K ω) x - multi (fun K => g T K ω) z = multi (fun K => g T K ω') x' - multi (fun K => g T K ω') z
      rw [e1, NeP.multi_reads (S := rgt T) (fun K K' hK => hr T K K' ω' ω' (fun _ _ => rfl) hK) hx]
    · refine (NeP.multi_lip (S := rgt T) (fun K K' hK => hr T K K' ω ω (fun _ _ => rfl) hK) (fun K => hb T K ω) hz hx hxz).trans ?_
      have h5 := NeP.two_mul_le_two_pow (rgt T).card
      calc _ = τ * ((2 * ((rgt T).card : ℝ)) * b T) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h5 (h0 T)) hτ
    · rw [Finset.sum_sub_distrib]
      simp_rw [NeP.multi_eq, hf, Finset.mul_sum]
      rw [Finset.sum_comm, Finset.sum_comm (s := (univ : Finset (J → Bool)))]
    · refine le_trans (Finset.sum_le_sum (g := fun T => τ * (s.wt q (lft T) * w₂.wt q (rgt T) * b T)) fun T _ => ?_) ?_
      · have h5 := hw (rgt T)
        have h6 : 0 ≤ τ * s.wt q (lft T) * b T := mul_nonneg (mul_nonneg hτ (zero_le_one.trans (s.one_le q _))) (h0 T)
        calc _ = τ * s.wt q (lft T) * b T * (2 ^ (rgt T).card * w.wt q (rgt T)) := by ring
          _ ≤ τ * s.wt q (lft T) * b T * w₂.wt q (rgt T) := mul_le_mul_of_nonneg_left h5 h6
          _ = _ := by ring
      · rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left hB hτ

/-! ## from small boxes to the corners -/

section box

/-- Möbius inversion over the subsets. -/
theorem NeP.moebius {J : Type} (U : Finset J) : ∀ g : Finset J → ℂ, ∑ S ∈ U.powerset, ∑ K ∈ S.powerset, (-1 : ℂ) ^ (S.card - K.card) * g K = g U := by
  induction U using Finset.induction_on with
  | empty => intro g; simp
  | insert i U hi ih =>
    intro g
    rw [Finset.sum_powerset_insert hi, ← Finset.sum_add_distrib, ← ih fun K => g (insert i K)]
    refine Finset.sum_congr rfl fun S hS => ?_
    have hiS : i ∉ S := fun h => hi (Finset.mem_powerset.1 hS h)
    rw [Finset.sum_powerset_insert hiS, Finset.card_insert_of_notMem hiS, ← add_assoc]
    have h1 : ∑ K ∈ S.powerset, (-1 : ℂ) ^ (S.card - K.card) * g K + ∑ K ∈ S.powerset, (-1 : ℂ) ^ (S.card + 1 - K.card) * g K = 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun K hK => ?_
      have hc := Finset.card_le_card (Finset.mem_powerset.1 hK)
      have e : S.card + 1 - K.card = (S.card - K.card) + 1 := by omega
      rw [e, pow_succ]; ring
    rw [h1, zero_add]
    refine Finset.sum_congr rfl fun K hK => ?_
    have hiK : i ∉ K := fun h => hiS (Finset.mem_powerset.1 hK h)
    rw [Finset.card_insert_of_notMem hiK, Nat.add_sub_add_right]

variable {Q J : Type} [Fintype J] {s : Sys Q}

/-- the mixed difference over the coordinates in `S` between the points `a` and `b`. -/
def NeP.Mx (F : (J → ℝ) → s.Om → ℂ) (S : Finset J) (a b : J → ℝ) (ω : s.Om) : ℂ :=
  ∑ K ∈ S.powerset, (-1 : ℂ) ^ (S.card - K.card) * F (fun j => if j ∈ K then b j else a j) ω

/-- the indicator: all switches in `S` are on. -/
def NeP.chi (S : Finset J) (κ : J → Bool) : ℂ := if ∀ j ∈ S, κ j = true then 1 else 0

omit [Fintype J] in
/-- the difference in one coordinate. -/
theorem NeP.Mx_one (F : (J → ℝ) → s.Om → ℂ) {S : Finset J} {i : J} (hi : i ∈ S) (a b : J → ℝ) (ω : s.Om) : ∃ φ : ℝ → ℂ, ∀ x y : ℝ,
    NeP.Mx F S (Function.update a i x) (Function.update b i y) ω = φ y - φ x := by
  obtain ⟨R, hiR, rfl⟩ : ∃ R : Finset J, i ∉ R ∧ insert i R = S := ⟨S.erase i, Finset.notMem_erase i S, Finset.insert_erase hi⟩
  refine ⟨fun x => ∑ K ∈ R.powerset, (-1 : ℂ) ^ (R.card - K.card) * F (Function.update (fun j => if j ∈ K then b j else a j) i x) ω, fun x y => ?_⟩
  unfold NeP.Mx
  rw [Finset.sum_powerset_insert hiR, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun K hK => ?_
  have hKR := Finset.mem_powerset.1 hK
  have hiK : i ∉ K := fun h => hiR (hKR h)
  have hc := Finset.card_le_card hKR
  have e1 : (insert i R).card - K.card = (R.card - K.card) + 1 := by rw [Finset.card_insert_of_notMem hiR]; omega
  have e2 : (insert i R).card - (insert i K).card = R.card - K.card := by rw [Finset.card_insert_of_notMem hiR, Finset.card_insert_of_notMem hiK]; omega
  have e3 : (fun j => if j ∈ K then Function.update b i y j else Function.update a i x j) = Function.update (fun j => if j ∈ K then b j else a j) i x := by
    funext j
    by_cases hj : j = i
    · subst hj; simp [hiK]
    · simp [hj]
  have e4 : (fun j => if j ∈ insert i K then Function.update b i y j else Function.update a i x j) = Function.update (fun j => if j ∈ K then b j else a j) i y := by
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj, Finset.mem_insert]
  rw [e1, e2, e3, e4, pow_succ]
  ring

/-- the mixed difference over one cell. -/
theorem NeP.Mx_cell {F : (J → ℝ) → s.Om → ℂ} {w : Wts Q J} {q : Q} {τ B : ℝ} (hτ : 0 ≤ τ)
    (hF : ∀ z : J → ℝ, (∀ j, 0 ≤ z j ∧ z j ≤ 1) → (s.prod (w.box τ z)).NB q (fun ω => F (boxV w τ z ω) (fstO ω)) B) (S : Finset J) (a b : J → ℝ)
    (ha : ∀ j, 0 ≤ a j ∧ a j ≤ 1) (hb : ∀ j, 0 ≤ b j ∧ b j ≤ 1) (hab : ∀ j, |b j - a j| ≤ τ) : s.NB q (NeP.Mx F S a b) (2 ^ S.card * B / w.wt q S) := by
  have h := (prodNB s (w.box τ a) q).2.2.2.2 _ B (hF a ha) S (fun j => (⟨a j, by rw [sub_self, abs_zero]; exact hτ, ha j⟩ : Box τ a j)) (fun j => (⟨b j, hab j, hb j⟩ : Box τ a j))
  refine h.congr fun ω => ?_
  refine Finset.sum_congr rfl fun K _ => ?_
  congr 1
  show F _ ω = F _ ω
  congr 1
  funext j
  show _ = Subtype.val (if j ∈ K then (⟨b j, hab j, hb j⟩ : Box τ a j) else (⟨a j, by rw [sub_self, abs_zero]; exact hτ, ha j⟩ : Box τ a j))
  split_ifs <;> rfl

/-- the mixed difference over the unit cube, from the cells. -/
theorem NeP.Mx_unit {F : (J → ℝ) → s.Om → ℂ} {w : Wts Q J} {q : Q} {n : ℕ} {B : ℝ} (hn : 1 ≤ n)
    (hF : ∀ z : J → ℝ, (∀ j, 0 ≤ z j ∧ z j ≤ 1) → (s.prod (w.box (1 / (n : ℝ)) z)).NB q (fun ω => F (boxV w (1 / (n : ℝ)) z ω) (fstO ω)) B) (S : Finset J) (T : Finset J) :
    T ⊆ S → ∀ a b : J → ℝ, (∀ j ∉ T, (0 ≤ a j ∧ a j ≤ 1) ∧ (0 ≤ b j ∧ b j ≤ 1) ∧ |b j - a j| ≤ 1 / (n : ℝ)) → (∀ j ∈ T, a j = 0 ∧ b j = 1) →
      s.NB q (NeP.Mx F S a b) ((n : ℝ) ^ T.card * (2 ^ S.card * B / w.wt q S)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  induction T using Finset.induction_on with
  | empty =>
    intro _ a b h _
    rw [Finset.card_empty, pow_zero, one_mul]
    exact NeP.Mx_cell (by positivity) hF S a b (fun j => (h j (Finset.notMem_empty j)).1) (fun j => (h j (Finset.notMem_empty j)).2.1) fun j => (h j (Finset.notMem_empty j)).2.2
  | insert i T hi ih =>
    intro hTS a b h1 h2
    have hiS := hTS (Finset.mem_insert_self i T)
    obtain ⟨hai, hbi⟩ := h2 i (Finset.mem_insert_self i T)
    have key := Sys.NB.sum (s := s) (q := q) (Finset.range n) (F := fun m => NeP.Mx F S (Function.update a i ((m : ℝ) / n)) (Function.update b i (((m : ℝ) + 1) / n)))
      (B := fun _ => (n : ℝ) ^ T.card * (2 ^ S.card * B / w.wt q S)) (by
        intro m hm
        have hm1 : (m : ℝ) + 1 ≤ n := by exact_mod_cast Finset.mem_range.1 hm
        have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        refine ih ((Finset.subset_insert _ _).trans hTS) _ _ (fun j hj => ?_) fun j hj => ?_
        · by_cases hji : j = i
          · subst hji
            rw [Function.update_self, Function.update_self]
            refine ⟨⟨by positivity, ?_⟩, ⟨by positivity, ?_⟩, le_of_eq ?_⟩
            · rw [div_le_one hn0]; linarith
            · rw [div_le_one hn0]; exact hm1
            · rw [← sub_div, add_sub_cancel_left, abs_of_nonneg (by positivity)]
          · rw [Function.update_of_ne hji, Function.update_of_ne hji]
            exact h1 j (by rw [Finset.mem_insert, not_or]; exact ⟨hji, hj⟩)
        · have hji : j ≠ i := fun h => hi (h ▸ hj)
          rw [Function.update_of_ne hji, Function.update_of_ne hji]
          exact h2 j (Finset.mem_insert_of_mem hj))
    refine (key.congr fun ω => ?_).mono (le_of_eq ?_)
    · obtain ⟨φ, hφ⟩ := NeP.Mx_one F hiS a b ω
      have e1 : NeP.Mx F S a b ω = φ 1 - φ 0 := by
        rw [← hφ, ← hai, ← hbi, Function.update_eq_self, Function.update_eq_self]
      rw [e1]
      simp_rw [hφ]
      have h3 := Finset.sum_range_sub (fun m : ℕ => φ ((m : ℝ) / n)) n
      simp only [Nat.cast_zero, zero_div] at h3
      rw [div_self hn0.ne'] at h3
      rw [← h3]
      exact Finset.sum_congr rfl fun m _ => by push_cast; rfl
    · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.card_insert_of_notMem hi, pow_succ]
      ring

end box

theorem boxSwitch : BoxSwitch := by
  intro Q J _ s w w' q n B C hn hC F hF
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hB : 0 ≤ B := (hF (fun _ => 0) fun _ => ⟨le_rfl, zero_le_one⟩).nonneg
  have hD : ∀ S : Finset J, s.NB q (fun ω => ∑ K ∈ S.powerset, (-1 : ℂ) ^ (S.card - K.card) * F (fun j => if j ∈ K then 1 else 0) ω) ((n : ℝ) ^ S.card * (2 ^ S.card * B / w.wt q S)) := by
    intro S
    refine (NeP.Mx_unit hn hF S S subset_rfl (fun _ => 0) (fun j => if j ∈ S then 1 else 0) (fun j hj => ?_) fun j hj => ?_).congr fun ω => ?_
    · simp only [hj]
      refine ⟨⟨le_rfl, zero_le_one⟩, ⟨by simp, by simp⟩, ?_⟩
      simp
    · simp [hj]
    · refine Finset.sum_congr rfl fun K hK => ?_
      congr 2
      funext j
      by_cases hj : j ∈ K
      · simp [hj, Finset.mem_powerset.1 hK hj]
      · simp [hj]
  have hχ : ∀ S : Finset J, w'.swi.NB q (NeP.chi S) (w'.wt q S * 1) := by
    intro S
    refine Sys.NB.of_reads (s := w'.swi) q S zero_le_one (fun κ κ' hκ => ?_) fun κ => ?_
    · by_cases h : ∀ j ∈ S, (κ j : Bool) = true
      · exact (ite_eq_left h).trans (ite_eq_left fun j hj => (hκ j hj).symm.trans (h j hj)).symm
      · exact (ite_eq_right h).trans (ite_eq_right fun h' => h fun j hj => (hκ j hj).trans (h' j hj)).symm
    · unfold NeP.chi
      split_ifs <;> simp
  have key := Sys.NB.sum (s := s.prod w'.swi) (q := q) (Finset.univ : Finset (Finset J)) fun S _ => (NeP.fst_NB (s' := w'.swi) (hD S)).mul (NeP.snd_NB (s := s) (hχ S))
  refine (key.congr fun ω => ?_).mono ?_
  · set U : Finset J := univ.filter fun j => swiV w' ω j = true with hU
    have h1 := NeP.moebius U fun K => F (fun j => if j ∈ K then 1 else 0) (fstO ω)
    have h2 : (fun j => if swiV w' ω j then (1 : ℝ) else 0) = fun j => if j ∈ U then 1 else 0 := by
      funext j; simp [hU]
    show F (fun j => if swiV w' ω j then (1 : ℝ) else 0) (fstO ω) = _
    rw [h2, ← h1]
    have h3 : U.powerset = univ.filter fun S => S ⊆ U := by ext S; simp
    rw [h3, Finset.sum_filter]
    refine Finset.sum_congr rfl fun S _ => ?_
    have h4 : (∀ j ∈ S, (sndO ω : J → Bool) j = true) ↔ S ⊆ U := by
      constructor
      · intro h j hj; rw [hU, Finset.mem_filter]; exact ⟨Finset.mem_univ _, h j hj⟩
      · intro h j hj; exact (Finset.mem_filter.1 (h hj)).2
    by_cases h5 : S ⊆ U
    · have h6 : NeP.chi S (sndO ω : J → Bool) = 1 := ite_eq_left (h4.2 h5)
      exact (ite_eq_left h5).trans ((congrArg (_ * ·) h6).trans (mul_one _)).symm
    · have h6 : NeP.chi S (sndO ω : J → Bool) = 0 := ite_eq_right fun h => h5 (h4.1 h)
      exact (ite_eq_right h5).trans ((congrArg (_ * ·) h6).trans (mul_zero _)).symm
  · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hC hB)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [mul_pow]; ring

/-! ## products of series -/

/-- the product of the series over the labels in `L`. -/
def NeP.PiS (𝕜 : Type) [NormedField 𝕜] (L : Type) [Fintype L] : Prop := ∀ (f : L → ℕ → 𝕜) (a : L → 𝕜), (∀ u, HasSum (f u) (a u)) → (∀ u, Summable fun n => ‖f u n‖) →
    HasSum (fun α : L → ℕ => ∏ u, f u (α u)) (∏ u, a u) ∧ Summable fun α : L → ℕ => ‖∏ u, f u (α u)‖

theorem NeP.piS_equiv {𝕜 : Type} [NormedField 𝕜] {A A' : Type} [Fintype A] [Fintype A'] (e : A ≃ A') (h : NeP.PiS 𝕜 A) : NeP.PiS 𝕜 A' := by
  intro f a hf hn
  obtain ⟨h1, h2⟩ := h (fun u => f (e u)) (fun u => a (e u)) (fun u => hf _) fun u => hn _
  have e1 : ∀ α : A' → ℕ, ∏ u, f (e u) (α (e u)) = ∏ u, f u (α u) := fun α => Equiv.prod_comp e fun u => f u (α u)
  have e2 : ∏ u, a (e u) = ∏ u, a u := Equiv.prod_comp e a
  let E : (A' → ℕ) ≃ (A → ℕ) := Equiv.arrowCongr e.symm (Equiv.refl ℕ)
  have e3 : (fun α : A' → ℕ => ∏ u, f u (α u)) = (fun α : A → ℕ => ∏ u, f (e u) (α u)) ∘ E := funext fun α => (e1 α).symm
  have e4 : (fun α : A' → ℕ => ‖∏ u, f u (α u)‖) = (fun α : A → ℕ => ‖∏ u, f (e u) (α u)‖) ∘ E := funext fun α => congrArg _ (e1 α).symm
  rw [e3, e4, ← e2]
  exact ⟨E.hasSum_iff.2 h1, E.summable_iff.2 h2⟩

theorem NeP.piS_empty (𝕜 : Type) [NormedField 𝕜] : NeP.PiS 𝕜 PEmpty := by
  intro f a _ _
  have h1 : (fun α : PEmpty → ℕ => ∏ u, f u (α u)) = fun _ => 1 := funext fun α => Finset.prod_of_isEmpty _
  rw [h1, Finset.prod_of_isEmpty]
  exact ⟨hasSum_unique _, (hasSum_unique _).summable⟩

/-- the exponents of `Option A`. -/
def NeP.optE (A : Type) : (Option A → ℕ) ≃ ℕ × (A → ℕ) where
  toFun α := (α none, fun u => α (some u))
  invFun x o := Option.elim o x.1 x.2
  left_inv α := funext fun o => by cases o <;> rfl
  right_inv x := rfl

theorem NeP.opt_sum {𝕜 : Type} [NormedField 𝕜] [CompleteSpace 𝕜] {A : Type} [Fintype A] (h : NeP.PiS 𝕜 A) (f : Option A → ℕ → 𝕜) (a : Option A → 𝕜) (hf : ∀ u, HasSum (f u) (a u))
    (hn : ∀ u, Summable fun n => ‖f u n‖) : HasSum (fun x : ℕ × (A → ℕ) => f none x.1 * ∏ u, f (some u) (x.2 u)) (a none * ∏ u, a (some u)) := by
  have h1 := h (fun u => f (some u)) (fun u => a (some u)) (fun u => hf _) fun u => hn _
  have h3 : Summable (fun x : ℕ × (A → ℕ) => f none x.1 * ∏ u, f (some u) (x.2 u)) :=
    summable_mul_of_summable_norm (f := f none) (g := fun α : A → ℕ => ∏ u, f (some u) (α u)) (hn none) h1.2
  exact HasSum.mul (f := f none) (g := fun α : A → ℕ => ∏ u, f (some u) (α u)) (hf none) h1.1 h3

theorem NeP.opt_norm {𝕜 : Type} [NormedField 𝕜] {A : Type} [Fintype A] (h : NeP.PiS 𝕜 A) (f : Option A → ℕ → 𝕜) (a : Option A → 𝕜) (hf : ∀ u, HasSum (f u) (a u))
    (hn : ∀ u, Summable fun n => ‖f u n‖) : Summable (fun x : ℕ × (A → ℕ) => ‖f none x.1 * ∏ u, f (some u) (x.2 u)‖) := by
  have h1 := h (fun u => f (some u)) (fun u => a (some u)) (fun u => hf _) fun u => hn _
  exact Summable.mul_norm (f := f none) (g := fun α : A → ℕ => ∏ u, f (some u) (α u)) (hn none) h1.2

theorem NeP.piS_option {𝕜 : Type} [NormedField 𝕜] [CompleteSpace 𝕜] {A : Type} [Fintype A] (h : NeP.PiS 𝕜 A) : NeP.PiS 𝕜 (Option A) := by
  intro f a hf hn
  have e3 : ∀ α : Option A → ℕ, ∏ u, f u (α u) = f none (α none) * ∏ u, f (some u) (α (some u)) := fun α => Fintype.prod_option fun u => f u (α u)
  rw [Fintype.prod_option]
  simp_rw [e3]
  constructor
  · exact (Equiv.hasSum_iff (f := fun x : ℕ × (A → ℕ) => f none x.1 * ∏ u, f (some u) (x.2 u)) (NeP.optE A)).2 (NeP.opt_sum h f a hf hn)
  · exact (Equiv.summable_iff (f := fun x : ℕ × (A → ℕ) => ‖f none x.1 * ∏ u, f (some u) (x.2 u)‖) (NeP.optE A)).2 (NeP.opt_norm h f a hf hn)

theorem NeP.hasSum_pi {𝕜 : Type} [NormedField 𝕜] [CompleteSpace 𝕜] (L : Type) [Fintype L] : NeP.PiS 𝕜 L :=
  Fintype.induction_empty_option (P := fun L _ => NeP.PiS 𝕜 L) (fun A A' _ e h => by
    let _ : Fintype A := Fintype.ofEquiv A' e.symm
    exact NeP.piS_equiv e h) (NeP.piS_empty 𝕜) (fun A _ h => NeP.piS_option h) L

/-! ## averages over circles -/

section circ

variable {L : Type}

/-- the average over the angle `u`. -/
def NeP.av1 (u : L) (H : (L → ℝ) → ℂ) : (L → ℝ) → ℂ := fun θ => ((2 * Real.pi)⁻¹ : ℂ) * ∫ t in (0 : ℝ)..(2 * Real.pi), H (Function.update θ u t)

/-- the average over the angles in a list. -/
def NeP.avL : List L → ((L → ℝ) → ℂ) → (L → ℝ) → ℂ
  | [], H => H
  | u :: l, H => NeP.avL l (NeP.av1 u H)

theorem NeP.av1_cont (u : L) {H : (L → ℝ) → ℂ} (hH : Continuous H) : Continuous (NeP.av1 u H) := by
  refine continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ _ _)
  exact hH.comp (continuous_fst.update u continuous_snd)

theorem NeP.slice_cont (u : L) {H : (L → ℝ) → ℂ} (hH : Continuous H) (θ : L → ℝ) : Continuous fun t : ℝ => H (Function.update θ u t) :=
  hH.comp (continuous_const.update u continuous_id)

theorem NeP.av1_const_mul (u : L) (c : ℂ) (H : (L → ℝ) → ℂ) : NeP.av1 u (fun θ => c * H θ) = fun θ => c * NeP.av1 u H θ := by
  funext θ
  unfold NeP.av1
  rw [intervalIntegral.integral_const_mul]
  ring

theorem NeP.av1_sum (u : L) {ι : Type} (J : Finset ι) {H : ι → (L → ℝ) → ℂ} (hH : ∀ i ∈ J, Continuous (H i)) : NeP.av1 u (fun θ => ∑ i ∈ J, H i θ) = fun θ => ∑ i ∈ J, NeP.av1 u (H i) θ := by
  funext θ
  unfold NeP.av1
  rw [intervalIntegral.integral_finsetSum fun i hi => (NeP.slice_cont u (hH i hi) θ).intervalIntegrable _ _, Finset.mul_sum]

theorem NeP.av1_norm (u : L) {H : (L → ℝ) → ℂ} {M : ℝ} (hM : ∀ θ, ‖H θ‖ ≤ M) (θ : L → ℝ) : ‖NeP.av1 u H θ‖ ≤ M := by
  have hpi : 0 < 2 * Real.pi := by positivity
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2 * Real.pi) (f := fun t => H (Function.update θ u t)) (C := M) fun t _ => hM _
  rw [sub_zero, abs_of_pos hpi] at h
  unfold NeP.av1
  rw [norm_mul]
  have e : ‖((2 * Real.pi)⁻¹ : ℂ)‖ = (2 * Real.pi)⁻¹ := by
    have : ((2 * Real.pi)⁻¹ : ℂ) = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [e]
  calc _ ≤ (2 * Real.pi)⁻¹ * (M * (2 * Real.pi)) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = M := by field_simp

theorem NeP.av1_hasSum (u : L) {ι : Type} [Countable ι] {H : ι → (L → ℝ) → ℂ} {H0 : (L → ℝ) → ℂ} {m : ι → ℝ} (hc : ∀ a, Continuous (H a)) (hm : ∀ a θ, ‖H a θ‖ ≤ m a) (hs : Summable m)
    (h : ∀ θ, HasSum (fun a => H a θ) (H0 θ)) (θ : L → ℝ) : HasSum (fun a => NeP.av1 u (H a) θ) (NeP.av1 u H0 θ) := by
  refine HasSum.mul_left _ ?_
  exact intervalIntegral.hasSum_integral_of_dominated_convergence (fun a _ => m a) (fun a => (NeP.slice_cont u (hc a) θ).aestronglyMeasurable)
    (fun a => Filter.Eventually.of_forall fun t _ => hm a _) (Filter.Eventually.of_forall fun t _ => hs) intervalIntegrable_const (Filter.Eventually.of_forall fun t _ => h _)

theorem NeP.avL_const_mul (l : List L) (c : ℂ) : ∀ H : (L → ℝ) → ℂ, NeP.avL l (fun θ => c * H θ) = fun θ => c * NeP.avL l H θ := by
  induction l with
  | nil => intro H; rfl
  | cons u l ih => intro H; show NeP.avL l (NeP.av1 u fun θ => c * H θ) = _; rw [NeP.av1_const_mul, ih]; rfl

theorem NeP.avL_sum (l : List L) {ι : Type} (J : Finset ι) : ∀ {H : ι → (L → ℝ) → ℂ}, (∀ i ∈ J, Continuous (H i)) → NeP.avL l (fun θ => ∑ i ∈ J, H i θ) = fun θ => ∑ i ∈ J, NeP.avL l (H i) θ := by
  induction l with
  | nil => intro H _; rfl
  | cons u l ih => intro H hH; show NeP.avL l (NeP.av1 u fun θ => ∑ i ∈ J, H i θ) = _; rw [NeP.av1_sum u J hH, ih fun i hi => NeP.av1_cont u (hH i hi)]; rfl

theorem NeP.avL_hasSum (l : List L) {ι : Type} [Countable ι] {m : ι → ℝ} (hs : Summable m) : ∀ {H : ι → (L → ℝ) → ℂ} {H0 : (L → ℝ) → ℂ}, (∀ a, Continuous (H a)) → (∀ a θ, ‖H a θ‖ ≤ m a) →
    (∀ θ, HasSum (fun a => H a θ) (H0 θ)) → ∀ θ, HasSum (fun a => NeP.avL l (H a) θ) (NeP.avL l H0 θ) := by
  induction l with
  | nil => intro H H0 _ _ h; exact h
  | cons u l ih => intro H H0 hc hm h; exact ih (fun a => NeP.av1_cont u (hc a)) (fun a => NeP.av1_norm u (hm a)) (NeP.av1_hasSum u hc hm hs h)

/-- averages keep the norms. -/
theorem NeP.av1_NB {Q : Type} {s : Sys Q} {q : Q} (u : L) {F : (L → ℝ) → s.Om → ℂ} {B : ℝ} (hc : ∀ ω, Continuous fun θ => F θ ω) (h : ∀ θ, s.NB q (F θ) B) (θ : L → ℝ) :
    s.NB q (fun ω => NeP.av1 u (fun θ => F θ ω) θ) B := by
  have hpi : 0 < 2 * Real.pi := by positivity
  have h1 := ToP.NB_int (s := s) (q := q) (fun t => F (Function.update θ u t)) (fun _ => B) 0 (2 * Real.pi) hpi.le (fun ω => (NeP.slice_cont u (hc ω) θ).continuousOn) continuousOn_const fun t _ => h _
  refine (h1.const_mul ((2 * Real.pi)⁻¹ : ℂ)).mono (le_of_eq ?_)
  have e : ‖((2 * Real.pi)⁻¹ : ℂ)‖ = (2 * Real.pi)⁻¹ := by
    have : ((2 * Real.pi)⁻¹ : ℂ) = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [e, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  field_simp

theorem NeP.avL_NB {Q : Type} {s : Sys Q} {q : Q} {B : ℝ} (l : List L) : ∀ {F : (L → ℝ) → s.Om → ℂ}, (∀ ω, Continuous fun θ => F θ ω) → (∀ θ, s.NB q (F θ) B) → ∀ θ : L → ℝ,
    s.NB q (fun ω => NeP.avL l (fun θ => F θ ω) θ) B := by
  induction l with
  | nil => intro F _ h θ; exact h θ
  | cons u l ih =>
    intro F hc h θ
    exact ih (F := fun θ ω => NeP.av1 u (fun θ => F θ ω) θ) (fun ω => NeP.av1_cont u (hc ω)) (fun θ => NeP.av1_NB u hc h θ) θ

theorem NeP.avL_zero (l : List L) : NeP.avL l (fun _ => 0) = fun _ => 0 := by
  have h := NeP.avL_const_mul l 0 fun _ => 0
  simpa using h

/-- the average of a negative power is zero. -/
theorem NeP.circ_zero {R' : ℝ} {k : ℕ} (hR : R' ≠ 0) (hk : k ≠ 0) : ∫ t in (0 : ℝ)..(2 * Real.pi), ((circleMap 0 R' t)⁻¹) ^ k = 0 := by
  have h := circleIntegral.integral_sub_zpow_of_ne (n := -(k : ℤ) - 1) (by omega) 0 0 R'
  unfold circleIntegral at h
  have e : ∀ t : ℝ, deriv (circleMap 0 R') t • (circleMap 0 R' t - 0) ^ (-(k : ℤ) - 1) = Complex.I * ((circleMap 0 R' t)⁻¹) ^ k := by
    intro t
    have hz : circleMap 0 R' t ≠ 0 := circleMap_ne_center hR
    rw [deriv_circleMap, sub_zero, smul_eq_mul, zpow_sub₀ hz, zpow_one, zpow_neg, zpow_natCast, inv_pow]
    field_simp
  simp_rw [e] at h
  rw [intervalIntegral.integral_const_mul] at h
  exact (mul_eq_zero.1 h).resolve_left Complex.I_ne_zero

/-- the average of a function that does not see the angle `u`, times a negative power of the point on the circle `u`, is zero. -/
theorem NeP.avL_vanish {R' : ℝ} {k : ℕ} (hR : R' ≠ 0) (hk : k ≠ 0) (u : L) (l : List L) (hu : u ∈ l) : ∀ G : (L → ℝ) → ℂ, (∀ θ t, G (Function.update θ u t) = G θ) →
    NeP.avL l (fun θ => G θ * ((circleMap 0 R' (θ u))⁻¹) ^ k) = fun _ => 0 := by
  induction l with
  | nil => exact absurd hu List.not_mem_nil
  | cons v l ih =>
    intro G hG
    show NeP.avL l (NeP.av1 v fun θ => G θ * ((circleMap 0 R' (θ u))⁻¹) ^ k) = _
    by_cases huv : v = u
    · subst huv
      have h1 : NeP.av1 v (fun θ => G θ * ((circleMap 0 R' (θ v))⁻¹) ^ k) = fun _ => 0 := by
        funext θ
        unfold NeP.av1
        simp_rw [hG, Function.update_self]
        rw [intervalIntegral.integral_const_mul, NeP.circ_zero hR hk]
        simp
      rw [h1, NeP.avL_zero]
    · have h1 : NeP.av1 v (fun θ => G θ * ((circleMap 0 R' (θ u))⁻¹) ^ k) = fun θ => NeP.av1 v G θ * ((circleMap 0 R' (θ u))⁻¹) ^ k := by
        funext θ
        unfold NeP.av1
        simp_rw [Function.update_of_ne (Ne.symm huv)]
        rw [intervalIntegral.integral_mul_const]
        ring
      rw [h1]
      refine ih ((List.mem_cons.1 hu).resolve_left (Ne.symm huv)) _ fun θ t => ?_
      unfold NeP.av1
      simp_rw [Function.update_comm (Ne.symm huv), hG]

/-- the Cauchy formula in one variable. -/
theorem NeP.cauchy1 {g : ℂ → ℂ} {R' : ℝ} (hg : DiffContOnCl ℂ g (Metric.ball 0 R')) {y : ℂ} (hy : ‖y‖ < R') :
    ((2 * Real.pi)⁻¹ : ℂ) * ∫ t in (0 : ℝ)..(2 * Real.pi), g (circleMap 0 R' t) * (circleMap 0 R' t / (circleMap 0 R' t - y)) = g y := by
  have h := hg.circleIntegral_sub_inv_smul (w := y) (by simpa using hy)
  unfold circleIntegral at h
  have e : ∀ t : ℝ, deriv (circleMap 0 R') t • ((circleMap 0 R' t - y)⁻¹ • g (circleMap 0 R' t)) = Complex.I * (g (circleMap 0 R' t) * (circleMap 0 R' t / (circleMap 0 R' t - y))) := by
    intro t
    rw [deriv_circleMap, smul_eq_mul, smul_eq_mul]
    ring
  simp_rw [e] at h
  rw [intervalIntegral.integral_const_mul, smul_eq_mul] at h
  have h2 : ∫ t in (0 : ℝ)..(2 * Real.pi), g (circleMap 0 R' t) * (circleMap 0 R' t / (circleMap 0 R' t - y)) = 2 * Real.pi * g y :=
    mul_left_cancel₀ Complex.I_ne_zero (h.trans (by ring))
  rw [h2]
  have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp

variable [Fintype L]

/-- the Cauchy formula, one variable after the other. -/
theorem NeP.cauchyL {F : (L → ℂ) → ℂ} {R R' : ℝ} (hF : DifferentiableOn ℂ F (Metric.ball 0 R)) (hR : 0 < R') (hRR : R' < R) {y : L → ℂ} (hy : ∀ u, ‖y u‖ < R') (l : List L) (hl : l.Nodup) :
    NeP.avL l (fun θ => F (fun u => if u ∈ l then circleMap 0 R' (θ u) else y u) * ∏ u ∈ l.toFinset, circleMap 0 R' (θ u) / (circleMap 0 R' (θ u) - y u)) = fun _ => F y := by
  induction l with
  | nil => funext θ; show F _ * _ = _; simp
  | cons v l ih =>
    rw [List.nodup_cons] at hl
    refine Eq.trans ?_ (ih hl.2)
    show NeP.avL l (NeP.av1 v _) = _
    congr 1
    funext θ
    set p : L → ℂ := fun u => if u ∈ l then circleMap 0 R' (θ u) else y u with hp
    have hpv : p v = y v := by rw [hp]; exact ite_eq_right hl.1
    have hpn : ∀ u, ‖p u‖ < R := fun u => by
      rw [hp]
      show ‖(if u ∈ l then circleMap 0 R' (θ u) else y u)‖ < R
      split_ifs
      · rw [norm_circleMap_zero, abs_of_pos hR]; exact hRR
      · exact (hy u).trans hRR
    have hg : DiffContOnCl ℂ (fun x => F (Function.update p v x)) (Metric.ball 0 R') := by
      refine DifferentiableOn.diffContOnCl_ball (U := Metric.ball 0 R) ?_ (Metric.closedBall_subset_ball hRR)
      refine hF.comp (fun x _ => ((hasFDerivAt_update (𝕜 := ℂ) p x).differentiableAt).differentiableWithinAt) fun x hx => ?_
      rw [mem_ball_zero_iff] at hx ⊢
      rw [pi_norm_lt_iff (hR.trans hRR)]
      intro u
      by_cases h : u = v
      · subst h; rw [Function.update_self]; exact hx
      · rw [Function.update_of_ne h]; exact hpn u
    have h1 := NeP.cauchy1 hg (hy v)
    have h2 : Function.update p v (y v) = p := by rw [← hpv, Function.update_eq_self]
    rw [h2] at h1
    unfold NeP.av1
    have h3 : ∀ t : ℝ, F (fun u => if u ∈ v :: l then circleMap 0 R' (Function.update θ v t u) else y u) *
        ∏ u ∈ (v :: l).toFinset, circleMap 0 R' (Function.update θ v t u) / (circleMap 0 R' (Function.update θ v t u) - y u) =
        (F (Function.update p v (circleMap 0 R' t)) * (circleMap 0 R' t / (circleMap 0 R' t - y v))) * ∏ u ∈ l.toFinset, circleMap 0 R' (θ u) / (circleMap 0 R' (θ u) - y u) := by
      intro t
      have e1 : (fun u => if u ∈ v :: l then circleMap 0 R' (Function.update θ v t u) else y u) = Function.update p v (circleMap 0 R' t) := by
        funext u
        by_cases h : u = v
        · subst h; simp
        · simp [h, hp, List.mem_cons]
      rw [e1, List.toFinset_cons, Finset.prod_insert (by rw [List.mem_toFinset]; exact hl.1), Function.update_self]
      have e2 : ∏ u ∈ l.toFinset, circleMap 0 R' (Function.update θ v t u) / (circleMap 0 R' (Function.update θ v t u) - y u) = ∏ u ∈ l.toFinset, circleMap 0 R' (θ u) / (circleMap 0 R' (θ u) - y u) := by
        refine Finset.prod_congr rfl fun u hu => ?_
        have h : u ≠ v := fun h => hl.1 (h ▸ List.mem_toFinset.1 hu)
        rw [Function.update_of_ne h]
      rw [e2]; ring
    simp_rw [h3]
    rw [intervalIntegral.integral_mul_const, ← mul_assoc, h1]

end circ

/-! ## Taylor coefficients -/

section taylor

variable {L : Type} [Fintype L]

/-- the point on the torus at the labels in `A`, zero at the others. -/
def NeP.pt (R' : ℝ) (A : Finset L) (θ : L → ℝ) : L → ℂ := fun u => if u ∈ A then circleMap 0 R' (θ u) else 0

/-- the negative powers on the torus. -/
def NeP.mono (R' : ℝ) (α : L → ℕ) (θ : L → ℝ) : ℂ := ∏ u, ((circleMap 0 R' (θ u))⁻¹) ^ α u

/-- the Taylor coefficient as an average over the torus. -/
def NeP.cf (F : (L → ℂ) → ℂ) (R' : ℝ) (α : L → ℕ) : ℂ := NeP.avL (univ : Finset L).toList (fun θ => F (NeP.pt R' univ θ) * NeP.mono R' α θ) 0

theorem NeP.pt_cont {F : (L → ℂ) → ℂ} {R R' : ℝ} (hF : DifferentiableOn ℂ F (Metric.ball 0 R)) (hR : 0 < R') (hRR : R' < R) (A : Finset L) : Continuous fun θ => F (NeP.pt R' A θ) := by
  refine hF.continuousOn.comp_continuous (continuous_pi fun u => ?_) fun θ => ?_
  · unfold NeP.pt
    split_ifs
    · exact (continuous_circleMap 0 R').comp (continuous_apply u)
    · exact continuous_const
  · rw [mem_ball_zero_iff, pi_norm_lt_iff (hR.trans hRR)]
    intro u
    unfold NeP.pt
    split_ifs
    · rw [norm_circleMap_zero, abs_of_pos hR]; exact hRR
    · rw [norm_zero]; exact hR.trans hRR

theorem NeP.mono_cont {R' : ℝ} (hR : 0 < R') (α : L → ℕ) : Continuous (NeP.mono R' α) := by
  refine continuous_finsetProd _ fun u _ => Continuous.pow (Continuous.inv₀ ((continuous_circleMap 0 R').comp (continuous_apply u)) fun θ => circleMap_ne_center hR.ne') _

theorem NeP.mono_norm {R' : ℝ} (hR : 0 < R') (α : L → ℕ) (θ : L → ℝ) : ‖NeP.mono R' α θ‖ = (R' ^ ∑ u, α u)⁻¹ := by
  unfold NeP.mono
  rw [norm_prod]
  have : ∀ u, ‖((circleMap 0 R' (θ u))⁻¹) ^ α u‖ = (R'⁻¹) ^ α u := fun u => by rw [norm_pow, norm_inv, norm_circleMap_zero, abs_of_pos hR]
  simp_rw [this]
  rw [Finset.prod_pow_eq_pow_sum, inv_pow]

theorem NeP.cf_hasSum {F : (L → ℂ) → ℂ} {R R' M : ℝ} (hF : DifferentiableOn ℂ F (Metric.ball 0 R)) (hR : 0 < R') (hRR : R' < R) (hM : ∀ θ, ‖F (NeP.pt R' univ θ)‖ ≤ M)
    {y : L → ℂ} (hy : ∀ u, ‖y u‖ < R') : HasSum (fun α : L → ℕ => NeP.cf F R' α * ∏ u, y u ^ α u) (F y) := by
  have hρ0 : ∀ u, 0 ≤ ‖y u‖ / R' := fun u => div_nonneg (norm_nonneg _) hR.le
  have hρ1 : ∀ u, ‖y u‖ / R' < 1 := fun u => (div_lt_one hR).2 (hy u)
  have hz : ∀ t, circleMap 0 R' t ≠ 0 := fun t => circleMap_ne_center hR.ne'
  have hs : Summable fun α : L → ℕ => M * ∏ u, (‖y u‖ / R') ^ α u := by
    refine Summable.mul_left _ (NeP.hasSum_pi (𝕜 := ℝ) L (fun u n => (‖y u‖ / R') ^ n) (fun u => (1 - ‖y u‖ / R')⁻¹) (fun u => hasSum_geometric_of_lt_one (hρ0 u) (hρ1 u)) fun u => ?_).1.summable
    refine (summable_geometric_of_lt_one (hρ0 u) (hρ1 u)).congr fun n => ?_
    rw [Real.norm_of_nonneg (pow_nonneg (hρ0 u) n)]
  have key := NeP.avL_hasSum (univ : Finset L).toList hs (H := fun α θ => (∏ u, y u ^ α u) * (F (NeP.pt R' univ θ) * NeP.mono R' α θ))
    (H0 := fun θ => F (NeP.pt R' univ θ) * ∏ u, circleMap 0 R' (θ u) / (circleMap 0 R' (θ u) - y u)) (fun α => continuous_const.mul ((NeP.pt_cont hF hR hRR univ).mul (NeP.mono_cont hR α)))
    (fun α θ => by
      rw [norm_mul, norm_mul, NeP.mono_norm hR, norm_prod]
      have e : ∏ u, (‖y u‖ / R') ^ α u = (∏ u, ‖y u ^ α u‖) * (R' ^ ∑ u, α u)⁻¹ := by
        simp_rw [div_pow, norm_pow]
        rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, div_eq_mul_inv]
      rw [e]
      have h1 : 0 ≤ (∏ u, ‖y u ^ α u‖) * (R' ^ ∑ u, α u)⁻¹ := mul_nonneg (Finset.prod_nonneg fun u _ => norm_nonneg _) (by positivity)
      calc _ = ‖F (NeP.pt R' univ θ)‖ * ((∏ u, ‖y u ^ α u‖) * (R' ^ ∑ u, α u)⁻¹) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (hM θ) h1)
    (fun θ => by
      have hr : ∀ u, ‖y u / circleMap 0 R' (θ u)‖ < 1 := fun u => by
        rw [norm_div, norm_circleMap_zero, abs_of_pos hR]; exact hρ1 u
      have h1 := (NeP.hasSum_pi (𝕜 := ℂ) L (fun u n => (y u / circleMap 0 R' (θ u)) ^ n) (fun u => (1 - y u / circleMap 0 R' (θ u))⁻¹) (fun u => hasSum_geometric_of_norm_lt_one (hr u)) fun u => ?_).1
      · have h2 := h1.mul_left (F (NeP.pt R' univ θ))
        have e1 : ∀ u, (1 - y u / circleMap 0 R' (θ u))⁻¹ = circleMap 0 R' (θ u) / (circleMap 0 R' (θ u) - y u) := fun u => by
          have h3 : circleMap 0 R' (θ u) ≠ 0 := hz _
          have h4 : circleMap 0 R' (θ u) - y u ≠ 0 := fun h => by
            have h5 := hy u
            rw [← sub_eq_zero.1 h, norm_circleMap_zero, abs_of_pos hR] at h5
            exact lt_irrefl _ h5
          rw [one_sub_div h3, inv_div]
        have e2 : ∀ α : L → ℕ, F (NeP.pt R' univ θ) * ∏ u, (y u / circleMap 0 R' (θ u)) ^ α u = (∏ u, y u ^ α u) * (F (NeP.pt R' univ θ) * NeP.mono R' α θ) := fun α => by
          unfold NeP.mono
          have : ∏ u, (y u / circleMap 0 R' (θ u)) ^ α u = (∏ u, y u ^ α u) * ∏ u, ((circleMap 0 R' (θ u))⁻¹) ^ α u := by
            rw [← Finset.prod_mul_distrib]
            exact Finset.prod_congr rfl fun u _ => by rw [div_eq_mul_inv, mul_pow]
          rw [this]; ring
        simp_rw [e1, e2] at h2
        exact h2
      · refine (summable_geometric_of_lt_one (norm_nonneg _) (hr u)).congr fun n => ?_
        rw [norm_pow]) 0
  have h0 : NeP.avL (univ : Finset L).toList (fun θ => F (NeP.pt R' univ θ) * ∏ u, circleMap 0 R' (θ u) / (circleMap 0 R' (θ u) - y u)) = fun _ => F y := by
    have h := NeP.cauchyL hF hR hRR hy (univ : Finset L).toList (Finset.nodup_toList _)
    rw [Finset.toList_toFinset] at h
    rw [← h]
    congr 1
    funext θ
    congr 2
    funext u
    simp [NeP.pt]
  rw [h0] at key
  refine key.congr_fun fun α => ?_
  rw [NeP.avL_const_mul, mul_comm]
  rfl

/-- the coefficient sees only the mixed difference over the labels with a positive exponent. -/
theorem NeP.cf_alt {F : (L → ℂ) → ℂ} {R R' : ℝ} (hF : DifferentiableOn ℂ F (Metric.ball 0 R)) (hR : 0 < R') (hRR : R' < R) (α : L → ℕ) (S : Finset L) (hS : ∀ u ∈ S, α u ≠ 0) :
    NeP.cf F R' α = NeP.avL (univ : Finset L).toList (fun θ => (∑ S' ∈ S.powerset, (-1 : ℂ) ^ (S.card - S'.card) * F (NeP.pt R' (S' ∪ (univ \ S)) θ)) * NeP.mono R' α θ) 0 := by
  have e1 : (fun θ => (∑ S' ∈ S.powerset, (-1 : ℂ) ^ (S.card - S'.card) * F (NeP.pt R' (S' ∪ (univ \ S)) θ)) * NeP.mono R' α θ) =
      fun θ => ∑ S' ∈ S.powerset, (-1 : ℂ) ^ (S.card - S'.card) * F (NeP.pt R' (S' ∪ (univ \ S)) θ) * NeP.mono R' α θ := funext fun θ => Finset.sum_mul _ _ _
  rw [e1, NeP.avL_sum _ S.powerset (H := fun S' θ => (-1 : ℂ) ^ (S.card - S'.card) * F (NeP.pt R' (S' ∪ (univ \ S)) θ) * NeP.mono R' α θ)
    fun S' _ => (continuous_const.mul (NeP.pt_cont hF hR hRR _)).mul (NeP.mono_cont hR α)]
  show _ = ∑ S' ∈ S.powerset, _
  rw [Finset.sum_eq_single S]
  · unfold NeP.cf
    congr 1
    funext θ
    rw [Nat.sub_self, pow_zero, one_mul, Finset.union_sdiff_of_subset (Finset.subset_univ S)]
  · intro S' hS' hne
    have hS1 := Finset.mem_powerset.1 hS'
    obtain ⟨u, huS, huS'⟩ : ∃ u ∈ S, u ∉ S' := by
      by_contra h
      push Not at h
      exact hne (Finset.Subset.antisymm hS1 h)
    have hu : u ∉ S' ∪ (univ \ S) := by simp [huS, huS']
    have h1 := NeP.avL_vanish hR.ne' (hS u huS) u (univ : Finset L).toList (Finset.mem_toList.2 (Finset.mem_univ u))
      (fun θ => (-1 : ℂ) ^ (S.card - S'.card) * F (NeP.pt R' (S' ∪ (univ \ S)) θ) * ∏ v ∈ univ.erase u, ((circleMap 0 R' (θ v))⁻¹) ^ α v) fun θ t => by
        have e2 : NeP.pt R' (S' ∪ (univ \ S)) (Function.update θ u t) = NeP.pt R' (S' ∪ (univ \ S)) θ := by
          funext v
          unfold NeP.pt
          split_ifs with hv
          · have hvu : v ≠ u := fun h => hu (h ▸ hv)
            rw [Function.update_of_ne hvu]
          · rfl
        have e3 : ∏ v ∈ univ.erase u, ((circleMap 0 R' (Function.update θ u t v))⁻¹) ^ α v = ∏ v ∈ univ.erase u, ((circleMap 0 R' (θ v))⁻¹) ^ α v :=
          Finset.prod_congr rfl fun v hv => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hv)]
        show _ * F (NeP.pt R' (S' ∪ (univ \ S)) (Function.update θ u t)) * _ = _
        rw [e2, e3]
    have h2 : (fun θ => (-1 : ℂ) ^ (S.card - S'.card) * F (NeP.pt R' (S' ∪ (univ \ S)) θ) * NeP.mono R' α θ) =
        fun θ => (-1 : ℂ) ^ (S.card - S'.card) * F (NeP.pt R' (S' ∪ (univ \ S)) θ) * (∏ v ∈ univ.erase u, ((circleMap 0 R' (θ v))⁻¹) ^ α v) * ((circleMap 0 R' (θ u))⁻¹) ^ α u := by
      funext θ
      unfold NeP.mono
      rw [← Finset.prod_erase_mul univ _ (Finset.mem_univ u), mul_assoc, mul_assoc, mul_assoc]
    rw [h2, h1]
  · intro h; exact absurd (Finset.mem_powerset_self S) h

/-- the point on the unit circle, and the centre of the disc. -/
def NeP.dE (t : ℝ) : Disc := ⟨Complex.exp (t * Complex.I), (Complex.norm_exp_ofReal_mul_I t).le⟩
def NeP.d0 : Disc := ⟨0, by rw [norm_zero]; exact zero_le_one⟩

variable {Q : Type} {s : Sys Q} {w : Wts Q L} {q : Q} {R R' B : ℝ}

theorem NeP.torus_norm {F : (L → ℂ) → s.Om → ℂ} (hB : (s.prod w.discs).NB q (fun ω => F (discV w R' ω) (fstO ω)) B) (ω : s.Om) (θ : L → ℝ) : ‖F (NeP.pt R' univ θ) ω‖ ≤ B := by
  have h := hB.norm_le (pairO (s' := w.discs) ω fun u : L => NeP.dE (θ u))
  have e : discV w R' (pairO (s' := w.discs) ω fun u : L => NeP.dE (θ u)) = NeP.pt R' univ θ := by
    funext u
    show (R' : ℂ) * Complex.exp (θ u * Complex.I) = NeP.pt R' univ θ u
    simp [NeP.pt, circleMap_zero]
  have h' : ‖F (discV w R' (pairO (s' := w.discs) ω fun u : L => NeP.dE (θ u))) ω‖ ≤ B := h
  rwa [e] at h'

theorem NeP.torus_mixed {F : (L → ℂ) → s.Om → ℂ} (hB : (s.prod w.discs).NB q (fun ω => F (discV w R' ω) (fstO ω)) B) (S : Finset L) (θ : L → ℝ) :
    s.NB q (fun ω => ∑ S' ∈ S.powerset, (-1 : ℂ) ^ (S.card - S'.card) * F (NeP.pt R' (S' ∪ (univ \ S)) θ) ω) (2 ^ S.card * B / w.wt q S) := by
  have h := (prodNB s w.discs q).2.2.2.2 _ B hB S (fun u : L => if u ∈ S then NeP.d0 else NeP.dE (θ u)) (fun u : L => NeP.dE (θ u))
  refine h.congr fun ω => Finset.sum_congr rfl fun S' hS' => ?_
  have hS1 := Finset.mem_powerset.1 hS'
  congr 1
  show F _ ω = F _ ω
  congr 1
  funext u
  show NeP.pt R' (S' ∪ (univ \ S)) θ u = (R' : ℂ) * Subtype.val (if u ∈ S' then NeP.dE (θ u) else if u ∈ S then NeP.d0 else NeP.dE (θ u))
  by_cases h1 : u ∈ S'
  · simp [NeP.pt, h1, circleMap_zero, NeP.dE]
  · by_cases h2 : u ∈ S
    · simp [NeP.pt, h1, h2, NeP.d0]
    · simp [NeP.pt, h1, h2, circleMap_zero, NeP.dE]

end taylor

theorem taylorNB : TaylorNB := by
  intro Q L _ s w q R R' B hR hRR F hF hB
  have hsum : ∀ y : L → ℂ, (∀ u, ‖y u‖ < R') → ∀ ω, HasSum (fun α : L → ℕ => NeP.cf (fun y => F y ω) R' α * ∏ u, y u ^ α u) (F y ω) := fun y hy ω =>
    NeP.cf_hasSum (hF ω) hR hRR (NeP.torus_norm hB ω) hy
  refine ⟨fun α ω => NeP.cf (fun y => F y ω) R' α, fun ω => ?_, fun α => ?_, hsum⟩
  · have h1 := hsum 0 (fun u => by rw [Pi.zero_apply, norm_zero]; exact hR) ω
    have h2 := hasSum_single (f := fun α : L → ℕ => NeP.cf (fun y => F y ω) R' α * ∏ u, (0 : L → ℂ) u ^ α u) (fun _ => 0) fun α hα => by
      obtain ⟨u, hu⟩ := Function.ne_iff.1 hα
      rw [Finset.prod_eq_zero (Finset.mem_univ u) (by rw [Pi.zero_apply, zero_pow hu]), mul_zero]
    have h3 := h2.unique h1
    simpa using h3
  · set S : Finset L := univ.filter fun u => α u ≠ 0 with hS
    have hw : 0 < w.wt q S := zero_lt_one.trans_le (w.one_le q S)
    have h1 := NeP.avL_NB (s := s) (q := q) (univ : Finset L).toList (F := fun θ ω => (∑ S' ∈ S.powerset, (-1 : ℂ) ^ (S.card - S'.card) * F (NeP.pt R' (S' ∪ (univ \ S)) θ) ω) * NeP.mono R' α θ)
      (B := 2 ^ S.card * B / (R' ^ (∑ u, α u) * w.wt q S)) (fun ω => (continuous_finsetSum _ fun S' _ => continuous_const.mul (NeP.pt_cont (hF ω) hR hRR _)).mul (NeP.mono_cont hR α)) (fun θ => by
        refine (((NeP.torus_mixed hB S θ).const_mul (NeP.mono R' α θ)).congr fun ω => mul_comm _ _).mono (le_of_eq ?_)
        rw [NeP.mono_norm hR]
        field_simp) 0
    refine h1.congr fun ω => ?_
    exact NeP.cf_alt (hF ω) hR hRR α S fun u hu => (Finset.mem_filter.1 hu).2

/-! ## the Schwarz lemma -/

/-- a convergent series in the norms, over a countable set of labels. -/
theorem NeP.NB_hasSum {Q ι : Type} [Countable ι] {s : Sys Q} {q : Q} {F : ι → s.Om → ℂ} {G : s.Om → ℂ} {b : ι → ℝ} {B : ℝ} (h : ∀ i, s.NB q (F i) (b i)) (hF : ∀ ω, HasSum (fun i => F i ω) (G ω))
    (hb : HasSum b B) : s.NB q G B := by
  obtain ⟨x, hx⟩ := (Filter.atTop : Filter (Finset ι)).exists_seq_tendsto
  exact ToP.NB_lim (F := fun n ω => ∑ i ∈ x n, F i ω) (B := fun n => ∑ i ∈ x n, b i) (fun n => Sys.NB.sum (x n) fun i _ => h i) (fun ω => (hF ω).comp hx) (hb.comp hx)

/-- the mixed difference of a monomial. -/
theorem NeP.alt_mono {L : Type} [Fintype L] (S : Finset L) (α : L → ℕ) (y : L → ℂ) {r : ℝ} (hy : ∀ u, ‖y u‖ ≤ r) :
    ((¬ ∀ u, α u ≠ 0 ↔ u ∈ S) → ∑ S' ∈ S.powerset, (-1 : ℂ) ^ (S.card - S'.card) * ∏ u, (if u ∈ S' then y u else 0) ^ α u = 0) ∧
    ((∀ u, α u ≠ 0 ↔ u ∈ S) → ‖∑ S' ∈ S.powerset, (-1 : ℂ) ^ (S.card - S'.card) * ∏ u, (if u ∈ S' then y u else 0) ^ α u‖ ≤ r ^ ∑ u, α u) := by
  constructor
  · intro h
    push Not at h
    obtain ⟨u, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := h
    · refine Finset.sum_eq_zero fun S' hS' => ?_
      have h3 : u ∉ S' := fun h => h2 (Finset.mem_powerset.1 hS' h)
      rw [Finset.prod_eq_zero (Finset.mem_univ u) (by rw [ite_eq_right h3, zero_pow h1]), mul_zero]
    · refine NeP.alt_zero S (fun S' => ∏ u, (if u ∈ S' then y u else 0) ^ α u) u h2 fun S' _ _ => Finset.prod_congr rfl fun v _ => ?_
      by_cases hv : v = u
      · subst hv; rw [h1, pow_zero, pow_zero]
      · simp [Finset.mem_insert, hv]
  · intro h
    rw [Finset.sum_eq_single S]
    · rw [Nat.sub_self, pow_zero, one_mul, norm_prod, ← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_le_prod₀ (fun u _ => norm_nonneg _) fun u _ => ?_
      rw [norm_pow]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
      split_ifs
      · exact hy u
      · rw [norm_zero]; exact (norm_nonneg _).trans (hy u)
    · intro S' hS' hne
      have hS1 := Finset.mem_powerset.1 hS'
      obtain ⟨u, huS, huS'⟩ : ∃ u ∈ S, u ∉ S' := by
        by_contra h
        push Not at h
        exact hne (Finset.Subset.antisymm hS1 h)
      rw [Finset.prod_eq_zero (Finset.mem_univ u) (by rw [ite_eq_right huS', zero_pow ((h u).2 huS)]), mul_zero]
    · intro h; exact absurd (Finset.mem_powerset_self S) h

/-- the sum over the exponents that are positive exactly on `S`. -/
theorem NeP.supp_sum {L : Type} [Fintype L] (S : Finset L) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ < 1) :
    HasSum (fun α : L → ℕ => if ∀ u, α u ≠ 0 ↔ u ∈ S then θ ^ ∑ u, α u else 0) ((θ / (1 - θ)) ^ S.card) := by
  have hg := hasSum_geometric_of_lt_one h0 h1
  have h1' : 1 - θ ≠ 0 := by linarith
  have hf : ∀ u : L, HasSum (fun n : ℕ => if u ∈ S then (if n = 0 then 0 else θ ^ n) else (if n = 0 then (1 : ℝ) else 0)) (if u ∈ S then θ / (1 - θ) else 1) := by
    intro u
    split_ifs
    · have h2 := hg.sub (hasSum_ite_eq (0 : ℕ) (1 : ℝ))
      have e : (1 - θ)⁻¹ - 1 = θ / (1 - θ) := by field_simp; ring
      rw [e] at h2
      refine h2.congr_fun fun n => ?_
      by_cases hn : n = 0
      · subst hn; simp
      · simp [hn]
    · exact hasSum_ite_eq 0 1
  have h2 := (NeP.hasSum_pi (𝕜 := ℝ) L _ _ hf fun u => by
    refine (hf u).summable.congr fun n => ?_
    rw [Real.norm_of_nonneg]
    split_ifs <;> positivity).1
  have e1 : ∏ u : L, (if u ∈ S then θ / (1 - θ) else 1) = (θ / (1 - θ)) ^ S.card := by
    rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
  rw [e1] at h2
  refine h2.congr_fun fun α => ?_
  by_cases h : ∀ u, α u ≠ 0 ↔ u ∈ S
  · rw [ite_eq_left h, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun u _ => ?_
    by_cases hu : u ∈ S
    · rw [ite_eq_left hu, ite_eq_right ((h u).2 hu)]
    · have h3 : α u = 0 := by by_contra h4; exact hu ((h u).1 h4)
      rw [ite_eq_right hu, ite_eq_left h3, h3, pow_zero]
  · rw [ite_eq_right h]
    push Not at h
    obtain ⟨u, ⟨h3, h4⟩ | ⟨h3, h4⟩⟩ := h
    · exact (Finset.prod_eq_zero (Finset.mem_univ u) (by rw [ite_eq_right h4, ite_eq_right h3])).symm
    · exact (Finset.prod_eq_zero (Finset.mem_univ u) (by rw [ite_eq_left h4, ite_eq_left h3])).symm

theorem schwarzNB : SchwarzNB := by
  intro Q L _ s w q R R' B hR hRR F hF hB θ hθ0 hθ1 y hy S
  have hB0 : 0 ≤ B := hB.nonneg
  obtain ⟨c, -, hc, hsum⟩ := taylorNB s w q R R' B hR hRR F hF hB
  have hw : 0 < w.wt q S := zero_lt_one.trans_le (w.one_le q S)
  have hy' : ∀ u, ‖y u‖ < R' := fun u => (hy u).trans_lt (by nlinarith)
  set κ : (L → ℕ) → ℂ := fun α => ∑ S' ∈ S.powerset, (-1 : ℂ) ^ (S.card - S'.card) * ∏ u, (if u ∈ S' then y u else 0) ^ α u with hκ
  have h6 : ∀ (S' : Finset L) ω, HasSum (fun α : L → ℕ => c α ω * ∏ u, (if u ∈ S' then y u else 0) ^ α u) (F (fun u => if u ∈ S' then y u else 0) ω) := by
    intro S' ω
    refine hsum (fun u => if u ∈ S' then y u else 0) (fun u => ?_) ω
    show ‖(if u ∈ S' then y u else 0)‖ < R'
    split_ifs
    · exact hy' u
    · rw [norm_zero]; exact hR
  have h7 : ∀ (S' : Finset L) ω, HasSum (fun α : L → ℕ => (-1 : ℂ) ^ (S.card - S'.card) * (c α ω * ∏ u, (if u ∈ S' then y u else 0) ^ α u))
      ((-1 : ℂ) ^ (S.card - S'.card) * F (fun u => if u ∈ S' then y u else 0) ω) := fun S' ω => HasSum.mul_left _ (h6 S' ω)
  have h1 : ∀ ω, HasSum (fun α => κ α * c α ω) (∑ S' ∈ S.powerset, (-1 : ℂ) ^ (S.card - S'.card) * F (fun u => if u ∈ S' then y u else 0) ω) := by
    intro ω
    have h2 := hasSum_sum (s := S.powerset) fun S' _ => h7 S' ω
    refine h2.congr_fun fun α => ?_
    rw [hκ, Finset.sum_mul]
    exact Finset.sum_congr rfl fun S' _ => by ring
  have hC : 0 ≤ 2 ^ S.card * B / w.wt q S := div_nonneg (mul_nonneg (by positivity) hB0) hw.le
  have h3 : ∀ α, s.NB q (fun ω => κ α * c α ω) (2 ^ S.card * B / w.wt q S * if ∀ u, α u ≠ 0 ↔ u ∈ S then θ ^ ∑ u, α u else 0) := by
    intro α
    obtain ⟨k1, k2⟩ := NeP.alt_mono S α y hy
    by_cases h : ∀ u, α u ≠ 0 ↔ u ∈ S
    · rw [ite_eq_left h]
      have hS : (univ.filter fun u => α u ≠ 0) = S := by ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact h u
      have h4 := hc α
      rw [hS] at h4
      refine (h4.const_mul (κ α)).mono ?_
      have hRp : 0 < R' ^ ∑ u, α u := by positivity
      calc _ ≤ (θ * R') ^ (∑ u, α u) * (2 ^ S.card * B / (R' ^ (∑ u, α u) * w.wt q S)) :=
            mul_le_mul_of_nonneg_right (k2 h) (div_nonneg (mul_nonneg (by positivity) hB0) (mul_nonneg hRp.le hw.le))
        _ = _ := by rw [mul_pow]; field_simp
    · rw [ite_eq_right h, mul_zero]
      have h4 : κ α = 0 := k1 h
      refine ((Sys.NB.const (s := s) q 0).congr fun ω => ?_).mono (le_of_eq norm_zero)
      rw [h4, zero_mul]
  refine (NeP.NB_hasSum h3 h1 ((NeP.supp_sum S hθ0 (by linarith)).mul_left _)).mono ?_
  have h5 : θ / (1 - θ) ≤ 2 * θ := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  calc _ ≤ 2 ^ S.card * B / w.wt q S * (2 * θ) ^ S.card := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg hθ0 (by linarith)) h5 _) hC
    _ = _ := by
      have : (4 * θ) ^ S.card = 2 ^ S.card * (2 * θ) ^ S.card := by rw [← mul_pow]; ring
      rw [this]; ring

end

end PaperLean

#print axioms PaperLean.netLow
#print axioms PaperLean.prodNB
#print axioms PaperLean.netSum
#print axioms PaperLean.taylorNB
#print axioms PaperLean.schwarzNB
#print axioms PaperLean.boxSwitch
#print axioms PaperLean.interp
