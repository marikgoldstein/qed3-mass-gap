import ShipBase.B2
import RecB.GenPK124.G4D4

set_option autoImplicit false

noncomputable section

open MeasureTheory Finset PolymerGas

open scoped Classical

namespace RecB.GenPSBP7.StepDAbs

open RecB.GenPK80.GTiIface

variable {V Pc : Type} [Fintype V] [DecidableEq V] [Fintype Pc] [DecidableEq Pc]

variable (psupp : Pc → Finset V) (d : V → V → ℕ)

def Jn (D₀ : ℕ) (A B : Pc) : Prop := setDist d (psupp A) (psupp B) ≤ D₀

def kJA (D₀ : ℕ) (A B : Pc) : ℝ := if Jn psupp d D₀ A B then 1 else 0

lemma kJA_nonneg (D₀ : ℕ) (A B : Pc) : 0 ≤ kJA psupp d D₀ A B := by unfold kJA; split_ifs <;> norm_num

variable {d}

lemma kJA_symm (hsym : ∀ A B : Finset V, setDist d A B = setDist d B A) (D₀ : ℕ) (A B : Pc) :
    kJA psupp d D₀ A B = kJA psupp d D₀ B A := by
  unfold kJA Jn; rw [hsym]

def kJsA (hsym : ∀ A B : Finset V, setDist d A B = setDist d B A) (D₀ : ℕ) : Sym2 Pc → ℝ :=
  Sym2.lift ⟨kJA psupp d D₀, kJA_symm psupp hsym D₀⟩

lemma kJsA_nonneg (hsym : ∀ A B : Finset V, setDist d A B = setDist d B A) (D₀ : ℕ) (e : Sym2 Pc) :
    0 ≤ kJsA psupp hsym D₀ e := by
  induction e using Sym2.ind with
  | h u v => exact kJA_nonneg psupp d D₀ u v

def jGA (hsym : ∀ A B : Finset V, setDist d A B = setDist d B A) (D₀ : ℕ) (K : Finset Pc) : SimpleGraph Pc where
  Adj A B := A ≠ B ∧ A ∈ K ∧ B ∈ K ∧ Jn psupp d D₀ A B
  symm := ⟨fun A B h => ⟨h.1.symm, h.2.2.1, h.2.1, by unfold Jn at *; rw [hsym]; exact h.2.2.2⟩⟩
  loopless := ⟨fun A h => h.1 rfl⟩

def JConnA (hsym : ∀ A B : Finset V, setDist d A B = setDist d B A) (D₀ : ℕ) (K : Finset Pc) : Prop :=
  ∀ A ∈ K, ∀ B ∈ K, (jGA psupp hsym D₀ K).Reachable A B

theorem one_le_tpsA (hsym : ∀ A B : Finset V, setDist d A B = setDist d B A) {D₀ : ℕ} {K : Finset Pc}
    (hK : JConnA psupp hsym D₀ K) : 1 ≤ tps (kJsA psupp hsym D₀) K := by
  obtain ⟨F, hFle, hFac, hFreach⟩ := (jGA psupp hsym D₀ K).exists_isAcyclic_reachable_eq_le
  have hT : IsTreeOn K F :=
    ⟨fun u v h => ⟨(hFle h).2.1, (hFle h).2.2.1⟩,
      fun u hu v hv => by rw [hFreach]; exact hK u hu v hv, hFac⟩
  unfold tps
  refine le_trans ?_ (single_le_sum (a := F) ?_ ?_)
  · rw [prod_eq_one]
    intro e he
    induction e using Sym2.ind with
    | h u v =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
      show kJA psupp d D₀ u v = 1
      unfold kJA
      rw [if_pos (hFle he).2.2.2]
  · intro G _
    exact prod_nonneg fun e _ => kJsA_nonneg psupp hsym D₀ e
  · simp only [mem_filter, mem_univ, true_and]
    exact hT

theorem joinedA {D₀ : ℕ} (hne : ∀ Q : Pc, (psupp Q).Nonempty) {A B : Pc} (h : Jn psupp d D₀ A B) :
    ∃ u ∈ psupp A, ∃ w ∈ psupp B, d u w ≤ D₀ := by
  have hne' : (psupp A ×ˢ psupp B).Nonempty := (hne A).product (hne B)
  unfold Jn setDist at h
  rw [dif_pos hne'] at h
  obtain ⟨p, hp, hpe⟩ := Finset.exists_mem_eq_inf' hne' (fun p => d p.1 p.2)
  rw [hpe] at h
  exact ⟨p.1, (mem_product.1 hp).1, p.2, (mem_product.1 hp).2, h⟩

def wHatA (γ : ℝ) (pw : Pc → ℝ) (Q : Pc) : ℝ := pw Q * Real.exp (γ * ((psupp Q).card : ℝ))

lemma wHatA_nonneg (γ : ℝ) {pw : Pc → ℝ} (hpw0 : ∀ Q, 0 ≤ pw Q) (Q : Pc) : 0 ≤ wHatA psupp γ pw Q :=
  mul_nonneg (hpw0 Q) (Real.exp_pos _).le

theorem rt_critA {D₀ : ℕ} {γ ε₂ VD₀ : ℝ} (pw : Pc → ℝ) (hε : 0 < ε₂) (hpw0 : ∀ Q, 0 ≤ pw Q)
    (hne : ∀ Q : Pc, (psupp Q).Nonempty)
    (hball : ∀ u, ((univ.filter (fun v => d u v ≤ D₀)).card : ℝ) ≤ VD₀)
    (hsite : ∀ w : V, ∑ Q ∈ univ.filter (fun Q : Pc => w ∈ psupp Q),
      wHatA psupp γ pw Q * Real.exp (VD₀ * (2 * ε₂) * ((psupp Q).card : ℝ)) ≤ 2 * ε₂)
    (A : Pc) :
    ∑ B, kJA psupp d D₀ A B * wHatA psupp γ pw B * Real.exp (VD₀ * (2 * ε₂) * ((psupp B).card : ℝ)) ≤
      VD₀ * (2 * ε₂) * ((psupp A).card : ℝ) := by
  have ht0 : ∀ B, 0 ≤ wHatA psupp γ pw B * Real.exp (VD₀ * (2 * ε₂) * ((psupp B).card : ℝ)) :=
    fun B => mul_nonneg (wHatA_nonneg psupp γ hpw0 B) (Real.exp_pos _).le
  have hite : ∀ B (w : V), 0 ≤ (if w ∈ psupp B then
      wHatA psupp γ pw B * Real.exp (VD₀ * (2 * ε₂) * ((psupp B).card : ℝ)) else 0) := by
    intro B w; split_ifs
    · exact ht0 B
    · exact le_refl 0
  have h1 : ∀ B, kJA psupp d D₀ A B * (wHatA psupp γ pw B * Real.exp (VD₀ * (2 * ε₂) * ((psupp B).card : ℝ))) ≤
      ∑ u ∈ psupp A, ∑ w ∈ univ.filter (fun w => d u w ≤ D₀),
        (if w ∈ psupp B then wHatA psupp γ pw B * Real.exp (VD₀ * (2 * ε₂) * ((psupp B).card : ℝ)) else 0) := by
    intro B
    unfold kJA
    split_ifs with hJ
    · obtain ⟨u, hu, w, hw, hd⟩ := joinedA psupp hne hJ
      rw [one_mul]
      have hnn : ∀ u ∈ psupp A, 0 ≤ ∑ w ∈ univ.filter (fun w => d u w ≤ D₀),
          (if w ∈ psupp B then wHatA psupp γ pw B * Real.exp (VD₀ * (2 * ε₂) * ((psupp B).card : ℝ))
            else 0) :=
        fun u _ => sum_nonneg fun w _ => hite B w
      refine le_trans ?_ (single_le_sum hnn hu)
      refine le_trans ?_ (single_le_sum (fun w _ => hite B w) (mem_filter.2 ⟨mem_univ w, hd⟩))
      rw [if_pos hw]
    · rw [zero_mul]; exact sum_nonneg fun u _ => sum_nonneg fun w _ => hite B w
  calc ∑ B, kJA psupp d D₀ A B * wHatA psupp γ pw B * Real.exp (VD₀ * (2 * ε₂) * ((psupp B).card : ℝ))
      = ∑ B, kJA psupp d D₀ A B * (wHatA psupp γ pw B * Real.exp (VD₀ * (2 * ε₂) * ((psupp B).card : ℝ))) := by
        simp only [mul_assoc]
    _ ≤ ∑ B, ∑ u ∈ psupp A, ∑ w ∈ univ.filter (fun w => d u w ≤ D₀),
        (if w ∈ psupp B then wHatA psupp γ pw B * Real.exp (VD₀ * (2 * ε₂) * ((psupp B).card : ℝ)) else 0) :=
        sum_le_sum fun B _ => h1 B
    _ = ∑ u ∈ psupp A, ∑ w ∈ univ.filter (fun w => d u w ≤ D₀),
          ∑ B ∈ univ.filter (fun B : Pc => w ∈ psupp B),
            wHatA psupp γ pw B * Real.exp (VD₀ * (2 * ε₂) * ((psupp B).card : ℝ)) := by
        rw [sum_comm]
        apply sum_congr rfl; intro u _
        rw [sum_comm]
        apply sum_congr rfl; intro w _
        rw [sum_filter]
    _ ≤ ∑ u ∈ psupp A, ∑ w ∈ univ.filter (fun w => d u w ≤ D₀), 2 * ε₂ :=
        sum_le_sum fun u _ => sum_le_sum fun w _ => hsite w
    _ = ∑ u ∈ psupp A, ((univ.filter (fun w => d u w ≤ D₀)).card : ℝ) * (2 * ε₂) := by
        simp only [sum_const, nsmul_eq_mul]
    _ ≤ ∑ u ∈ psupp A, VD₀ * (2 * ε₂) :=
        sum_le_sum fun u _ => mul_le_mul_of_nonneg_right (hball u) (by linarith)
    _ = VD₀ * (2 * ε₂) * ((psupp A).card : ℝ) := by
        rw [sum_const, nsmul_eq_mul]; ring

theorem conn_sumA (hsym : ∀ A B : Finset V, setDist d A B = setDist d B A) {D₀ : ℕ} {γ ε₂ VD₀ : ℝ}
    (pw : Pc → ℝ) (hε : 0 < ε₂) (hpw0 : ∀ Q, 0 ≤ pw Q) (hne : ∀ Q : Pc, (psupp Q).Nonempty)
    (hball : ∀ u, ((univ.filter (fun v => d u v ≤ D₀)).card : ℝ) ≤ VD₀)
    (hsite : ∀ w : V, ∑ Q ∈ univ.filter (fun Q : Pc => w ∈ psupp Q),
      wHatA psupp γ pw Q * Real.exp (VD₀ * (2 * ε₂) * ((psupp Q).card : ℝ)) ≤ 2 * ε₂)
    (A0 : Pc) :
    ∑ K ∈ univ.filter (fun K : Finset Pc => A0 ∈ K ∧ JConnA psupp hsym D₀ K), ∏ Q ∈ K, wHatA psupp γ pw Q ≤
      wHatA psupp γ pw A0 * Real.exp (VD₀ * (2 * ε₂) * ((psupp A0).card : ℝ)) := by
  have hκ : ∀ i j, 0 ≤ kJA psupp d D₀ i j := kJA_nonneg psupp d D₀
  have hy : ∀ p, 0 ≤ wHatA psupp γ pw p := wHatA_nonneg psupp γ hpw0
  have hrt := rt_bound (kJA psupp d D₀) (wHatA psupp γ pw) (fun p => VD₀ * (2 * ε₂) * ((psupp p).card : ℝ))
    hκ hy (rt_critA psupp pw hε hpw0 hne hball hsite) (Fintype.card Pc) A0
  have hterm : ∀ K ∈ univ.filter (fun K : Finset Pc => A0 ∈ K ∧ JConnA psupp hsym D₀ K),
      ∏ p ∈ K, wHatA psupp γ pw p ≤
        wHatA psupp γ pw A0 * ((∏ j ∈ K.erase A0, wHatA psupp γ pw j) *
          rtp (kJA psupp d D₀) (Fintype.card Pc) K A0) := by
    intro K hK
    simp only [mem_filter, mem_univ, true_and] at hK
    have h1 : 1 ≤ rtp (kJA psupp d D₀) (Fintype.card Pc) K A0 := by
      have h2 := (one_le_tpsA psupp hsym hK.2).trans
        (tps_le_rtp (kJsA psupp hsym D₀) (kJsA_nonneg psupp hsym D₀)
          (Fintype.card Pc) K A0 hK.1 ((card_le_univ K).trans (Nat.le_succ _)))
      exact h2
    have h2 : 0 ≤ ∏ j ∈ K.erase A0, wHatA psupp γ pw j := prod_nonneg fun j _ => hy j
    rw [← mul_prod_erase K (wHatA psupp γ pw) hK.1]
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right h2 h1) (hy A0)
  calc ∑ K ∈ univ.filter (fun K : Finset Pc => A0 ∈ K ∧ JConnA psupp hsym D₀ K), ∏ Q ∈ K, wHatA psupp γ pw Q
      ≤ ∑ K ∈ univ.filter (fun K : Finset Pc => A0 ∈ K ∧ JConnA psupp hsym D₀ K),
          wHatA psupp γ pw A0 * ((∏ j ∈ K.erase A0, wHatA psupp γ pw j) *
            rtp (kJA psupp d D₀) (Fintype.card Pc) K A0) :=
        sum_le_sum hterm
    _ ≤ ∑ K ∈ univ.filter (fun K : Finset Pc => A0 ∈ K),
          wHatA psupp γ pw A0 * ((∏ j ∈ K.erase A0, wHatA psupp γ pw j) *
            rtp (kJA psupp d D₀) (Fintype.card Pc) K A0) := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro K hK
          simp only [mem_filter, mem_univ, true_and] at hK ⊢
          exact hK.1
        · intro K _ _
          exact mul_nonneg (hy A0) (mul_nonneg (prod_nonneg fun j _ => hy j) (rtp_nonneg _ hκ _ _ _))
    _ = wHatA psupp γ pw A0 * ∑ K ∈ univ.filter (fun K : Finset Pc => A0 ∈ K),
          (∏ j ∈ K.erase A0, wHatA psupp γ pw j) * rtp (kJA psupp d D₀) (Fintype.card Pc) K A0 := by
        rw [mul_sum]
    _ ≤ wHatA psupp γ pw A0 * Real.exp (VD₀ * (2 * ε₂) * ((psupp A0).card : ℝ)) :=
        mul_le_mul_of_nonneg_left (by convert hrt) (hy A0)

theorem term_leA {γ bk g3 : ℝ} (hγ : bk + g3 = γ) (hγ0 : 0 ≤ γ) (pw : Pc → ℝ) (hpw0 : ∀ Q, 0 ≤ pw Q)
    (K : Finset Pc) :
    (∏ Q ∈ K, pw Q) * Real.exp (bk * ((K.biUnion psupp).card : ℝ)) *
        Real.exp (g3 * ((K.biUnion psupp).card : ℝ)) ≤ ∏ Q ∈ K, wHatA psupp γ pw Q := by
  rw [mul_assoc, ← Real.exp_add]
  have he : bk * ((K.biUnion psupp).card : ℝ) + g3 * ((K.biUnion psupp).card : ℝ) =
      γ * ((K.biUnion psupp).card : ℝ) := by rw [← hγ]; ring
  rw [he]
  unfold wHatA
  rw [prod_mul_distrib]
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun Q _ => hpw0 Q)
  rw [← Real.exp_sum]
  apply Real.exp_le_exp.2
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ hγ0
  have : (K.biUnion psupp).card ≤ ∑ Q ∈ K, (psupp Q).card := card_biUnion_le
  exact_mod_cast this

end RecB.GenPSBP7.StepDAbs

end
