import ShipBase.B3

namespace PolymerGas

noncomputable def logEllS (s : ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n => if n = 0 then 0 else s ^ n

lemma logEllS_mul (s : ℂ) :
    logEllS s * (1 - PowerSeries.C s * PowerSeries.X) = PowerSeries.C s * PowerSeries.X := by
  have h : logEllS s * (1 - PowerSeries.C s * PowerSeries.X)
      = logEllS s - PowerSeries.C s * (PowerSeries.X * logEllS s) := by ring
  rw [h]
  ext N
  rcases N with _ | k
  · simp [logEllS]
  · rw [map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X]
    rcases k with _ | j
    · simp [logEllS]
    · simp [logEllS, pow_succ]; ring

lemma logX_mul_derivative_prod (S : Multiset ℂ) :
    PowerSeries.X * (PowerSeries.derivative (R := ℂ))
        (S.map fun s => (1 - PowerSeries.C s * PowerSeries.X)).prod
      = -(S.map logEllS).sum * (S.map fun s => (1 - PowerSeries.C s * PowerSeries.X)).prod := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons s S ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
    set Q := (S.map fun s => (1 - PowerSeries.C s * PowerSeries.X)).prod with hQ
    rw [Derivation.leibniz]
    have hd : (PowerSeries.derivative (R := ℂ)) (1 - PowerSeries.C s * PowerSeries.X)
        = -PowerSeries.C s := by
      rw [map_sub, Derivation.leibniz]; simp
    rw [hd, smul_eq_mul, smul_eq_mul]
    linear_combination (1 - PowerSeries.C s * PowerSeries.X) * ih + Q * logEllS_mul s

lemma logCoeff_X_mul_derivative (f : PowerSeries ℂ) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.X * (PowerSeries.derivative (R := ℂ)) f)
      = n * PowerSeries.coeff n f := by
  rcases n with _ | k
  · simp
  · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]; push_cast; ring

lemma logRec_to_ps (p : Polynomial ℂ) (c : ℕ → ℂ)
    (hrec : ∀ N : ℕ, 1 ≤ N →
      (N : ℂ) * p.coeff N = ∑ n ∈ Finset.Icc 1 N, (n : ℂ) * c n * p.coeff (N - n)) :
    PowerSeries.X * (PowerSeries.derivative (R := ℂ)) (p : PowerSeries ℂ)
      = PowerSeries.mk (fun n => (n : ℂ) * c n) * (p : PowerSeries ℂ) := by
  ext N
  rw [logCoeff_X_mul_derivative, PowerSeries.coeff_mul, Polynomial.coeff_coe]
  rcases N with _ | k
  · simp
  · rw [hrec (k+1) (by omega)]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => PowerSeries.coeff i (PowerSeries.mk (fun n => (n : ℂ) * c n)) *
        PowerSeries.coeff j (p : PowerSeries ℂ))]
    rw [Finset.sum_range_succ']
    simp only [PowerSeries.coeff_mk, Polynomial.coeff_coe, Nat.cast_zero, zero_mul, add_zero]
    have hI : Finset.Icc 1 (k+1) = Finset.Ico (0+1) (k+1+1) := by ext x; simp
    rw [Finset.range_eq_Ico,
      Finset.sum_Ico_add' (fun n : ℕ => (n : ℂ) * c n * p.coeff (k + 1 - n)) 0 (k+1) 1, hI]

lemma logExists_factor (p : Polynomial ℂ) (h0 : p.coeff 0 = 1)
    (hp : ∀ t : ℂ, ‖t‖ ≤ 1 → p.eval t ≠ 0) :
    ∃ S : Multiset ℂ, (∀ s ∈ S, ‖s‖ < 1) ∧
      p = (S.map fun s => (1 - Polynomial.C s * Polynomial.X)).prod := by
  classical
  have hp0 : p ≠ 0 := by
    intro h; rw [h] at h0; simp at h0
  have hroot : ∀ r ∈ p.roots, 1 < ‖r‖ := by
    intro r hr
    have hr' : p.IsRoot r := (Polynomial.mem_roots hp0).1 hr
    by_contra hle
    exact hp r (not_lt.1 hle) hr'
  have hr0 : ∀ r ∈ p.roots, r ≠ 0 := fun r hr h => by
    have := hroot r hr; rw [h, norm_zero] at this; linarith
  refine ⟨p.roots.map (fun r => r⁻¹), ?_, ?_⟩
  · intro s hs
    rw [Multiset.mem_map] at hs
    obtain ⟨r, hr, rfl⟩ := hs
    rw [norm_inv]; exact inv_lt_one_of_one_lt₀ (hroot r hr)
  · have h1 := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
      (IsAlgClosed.card_roots_eq_natDegree (p := p))
    have h2 : (p.roots.map fun a => Polynomial.X - Polynomial.C a)
        = p.roots.map fun a => Polynomial.C (-a) * (1 - Polynomial.C a⁻¹ * Polynomial.X) := by
      apply Multiset.map_congr rfl
      intro a ha
      have := hr0 a ha
      rw [mul_sub, mul_one, ← mul_assoc, ← Polynomial.C_mul, neg_mul, mul_inv_cancel₀ this]
      simp; ring
    rw [h2, Multiset.prod_map_mul] at h1
    have h3 : (p.roots.map fun a => Polynomial.C (-a)).prod
        = Polynomial.C (p.roots.map fun a => -a).prod := by
      rw [map_multiset_prod, Multiset.map_map]; rfl
    rw [h3] at h1
    set Q := (p.roots.map fun a => 1 - Polynomial.C a⁻¹ * Polynomial.X).prod with hQ
    have hQ0 : Q.eval 0 = 1 := by
      rw [hQ, Polynomial.eval_multiset_prod, Multiset.map_map]
      simp
    have he := congrArg (Polynomial.eval 0) h1
    rw [← Polynomial.coeff_zero_eq_eval_zero p, h0, Polynomial.eval_mul, Polynomial.eval_mul,
      hQ0, Polynomial.eval_C, Polynomial.eval_C, mul_one] at he
    have hgoal : (Multiset.map (fun s => 1 - Polynomial.C s * Polynomial.X)
        (Multiset.map (fun r => r⁻¹) p.roots)).prod = Q := by
      rw [Multiset.map_map]; rfl
    rw [hgoal]
    conv_lhs => rw [← h1]
    rw [← mul_assoc, ← Polynomial.C_mul, he, Polynomial.C_1, one_mul]

lemma logHasSum_multiset (S : Multiset ℂ) (hS : ∀ s ∈ S, ‖s‖ < 1) :
    HasSum (fun n : ℕ => (S.map fun s : ℂ => -(s ^ n / (n : ℂ))).sum)
      (S.map fun s : ℂ => Complex.log (1 - s)).sum := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a S ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    have ha : ‖a‖ < 1 := hS a (Multiset.mem_cons_self a S)
    have h1 : HasSum (fun n : ℕ => -(a ^ n / n)) (Complex.log (1 - a)) := by
      simpa using (Complex.hasSum_taylorSeries_neg_log ha).neg
    exact h1.add (ih fun s hs => hS s (Multiset.mem_cons_of_mem hs))

lemma logSummable_norm_multiset (S : Multiset ℂ) (hS : ∀ s ∈ S, ‖s‖ < 1) :
    Summable (fun n : ℕ => ‖(S.map fun s : ℂ => -(s ^ n / (n : ℂ))).sum‖) := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a S ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    have ha : ‖a‖ < 1 := hS a (Multiset.mem_cons_self a S)
    have h1 : Summable (fun n : ℕ => ‖a‖ ^ n) := summable_geometric_of_lt_one (norm_nonneg _) ha
    refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
      (h1.add (ih fun s hs => hS s (Multiset.mem_cons_of_mem hs)))
    refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
    rw [norm_neg, norm_div, norm_pow]
    rcases n with _ | k
    · simp
    · apply div_le_self (by positivity)
      rw [Complex.norm_natCast]; exact_mod_cast Nat.succ_pos k

theorem log_poly_of_recursion (p : Polynomial ℂ) (c : ℕ → ℂ)
    (h0 : p.coeff 0 = 1)
    (hp : ∀ t : ℂ, ‖t‖ ≤ 1 → p.eval t ≠ 0)
    (hc0 : c 0 = 0)
    (hrec : ∀ N : ℕ, 1 ≤ N →
      (N : ℂ) * p.coeff N = ∑ n ∈ Finset.Icc 1 N, (n : ℂ) * c n * p.coeff (N - n)) :
    Summable (fun n => ‖c n‖) ∧ Complex.exp (∑' n, c n) = p.eval 1 := by
  classical
  obtain ⟨S, hS1, hfac⟩ := logExists_factor p h0 hp
  have hA := logRec_to_ps p c hrec
  have hB := logX_mul_derivative_prod S
  have hPQ : (p : PowerSeries ℂ)
      = (S.map fun s => (1 - PowerSeries.C s * PowerSeries.X)).prod := by
    have := map_multiset_prod (Polynomial.coeToPowerSeries.ringHom (R := ℂ))
      (S.map fun s => (1 - Polynomial.C s * Polynomial.X))
    rw [← hfac] at this
    simpa [Multiset.map_map, Polynomial.coeToPowerSeries.ringHom] using this
  rw [← hPQ] at hB
  have hP0 : (p : PowerSeries ℂ) ≠ 0 := by
    intro h
    have := congrArg (PowerSeries.coeff 0) h
    simp [Polynomial.coeff_coe, h0] at this
  have hCL : PowerSeries.mk (fun n => (n : ℂ) * c n) = -(S.map logEllS).sum :=
    mul_right_cancel₀ hP0 (hA.symm.trans hB)
  have hcn : ∀ n : ℕ, (n : ℂ) * c n = -(S.map fun s : ℂ => if n = 0 then 0 else s ^ n).sum := by
    intro n
    have := congrArg (PowerSeries.coeff n) hCL
    rw [PowerSeries.coeff_mk, map_neg, map_multiset_sum, Multiset.map_map] at this
    simpa [logEllS, Function.comp_def, PowerSeries.coeff_mk] using this
  have hc : ∀ n : ℕ, c n = (S.map fun s : ℂ => -(s ^ n / (n : ℂ))).sum := by
    intro n
    rcases n with _ | k
    · simp [hc0]
    · have h := hcn (k+1)
      have hk : ((k+1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero k)
      apply mul_left_cancel₀ hk
      rw [h, ← Multiset.sum_map_mul_left, ← Multiset.sum_map_neg]
      congr 1
      apply Multiset.map_congr rfl
      intro s _
      simp only [Nat.add_one_ne_zero, ite_false]
      field_simp
  have hcf : c = fun n : ℕ => (S.map fun s : ℂ => -(s ^ n / (n : ℂ))).sum := funext hc
  have hsum := logHasSum_multiset S hS1
  rw [← hcf] at hsum
  refine ⟨?_, ?_⟩
  · rw [hcf]; exact logSummable_norm_multiset S hS1
  · rw [hsum.tsum_eq, Complex.exp_multiset_sum, Multiset.map_map, hfac,
      Polynomial.eval_multiset_prod, Multiset.map_map]
    apply congrArg Multiset.prod
    apply Multiset.map_congr rfl
    intro s hs
    have hs1 : 1 - s ≠ 0 := by
      intro h
      have : s = 1 := (sub_eq_zero.1 h).symm
      have := hS1 s hs
      rw [‹s = 1›] at this; simp at this
    simp only [Function.comp]
    rw [Complex.exp_log hs1]
    simp

end PolymerGas
