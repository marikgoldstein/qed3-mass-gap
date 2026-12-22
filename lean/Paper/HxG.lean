import HxS

/-! # HExOf, part G: the chain of decays, `L2D` -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

open Finset Matrix
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

namespace LitG

open NewLeanP5 (dT)

/-- the quadratic form of a matrix, as a double sum. -/
theorem qf {L : Type} [Fintype L] (B : Matrix L L ℝ) (y : L → ℝ) : y ⬝ᵥ (B *ᵥ y) = ∑ k, y k * ∑ k', B k k' * y k' := rfl
theorem qf' {L : Type} [Fintype L] (B : Matrix L L ℝ) (y : L → ℝ) : y ⬝ᵥ (B *ᵥ y) = ∑ k, ∑ k', y k * B k k' * y k' := by
  rw [qf]; exact sum_congr rfl fun k _ => by rw [mul_sum]; exact sum_congr rfl fun k' _ => by ring
theorem dp {L : Type} [Fintype L] (y : L → ℝ) : y ⬝ᵥ y = ∑ k, y k ^ 2 := by unfold dotProduct; simp only [sq]

/-- the arithmetic of the floor of `N`. -/
theorem ar1 {a D D' mm j u v : ℝ} (a0 : 0 ≤ a) (d0 : 0 ≤ D) (d1 : 0 ≤ D') (d3 : 0 ≤ mm) (hj : 0 ≤ j) (c1 : u ^ 2 ≤ D * D') (c2 : v ^ 2 ≤ mm * j) :
    (u + a * v) ^ 2 ≤ (D + a * mm) * (D' + a * j) := by
  have k2 : 2 * (u * v) ≤ D * j + mm * D' := by
    have e1 : (2 * (u * v)) ^ 2 ≤ (D * j + mm * D') ^ 2 := by
      have h : u ^ 2 * v ^ 2 ≤ (D * D') * (mm * j) := mul_le_mul c1 c2 (sq_nonneg _) (by positivity)
      have h' := sq_nonneg (D * j - mm * D')
      calc (2 * (u * v)) ^ 2 = 4 * (u ^ 2 * v ^ 2) := by ring
        _ ≤ 4 * ((D * D') * (mm * j)) := by linarith
        _ ≤ 4 * ((D * D') * (mm * j)) + (D * j - mm * D') ^ 2 := by linarith
        _ = _ := by ring
    exact (le_abs_self _).trans (abs_le_of_sq_le_sq e1 (by positivity))
  have k3 := mul_le_mul_of_nonneg_left k2 a0
  have k4 := mul_le_mul_of_nonneg_left c2 (sq_nonneg a)
  calc (u + a * v) ^ 2 = u ^ 2 + a * (2 * (u * v)) + a ^ 2 * v ^ 2 := by ring
    _ ≤ D * D' + a * (D * j + mm * D') + a ^ 2 * (mm * j) := by linarith
    _ = _ := by ring

theorem ar {c₀ a D D' mm j u v E : ℝ} (hc1 : 1 ≤ c₀) (a0 : 0 ≤ a) (a2 : a ≤ 2) (d0 : 0 ≤ D) (d1 : 0 ≤ D') (d3 : 0 ≤ mm) (hj : 0 ≤ j) (d2 : D' ≤ c₀ * j) (c1 : u ^ 2 ≤ D * D') (c2 : v ^ 2 ≤ mm * j)
    (b2 : j = u + a * v) (b1 : D + a * mm = E) (e2 : E ^ 2 ≤ j * mm) : j ≤ (3 * c₀) ^ 2 * mm := by
  rcases hj.eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  have hE : 0 ≤ E := by rw [← b1]; positivity
  have k5 : D' + a * j ≤ 3 * c₀ * j := by
    have : a * j ≤ 2 * j := mul_le_mul_of_nonneg_right a2 hj
    have : j ≤ c₀ * j := le_mul_of_one_le_left hj hc1
    linarith
  have e1 : j * j ≤ (3 * c₀ * E) * j := by
    have k1 := ar1 a0 d0 d1 d3 hj c1 c2
    rw [← b2, b1] at k1
    calc j * j = j ^ 2 := by ring
      _ ≤ E * (D' + a * j) := k1
      _ ≤ E * (3 * c₀ * j) := mul_le_mul_of_nonneg_left k5 hE
      _ = _ := by ring
  have e3 : j ≤ 3 * c₀ * E := le_of_mul_le_mul_right e1 h0
  have e4 : j * j ≤ ((3 * c₀) ^ 2 * mm) * j := by
    calc j * j ≤ (3 * c₀ * E) * (3 * c₀ * E) := mul_le_mul e3 e3 hj (hj.trans e3)
      _ = (3 * c₀) ^ 2 * E ^ 2 := by ring
      _ ≤ (3 * c₀) ^ 2 * (j * mm) := mul_le_mul_of_nonneg_left e2 (by positivity)
      _ = _ := by ring
  exact le_of_mul_le_mul_right e4 h0

/-- the floor of `N`. -/
theorem uNf (hB : Bub0) : ∃ c : ℝ, 0 < c ∧ ∀ (M N h : ℕ) [NeZero M], h < N → ∀ (S : Sol M N h) (om : Si (side M h) → ℝ), c * ∑ y, om y ^ 2 ≤ nS N h (S.Yo om) := by
  obtain ⟨c₀, hc, H⟩ := hB
  refine ⟨1 / (3 * c₀) ^ 2, by positivity, fun M N h _ hh S om => ?_⟩
  obtain ⟨ψ, h1, h2⟩ := H M N h hh om
  obtain ⟨p1, p2⟩ := pin_pos (h := h) hh
  have hw := (wt_pos N h).le
  set f := S.Yo om with hf
  set m := mnS h f
  set j := ∑ y, om y ^ 2
  have hj : 0 ≤ j := sum_nonneg fun _ _ => sq_nonneg _
  -- `|mean f|² ≤ ‖f‖²`
  have a0 : ∑ y, m y ^ 2 ≤ nS N h f := by
    have k1 := ip_cs (N := N) (h := h) (fun x => m (prj N h x)) f
    have k2 : ip N h (fun x => m (prj N h x)) f = ∑ y, m y ^ 2 := by unfold ip; rw [mn_adj]; exact sum_congr rfl fun y _ => (sq _).symm
    have k3 : nS N h (fun x : Si (side M N) => m (prj N h x)) = ∑ y, m y ^ 2 := by
      rw [← ip_self]; unfold ip; rw [mn_adj, mn_pb hh.le]; exact sum_congr rfl fun y _ => (sq _).symm
    rw [k2, k3] at k1
    have k4 : 0 ≤ ∑ y, m y ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
    rcases k4.eq_or_lt with h0 | h0
    · rw [← h0]; exact nS0 _
    · exact le_of_mul_le_mul_left (by rw [← sq]; exact k1) h0
  -- the energy of `f`
  have a1 : ∀ g : Si (side M N) → ℝ, wt N h * ∑ x, ∑ ν, Dn h ν f x * Dn h ν g x + pin (N - h) * ∑ y : Si (side M h), m y * mnS h g y = ∑ y, om y * mnS h g y := fun g => by
    rw [← opF_wk, ← mn_adj]; congr 1; exact sum_congr rfl fun x _ => by rw [hf, S.opF_Yo]
  set E := ∑ y, om y * m y
  have b1 : wt N h * ∑ x, ∑ ν, Dn h ν f x * Dn h ν f x + pin (N - h) * ∑ y, m y ^ 2 = E := by simp only [sq]; exact a1 f
  have b2 : j = wt N h * ∑ x, ∑ ν, Dn h ν f x * Dn h ν ψ x + pin (N - h) * ∑ y, m y * om y := by
    have := a1 ψ; rw [h1] at this; rw [this]; exact sum_congr rfl fun y _ => sq _
  -- Cauchy-Schwarz in the energy
  have c1 : (wt N h * ∑ x, ∑ ν, Dn h ν f x * Dn h ν ψ x) ^ 2 ≤ (wt N h * ∑ x, ∑ ν, Dn h ν f x * Dn h ν f x) * (∑ ν, nS N h (Dn h ν ψ)) := by
    have k1 := ip_cs (N := N) (h := h) (fun p : Si (side M N) × Fin 3 => Dn h p.2 f p.1) (fun p => Dn h p.2 ψ p.1)
    unfold ip nS at k1
    simp only [Fintype.sum_prod_type] at k1
    refine k1.trans (le_of_eq ?_)
    unfold nS
    rw [← mul_sum, sum_comm (s := (univ : Finset (Fin 3)))]
    simp only [sq]
  have c2 := sum_mul_sq_le_sq_mul_sq univ m om
  set D := wt N h * ∑ x, ∑ ν, Dn h ν f x * Dn h ν f x
  set D' := ∑ ν, nS N h (Dn h ν ψ)
  have d0 : 0 ≤ D := mul_nonneg hw (sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_self_nonneg _)
  have d1 : 0 ≤ D' := sum_nonneg fun _ _ => nS0 _
  have d2 : D' ≤ c₀ * j := by have := nS0 (N := N) (h := h) ψ; linarith
  set mm := ∑ y, m y ^ 2
  have d3 : 0 ≤ mm := sum_nonneg fun _ _ => sq_nonneg _
  set u := wt N h * ∑ x, ∑ ν, Dn h ν f x * Dn h ν ψ x
  set v := ∑ y, m y * om y
  have hc1 : 1 ≤ c₀ ∨ j = 0 := by
    by_cases h0 : j = 0
    · exact Or.inr h0
    · refine Or.inl ?_
      have k0 : j ≤ nS N h ψ := by
        have k1 := ip_cs (N := N) (h := h) (fun x => om (prj N h x)) ψ
        have k2 : ip N h (fun x => om (prj N h x)) ψ = j := by unfold ip; rw [mn_adj, h1]; exact sum_congr rfl fun y _ => (sq _).symm
        have k3 : nS N h (fun x : Si (side M N) => om (prj N h x)) = j := by
          rw [← ip_self]; unfold ip; rw [mn_adj, mn_pb hh.le]; exact sum_congr rfl fun y _ => (sq _).symm
        rw [k2, k3] at k1
        exact le_of_mul_le_mul_left (by rw [← sq]; exact k1) (lt_of_le_of_ne hj (Ne.symm h0))
      have : j ≤ c₀ * j := by linarith
      have hj' := lt_of_le_of_ne hj (Ne.symm h0)
      nlinarith
  rcases hc1 with hc1 | h0
  swap
  · rw [h0, mul_zero]; exact nS0 _
  have e2 : E ^ 2 ≤ j * mm := sum_mul_sq_le_sq_mul_sq univ om m
  have e4 := ar hc1 (by linarith) p2 d0 d1 d3 hj d2 c1 c2 b2 b1 e2
  rw [one_div, inv_mul_le_iff₀ (by positivity)]
  exact e4.trans (mul_le_mul_of_nonneg_left a0 (by positivity))

/-- **`L2D`**: the chain `N, T, T⁻¹, ω, A, K, K⁻¹, H`. -/
theorem l2D : L2D := fun hY hT hC hB0 hB1 q => by
  obtain ⟨c₀, hc₀, C0⟩ := hC
  obtain ⟨c₁, hc₁, C1⟩ := hB1
  obtain ⟨cN, hcN, fN⟩ := uNf hB0
  obtain ⟨δY, CY, y1, y2, kY⟩ := uY hY
  obtain ⟨δN, CN, n1, n2, kN⟩ := uIn y1 y2 y1 y2
  obtain ⟨δA, CA, a1, a2, kA⟩ := uG q hT y1 y2
  obtain ⟨δt, Ct, t1, t2, kt⟩ := uIn y1 y2 a1 a2
  -- the ceiling of `N`
  set cc : ℝ := CN * ((1 : ℕ) * ToP.Ssh δN) with hcc
  have cc0 : 0 ≤ cc := by have := ToP.Ssh_nonneg δN; positivity
  -- `T`
  set fT : ℝ := 1 / (2 * c₀ + 1) * cN with hfT
  have fT0 : 0 < fT := by positivity
  set δT := min δN δt with hδT
  set CT := CN + Ct + cc + fT with hCT
  have T1 : 0 < δT := lt_min n1 t1
  obtain ⟨δi, Ci, i1, i2, ki⟩ := FoP.ctG (c := fT) (C := CT) (ν₀ := δT) 1 fT0 (by rw [hCT]; linarith) T1
  have i3 : 0 < Ci / fT := by positivity
  -- the source, `G Q*`, `v`, `ω`, `A`, `K`
  obtain ⟨δQ, CQ, q1, q2, kQ⟩ := uQs q
  obtain ⟨δG, CG, g1, g2, kG⟩ := uG q hT q1 q2
  obtain ⟨δv, Cv, v1, v2, kv⟩ := uIn y1 y2 g1 g2
  obtain ⟨δo, Co, o1, o2, ko⟩ := uMM 1 i1 i3 v1 v2
  obtain ⟨δl, Cl, l1, l2, kl⟩ := uLin 1 o1 o2 a1 a2
  obtain ⟨δs, Cs, s1, s2, ks⟩ := uAdd g1 g2 l1 l2
  obtain ⟨δK, CK, k1, k2, kK⟩ := uIn q1 q2 s1 s2
  set fK : ℝ := 1 / (2 * c₁) with hfK
  have fK0 : 0 < fK := by positivity
  obtain ⟨δj, Cj, j1, j2, kj⟩ := FoP.ctG (c := fK) (C := CK + 1 + fK) (ν₀ := δK) 3 fK0 (by linarith) k1
  have j3 : 0 < Cj / fK := by positivity
  obtain ⟨δH, CH, h1, h2, kH⟩ := uLin 3 j1 j3 s1 s2
  obtain ⟨δm, Cm, m1, m2, km⟩ := uMM 3 o1 o2 j1 j3
  obtain ⟨δf, Cf, f1, f2, kf⟩ := uLin 1 m1 m2 y1 y2
  -- the end: the smallest rate, the largest constant
  refine ⟨min (min δH δf) (min δm δj), CH + Cf + Cm + Cj / fK, lt_min (lt_min h1 f1) (lt_min m1 j1), by positivity, fun M N h _ hh => ?_⟩
  have hw := (wt_pos N h).le
  have hQ : Cubes (Si (side M h)) dT := MiP.cubesT
  obtain ⟨S⟩ := sol_ex q hh hc₀ (C0 M N h hh)
  have eN : ∀ y y', |S.mN y y'| ≤ CN * Real.exp (-δN * (dT y y' : ℝ)) := fun y y' => kN hQ hw (kY M N h hh S y).1 (kY M N h hh S y').1
  have eA : ∀ y, DB M N h CA δA (S.A0 y) y := fun y => kA M N h hh S _ y (kY M N h hh S y).2
  have et : ∀ y y', |ip N h (S.Y y) (divr h (S.A0 y'))| ≤ Ct * Real.exp (-δt * (dT y y' : ℝ)) := fun y y' => by
    rw [S.Ydiv]; exact kt hQ hw (kY M N h hh S y).2 (eA y')
  have eT : ∀ y y', |S.Tm y y'| ≤ CT * Real.exp (-δT * (dT y y' : ℝ)) := fun y y' => by
    have b1 := (eN y y').trans (ex_mono (min_le_left δN δt) le_rfl n2.le (Nat.cast_nonneg _))
    have b2 := (et y y').trans (ex_mono (min_le_right δN δt) le_rfl t2.le (Nat.cast_nonneg _))
    calc |S.Tm y y'| ≤ |S.mN y y'| + |ip N h (S.Y y) (divr h (S.A0 y'))| := abs_sub _ _
      _ ≤ (CN + Ct) * Real.exp (-δT * (dT y y' : ℝ)) := by rw [add_mul]; exact add_le_add b1 b2
      _ ≤ _ := mul_le_mul_of_nonneg_right (by rw [hCT]; linarith) (Real.exp_pos _).le
  have Tf : ∀ y : Si (side M h) → ℝ, fT * (y ⬝ᵥ y) ≤ y ⬝ᵥ (S.Tm *ᵥ y) := fun y => by
    have b1 := S.mT_floor q hh hc₀ (C0 M N h hh) (Qr_sq q hh.le) y
    have b2 := fN M N h hh S y
    rw [dp]
    calc _ = 1 / (2 * c₀ + 1) * (cN * ∑ k, y k ^ 2) := by rw [hfT]; ring
      _ ≤ 1 / (2 * c₀ + 1) * nS N h (S.Yo y) := mul_le_mul_of_nonneg_left b2 (by positivity)
      _ ≤ _ := b1
  have Tc : ∀ y : Si (side M h) → ℝ, y ⬝ᵥ (S.Tm *ᵥ y) ≤ CT * (y ⬝ᵥ y) := fun y => by
    have b1 := S.mT_ceil q hh.le y
    have b2 := ceil hQ (n₀ := 1) (fun y : Si (side M h) => y) (fun q => by convert lab1 q) n1 n2.le eN y
    have b3 : nS N h (S.Yo y) = ∑ k, ∑ k', y k * S.mN k k' * y k' := by
      rw [← S.mN_q]; exact sum_congr rfl fun k _ => by rw [mul_sum]; exact sum_congr rfl fun k' _ => by ring
    rw [← b3] at b2
    rw [dp]
    refine (b1.trans b2).trans (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ => sq_nonneg _))
    rw [hCT]; linarith
  have uT : IsUnit S.Tm.det := unit_floor _ fT0 Tf
  have eTi : ∀ y y', |S.Tm⁻¹ y y'| ≤ Ci / fT * Real.exp (-δi * (dT y y' : ℝ)) :=
    ki (Si (side M h)) (Si (side M h)) dT (fun y => y) hQ (fun q => by convert lab1 q) S.Tm (Matrix.IsSymm.ext fun y y' => S.mT_symm q hh.le y' y) Tf Tc eT
  -- `ω` and `A` for one source
  have eG : ∀ e, DB M N h CG δG (S.G (Qs h (Pi.single e 1))) e.1 := fun e => kG M N h hh S _ _ (kQ M N h hh e)
  have ev : ∀ e y, |ip N h (S.Y y) (divr h (S.G (Qs h (Pi.single e 1))))| ≤ Cv * Real.exp (-δv * (dT y e.1 : ℝ)) := fun e y => by
    rw [S.Ydiv]; exact kv hQ hw (kY M N h hh S y).2 (eG e)
  have eo : ∀ e y, |S.omJ (Pi.single e 1) y| ≤ Co * Real.exp (-δo * (dT y e.1 : ℝ)) := fun e y =>
    ko hQ (fun y : Si (side M h) => y) (fun q => by convert lab1 q) (a := fun y' => S.Tm⁻¹ y y') (fun y' => by rw [hQ.symm y' y]; exact eTi y y') (ev e)
  have eJ : ∀ e, DB M N h Cs δs (S.AJ (Pi.single e 1)) e.1 := fun e => by
    rw [S.AJ_eq]
    exact ks hw (eG e) (kl hQ hw (fun y : Si (side M h) => y) (fun q => by convert lab1 q) (eo e) eA)
  -- `K`
  have eK : ∀ e e', |S.Km e e'| ≤ CK * Real.exp (-δK * (dT e.1 e'.1 : ℝ)) := fun e e' => by
    have b1 : S.Km e e' = wt N h * ∑ b, Qs h (Pi.single e 1) b * S.AJ (Pi.single e' 1) b := by
      rw [Qs_adj q hh.le]; simp [Sol.Km, Pi.single_apply]
    rw [b1]; exact kK hQ hw (kQ M N h hh e) (eJ e')
  have Kf := S.Km_floor q hh uT hc₁ (Qr_sq q hh.le) (C1 M N h hh)
  have Kc : ∀ y : Bo (side M h) → ℝ, y ⬝ᵥ (S.Km *ᵥ y) ≤ (CK + 1 + fK) * (y ⬝ᵥ y) := fun y => by
    have b1 := S.Km_ceil q hh uT y
    have b2 : 0 ≤ y ⬝ᵥ y := by rw [dp]; exact sum_nonneg fun _ _ => sq_nonneg _
    nlinarith
  have uK : IsUnit S.Km.det := unit_floor _ fK0 Kf
  have eKi : ∀ e e', |S.Km⁻¹ e e'| ≤ Cj / fK * Real.exp (-δj * (dT e.1 e'.1 : ℝ)) :=
    kj (Si (side M h)) (Bo (side M h)) dT (fun e => e.1) hQ (fun q => by convert lab3 q) S.Km (Matrix.IsSymm.ext fun y y' => S.Km_symm q hh uT y' y) Kf Kc fun e e' =>
      (eK e e').trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)
  refine ⟨S, uT, uK, fun b' => ?_⟩
  have oo : ∀ y, |S.omJ (S.Jb b') y| ≤ Cm * Real.exp (-δm * (dT y b'.1 : ℝ)) := fun y => by
    rw [S.omJ_sum]
    have := km hQ (fun e : Bo (side M h) => e.1) (fun q => by convert lab3 q) (a := fun e => S.omJ (Pi.single e 1) y) (b := S.Jb b') (y := y) (y' := b'.1) (fun e => by rw [hQ.symm e.1 y]; exact eo e y) fun e => eKi e b'
    exact (le_of_eq (congrArg _ (sum_congr rfl fun e _ => mul_comm _ _))).trans this
  have pC : ∀ x : ℝ, 0 ≤ x → True := fun _ _ => trivial
  have r1 : min (min δH δf) (min δm δj) ≤ δH := (min_le_left _ _).trans (min_le_left _ _)
  have r2 : min (min δH δf) (min δm δj) ≤ δf := (min_le_left _ _).trans (min_le_right _ _)
  have r3 : min (min δH δf) (min δm δj) ≤ δm := (min_le_right _ _).trans (min_le_left _ _)
  have r4 : min (min δH δf) (min δm δj) ≤ δj := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨?_, ?_, fun y => (oo y).trans (ex_mono r3 (by linarith) m2.le (Nat.cast_nonneg _)), fun e => (eKi e b').trans (ex_mono r4 (by linarith) j3.le (Nat.cast_nonneg _))⟩
  · rw [S.AJ_sum]
    exact (kH hQ hw (fun e : Bo (side M h) => e.1) (fun q => by convert lab3 q) (fun e => eKi e b') eJ).mono (by linarith) r1 h2.le
  · exact (kf hQ hw (fun y : Si (side M h) => y) (fun q => by convert lab1 q) oo fun y => (kY M N h hh S y).1).mono (by linarith) r2 f2.le

end LitG

end

end PaperLean

#print axioms PaperLean.LitG.uNf
#print axioms PaperLean.LitG.l2D
