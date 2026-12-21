import PaperNTs

/-!
# A1 of `PaperNTs`: the partition function of a gas without marks (`GasBulk`)

1. `bulk`: in a polymer gas with the Kotecky-Preiss condition `|Z|` is between `exp (∓ ∑ |z| e^a)` (lower bound: Dobrushin, `KP.dob` with `A = ∅`).
2. `Z_w0`: `ZB ∅` of a plain gas is the partition function of the polymers without marks (`ZBJ_up`, all `t i = 0`).
3. `kp`, `w0_le`: the gas lemma `G7J` and the bound of the activities `G5J` for the plain gas, from the numbers `Num` and the bounds `Good`.
4. `gas_sum`, `num_small`: the sum over all polymers is at most `4 R³ · 3 ε₂`, and `12 ε₂ ≤ κ₀/10⁶`.
-/

set_option autoImplicit false

open Finset MeasureTheory Matrix
open scoped BigOperators Classical ENNReal
open NewLeanP5 ShipGas

namespace PaperLean

noncomputable section

namespace NTGas

section Abs

open PolymerGas PolymerGas.PolymerSystem

/-- the partition function of a polymer gas with the Kotecky-Preiss condition is between `exp (∓ ∑ |z| e^a)`. -/
theorem bulk {T : Type} [Fintype T] {S : PolymerSystem T} {z : T → ℂ} {a : T → ℝ} (h : S.KP z a) {w : T → ℂ} (hw : ∀ X, ‖w X‖ ≤ ‖z X‖) {m : ℝ}
    (hm : ∑ X, ‖z X‖ * Real.exp (a X) ≤ m) : Real.exp (-m) ≤ ‖S.Z w‖ ∧ ‖S.Z w‖ ≤ Real.exp m := by
  constructor
  · obtain ⟨h1, h2, _⟩ := h.dob univ
    have h3 := h2 ∅ (empty_subset _)
    rw [Zon_empty] at h3
    have h4 : ∏ Y ∈ univ \ (∅ : Finset T), (1 + ‖z Y‖ * Real.exp (a Y)) ≤ Real.exp m := by
      rw [sdiff_empty]
      refine le_trans (prod_le_prod₀ (fun Y _ => by positivity) (fun Y _ => ?_)) (le_trans (Real.exp_sum univ fun Y => ‖z Y‖ * Real.exp (a Y)).ge (Real.exp_le_exp.2 hm))
      have := Real.add_one_le_exp (‖z Y‖ * Real.exp (a Y))
      linarith
    have h5 := (h.Zon_lower univ hw).2
    rw [Z_eq_Zon]
    refine le_trans ?_ h5
    have h6 : 1 ≤ S.Zon univ (fun X => -‖z X‖) * Real.exp m := h3.trans (mul_le_mul_of_nonneg_left h4 h1.le)
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    linarith
  · unfold PolymerSystem.Z
    calc ‖∑ A ∈ univ.filter S.Compatible, ∏ X ∈ A, w X‖ ≤ ∑ A ∈ univ.filter S.Compatible, ∏ X ∈ A, ‖w X‖ :=
          (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun A _ => norm_prod _ _))
      _ ≤ ∑ A ∈ (univ : Finset T).powerset, ∏ X ∈ A, ‖w X‖ := sum_le_sum_of_subset_of_nonneg (fun A _ => mem_powerset.2 (subset_univ _)) fun A _ _ => prod_nonneg fun _ _ => norm_nonneg _
      _ = ∏ X, (1 + ‖w X‖) := (prod_one_add univ).symm
      _ ≤ Real.exp m := by
          refine le_trans (prod_le_prod₀ (fun Y _ => by positivity) (fun Y _ => ?_)) (le_trans (Real.exp_sum univ fun Y => ‖z Y‖ * Real.exp (a Y)).ge (Real.exp_le_exp.2 hm))
          have h1 := Real.add_one_le_exp (‖z Y‖ * Real.exp (a Y))
          have h2 : ‖z Y‖ ≤ ‖z Y‖ * Real.exp (a Y) := le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp (h.1 Y))
          linarith [hw Y]

end Abs

section Plain

variable {R : ℕ} [NeZero R] {C : Type} [Fintype C] (Q : Matrix (A0Var R) (A0Var R) ℝ) (supp : Fin 2 ⊕ C → Finset (Cube R)) (rem : Fin 2 ⊕ C → Finset (A0Var R))
  (φ : Finset (Fin 2 ⊕ C) → (A0Var R → ℝ) → ℂ) (a : C → ℝ) (len : C → ℕ) (P : RecB.GenPSBP3.GGSkel.GGParams) (D : ℕ)

/-- the activities of the polymers without marks. -/
def w0 (l : Let) (X : (frP supp a len P D).PolyK2) : ℂ :=
  (∏ _i ∈ (frP supp a len P D).IX X, (0 : ℂ)) * PJ113J.rhoAJ (frP supp a len P D) (JpP supp a len P D) (Mom (frP supp a len P D) (JpP supp a len P D) Q (remF supp rem a len P D) (φF supp φ a len P D) l) X

/-- the coefficient of no marks is the partition function of the gas of the polymers without marks. -/
theorem Z_w0 (l : Let) (hne : ∀ p, (supp p).Nonempty) : (PJ113J.psysJ (frP supp a len P D) (JpP supp a len P D)).Z (w0 Q supp rem φ a len P D l) = ZB D Q supp rem φ ∅ := by
  rw [← ZBJ_up Q supp rem φ a len P D hne l ∅]
  unfold PolymerGas.PolymerSystem.Z PJ113J.ZBJ
  symm
  refine sum_subset_zero_on_sdiff (fun A hA => ?_) (fun A hA => ?_) (fun A hA => ?_)
  · exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hA).2.1⟩
  · obtain ⟨h1, h2⟩ := mem_sdiff.1 hA
    have h3 : A.biUnion (frP supp a len P D).IX ≠ ∅ := fun h => h2 (mem_filter.2 ⟨mem_univ _, (mem_filter.1 h1).2, h⟩)
    obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.2 h3
    obtain ⟨X, hX, hi⟩ := mem_biUnion.1 hi
    refine prod_eq_zero hX ?_
    unfold w0
    rw [prod_eq_zero hi rfl, zero_mul]
  · refine prod_congr rfl fun X hX => ?_
    have h2 : (frP supp a len P D).IX X = ∅ := by
      refine subset_empty.1 fun i hi => ?_
      rw [← (mem_filter.1 hA).2.2]
      exact mem_biUnion.2 ⟨X, hX, hi⟩
    unfold w0
    rw [h2, prod_empty, one_mul]

/-- the weights of the gas lemma. -/
def rh (l : Let) (X : (frP supp a len P D).PolyK2) : ℝ :=
  PJ113J.rhoHatJ (frP supp a len P D) (JpP supp a len P D) P (Lsp l D) (ShipGas.Kl P) (ShipGas.Cl supp a len P D) ((frP supp a len P D).rStarG P) X
def bb (l : Let) (X : (frP supp a len P D).PolyK2) : ℝ := PJ113J.aJ (frP supp a len P D) P (Lsp l D) (ShipGas.Kl P) (ShipGas.Cl supp a len P D) X

variable {Q supp rem φ a len P D}
variable {μ K ν κ₀ η ε : ℝ} {c : Fin 2 → ℝ} {l : Let}

theorem numJ (hN : Num P l μ K ν κ₀ η ε D) : PJ113J.NumJ P (ShipGas.Kl P) (JpP supp a len P D).H := by
  refine ⟨le_rfl, ?_, le_rfl, ?_, hN.hop⟩
  · show 0 ≤ 2 * P.ε₂
    linarith [hN.e2]
  · show ((0 : ℕ) : ℝ) * _ ≤ (0 : ℝ)
    rw [Nat.cast_zero, zero_mul]

theorem rStar_nonneg (hN : Num P l μ K ν κ₀ η ε D) (i : Fin 2) : 0 ≤ (frP supp a len P D).rStarG P i := mul_nonneg hN.e2.le (Real.exp_pos _).le

theorem kp (hN : Num P l μ K ν κ₀ η ε D) (h : Good μ K ν κ₀ η ε D Q supp rem φ c a len) :
    (∀ v : A0Var R, ∑ X ∈ univ.filter (fun X : (frP supp a len P D).PolyK2 => v ∈ (frP supp a len P D).WX X), rh supp a len P D l X * Real.exp (bb supp a len P D l X) ≤ 3 * P.ε₂) ∧
    (PJ113J.psysJ (frP supp a len P D) (JpP supp a len P D)).KP (fun X => ((rh supp a len P D l X : ℝ) : ℂ)) (bb supp a len P D l) := by
  have hgeo := frF_geom (fun i => supp (Sum.inl i)) C (fun x => supp (Sum.inr x)) a len P D hN.NV (fun i => h.supp_ne _)
    (fun i j hij => h.marks_disj i j hij) (fun x => h.supp_ne _) (fun x => by
      obtain ⟨E, hE, hc⟩ := h.graph x
      exact graph_lab (supp (Sum.inr x)) (len x) E hE hc)
  exact PJ137J.G7J_of_roots_PJ137 PJ136J.RootsJ_PJ136 (frP supp a len P D) P (Lsp l D) (JpP supp a len P D) (ShipGas.Cl supp a len P D) (ShipGas.Kl P) (fun _ => ∅)
    ((frP supp a len P D).rStarG P) hN.numG hN.numS (numJ hN) hgeo (frF_ball _ C _ a len P D (Lsp l D) hN.NV) (frF_weights _ C _ a len P D h.a_nonneg _ rfl) (cstar_plain Q supp rem φ a len P D hN h)
    ⟨fun _ _ hJ => Or.inl hJ, fun _ => Nat.zero_le _, fun _ _ hq => absurd hq (Finset.notMem_empty _)⟩ (fun i => ⟨rStar_nonneg hN i, le_rfl⟩)

theorem w0_le (hN : Num P l μ K ν κ₀ η ε D) (h : Good μ K ν κ₀ η ε D Q supp rem φ c a len) (X : (frP supp a len P D).PolyK2) :
    ‖w0 Q supp rem φ a len P D l X‖ ≤ rh supp a len P D l X := by
  have hact := fun X => act_le Q supp rem φ a len P D h l hN.ok hN.vol hN.lam hN.th.le (Lsp l D) rfl hN.nu hN.a X
  exact (G5J_PJ113 (frP supp a len P D) P (Lsp l D) (JpP supp a len P D)
      (Mom (frP supp a len P D) (JpP supp a len P D) Q (remF supp rem a len P D) (φF supp φ a len P D) l) (ShipGas.Cl supp a len P D) (ShipGas.Kl P) c ((frP supp a len P D).rStarG P) (fun _ => 0)
      hN.numG hN.numS (numJ hN) (frF_weights _ C _ a len P D h.a_nonneg _ rfl) h.c_nonneg (fun i => by rw [norm_zero, zero_mul]; exact rStar_nonneg hN i) X).2 ⟨fun X _ => hact X, fun X _ => hact X⟩

theorem card_labels (R : ℕ) [NeZero R] : (Fintype.card (A0Var R) : ℝ) ≤ 4 * (R : ℝ) ^ 3 := by
  have h1 := lab_card (univ : Finset (Cube R))
  have h2 : lab (univ : Finset (Cube R)) = univ := by ext u; simp [lab]
  have h3 : (univ : Finset (Cube R)).card = R ^ 3 := by
    rw [Finset.card_univ]
    simp [Cube]
  rw [h2, Finset.card_univ, h3] at h1
  exact_mod_cast h1

theorem gas_sum (hN : Num P l μ K ν κ₀ η ε D) (h : Good μ K ν κ₀ η ε D Q supp rem φ c a len) :
    ∑ X, rh supp a len P D l X * Real.exp (bb supp a len P D l X) ≤ 4 * (R : ℝ) ^ 3 * (3 * P.ε₂) := by
  have hne : ∀ X : (frP supp a len P D).PolyK2, ∃ v, v ∈ (frP supp a len P D).WX X := fun X => by
    obtain ⟨A, hA⟩ := X.2.2
    obtain ⟨v, hv⟩ := ShipGas.psupp_ne supp a len P D h.supp_ne A
    exact ⟨v, mem_biUnion.2 ⟨A, hA, hv⟩⟩
  have h0 : ∀ X : (frP supp a len P D).PolyK2, 0 ≤ rh supp a len P D l X * Real.exp (bb supp a len P D l X) := fun X => mul_nonneg ((norm_nonneg _).trans (w0_le hN h X)) (Real.exp_pos _).le
  calc ∑ X, rh supp a len P D l X * Real.exp (bb supp a len P D l X)
      ≤ ∑ X, ∑ v : A0Var R, (if v ∈ (frP supp a len P D).WX X then rh supp a len P D l X * Real.exp (bb supp a len P D l X) else 0) := by
        refine sum_le_sum fun X _ => ?_
        obtain ⟨v, hv⟩ := hne X
        refine le_trans (le_of_eq (if_pos hv).symm) (single_le_sum (f := fun v => if v ∈ (frP supp a len P D).WX X then rh supp a len P D l X * Real.exp (bb supp a len P D l X) else 0) (fun v _ => ?_) (mem_univ v))
        split_ifs
        · exact h0 X
        · exact le_rfl
    _ = ∑ v : A0Var R, ∑ X ∈ univ.filter (fun X : (frP supp a len P D).PolyK2 => v ∈ (frP supp a len P D).WX X), rh supp a len P D l X * Real.exp (bb supp a len P D l X) := by
        rw [sum_comm]
        exact sum_congr rfl fun v _ => (sum_filter _ _).symm
    _ ≤ ∑ _v : A0Var R, 3 * P.ε₂ := sum_le_sum fun v _ => (kp hN h).1 v
    _ = (Fintype.card (A0Var R) : ℝ) * (3 * P.ε₂) := by rw [sum_const, card_univ, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (card_labels R) (by linarith [hN.e2])

theorem num_small (hN : Num P l μ K ν κ₀ η ε D) : 12 * P.ε₂ ≤ κ₀ / 1000000 := by
  obtain ⟨_, _, _, _, _, h6, _⟩ := hN.numS
  have h1 : 4 ≤ PJ78S.VDc P (Lsp l D) := by
    have a1 : (4 : ℝ) ≤ (P.NVar : ℝ) := by exact_mod_cast hN.NV
    have a2 : (1 : ℝ) ≤ (2 * ((Lsp l D).Dc : ℝ) + 1) ^ 3 := one_le_pow₀ (by have : (0 : ℝ) ≤ ((Lsp l D).Dc : ℝ) := Nat.cast_nonneg _; linarith)
    unfold PJ78S.VDc
    nlinarith
  have h2 : (10 : ℝ) ^ (-355000 : ℤ) ≤ (10 : ℝ) ^ (-7 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have h3 : 0 < (10 : ℝ) ^ (-355000 : ℤ) := by positivity
  have h4 : 8 * P.ε₂ ≤ (10 : ℝ) ^ (-355000 : ℤ) * P.a := by nlinarith [hN.e2]
  have h5 : 0 < P.a := by
    by_contra h
    push Not at h
    have : (10 : ℝ) ^ (-355000 : ℤ) * P.a ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h3.le h
    linarith [hN.e2]
  have h7 : (10 : ℝ) ^ (-355000 : ℤ) * P.a ≤ (10 : ℝ) ^ (-7 : ℤ) * P.a := mul_le_mul_of_nonneg_right h2 h5.le
  have h8 : (10 : ℝ) ^ (-7 : ℤ) = 1 / 10000000 := by norm_num
  rw [h8] at h7
  linarith [hN.k1]

theorem gas_bulk (hN : Num P l μ K ν κ₀ η ε D) (h : Good μ K ν κ₀ η ε D Q supp rem φ c a len) :
    Real.exp (-(κ₀ / 1000000 * (R : ℝ) ^ 3)) ≤ ‖ZB D Q supp rem φ ∅‖ ∧ ‖ZB D Q supp rem φ ∅‖ ≤ Real.exp (κ₀ / 1000000 * (R : ℝ) ^ 3) := by
  have h1 : ∀ X, ‖((rh supp a len P D l X : ℝ) : ℂ)‖ = rh supp a len P D l X := fun X => by
    rw [Complex.norm_real, Real.norm_of_nonneg ((norm_nonneg _).trans (w0_le hN h X))]
  rw [← Z_w0 Q supp rem φ a len P D l h.supp_ne]
  refine bulk (kp hN h).2 (fun X => (w0_le hN h X).trans (h1 X).ge) ?_
  rw [sum_congr rfl fun X _ => by rw [h1 X]]
  refine (gas_sum hN h).trans ?_
  have h2 : (0 : ℝ) ≤ (R : ℝ) ^ 3 := by positivity
  nlinarith [mul_le_mul_of_nonneg_right (num_small hN) h2]

end Plain

end NTGas

/-- **A1.** -/
theorem gasBulk : GasBulk := by
  intro μ K ν κ₀ η hμ hν hκ hη
  obtain ⟨P, l, D, ε, hε, hN⟩ := exists_num (K := K) hμ hν hκ hη
  exact ⟨D, ε, hε, fun R _ C _ Q supp rem φ c a len h => NTGas.gas_bulk hN h⟩

end

end PaperLean

#print axioms PaperLean.gasBulk
