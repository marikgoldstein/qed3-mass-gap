import ShipBase.B2
import RecB.GenPK80.GTiObj4

set_option autoImplicit false

noncomputable section

open MeasureTheory Finset

open scoped Classical

namespace RecB.GenPK110.GTiT125

open RecB.GenPK80.GTiIface

open RecB.GenP1663.BprimeT (cd tg_cd_comm tg_cd_self tg_cd_triangle tg_exists_cast_cd tg_card_ball1_le)

variable {M : ℕ} [NeZero M]

lemma cubeDist1_eq (x y : NewLeanP5.Cube M) : cubeDist1 x y = ∑ k, cd (x k) (y k) := rfl

lemma cubeDist1_comm (x y : NewLeanP5.Cube M) : cubeDist1 x y = cubeDist1 y x := by
  rw [cubeDist1_eq, cubeDist1_eq]
  exact Finset.sum_congr rfl fun k _ => tg_cd_comm _ _

lemma cubeDist1_self (x : NewLeanP5.Cube M) : cubeDist1 x x = 0 := by
  rw [cubeDist1_eq]
  simp [tg_cd_self]

lemma cubeDist1_triangle (x y z : NewLeanP5.Cube M) : cubeDist1 x z ≤ cubeDist1 x y + cubeDist1 y z := by
  rw [cubeDist1_eq, cubeDist1_eq, cubeDist1_eq, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun k _ => tg_cd_triangle _ _ _

lemma dVar_comm (u v : NewLeanP5.A0Var M) : dVar u v = dVar v u := cubeDist1_comm _ _

lemma dVar_self (u : NewLeanP5.A0Var M) : dVar u u = 0 := cubeDist1_self _

lemma dVar_triangle (x y z : NewLeanP5.A0Var M) : dVar x z ≤ dVar x y + dVar y z :=
  cubeDist1_triangle _ _ _

abbrev g1 (μ : ℝ) (k : ℤ) : ℝ := Real.exp (-μ * |((k : ℤ) : ℝ)|)

lemma summable_g1 {μ : ℝ} (hμ : 0 < μ) : Summable (g1 μ) := by
  have hgeo : Summable (fun n : ℕ => Real.exp (-μ) ^ n) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.2 (by linarith))
  have h1 : (fun n : ℕ => g1 μ (n : ℤ)) = fun n : ℕ => Real.exp (-μ) ^ n := by
    funext n
    simp only [g1, Int.cast_natCast, Nat.abs_cast]
    rw [← Real.exp_nat_mul]
    ring_nf
  have h2 : (fun n : ℕ => g1 μ (-(n : ℤ))) = fun n : ℕ => Real.exp (-μ) ^ n := by
    funext n
    simp only [g1, Int.cast_neg, Int.cast_natCast, abs_neg, Nat.abs_cast]
    rw [← Real.exp_nat_mul]
    ring_nf
  exact Summable.of_nat_of_neg (h1 ▸ hgeo) (h2 ▸ hgeo)

lemma smu_term_eq (μ : ℝ) (x : Fin 3 → ℤ) :
    Real.exp (-μ * ∑ k, |((x k : ℤ) : ℝ)|) = ∏ k, g1 μ (x k) := by
  rw [Finset.mul_sum, Real.exp_sum]

lemma summable_smu {μ : ℝ} (hμ : 0 < μ) :
    Summable (fun x : Fin 3 → ℤ => Real.exp (-μ * ∑ k, |((x k : ℤ) : ℝ)|)) := by
  refine summable_of_sum_le (c := (∑' k : ℤ, g1 μ k) ^ 3) (fun x => (Real.exp_pos _).le) ?_
  intro u
  set t : Fin 3 → Finset ℤ := fun k => u.image (fun x => x k) with ht
  have hsub : u ⊆ Fintype.piFinset t := by
    intro x hx
    rw [Fintype.mem_piFinset]
    intro k
    exact mem_image_of_mem _ hx
  calc ∑ x ∈ u, Real.exp (-μ * ∑ k, |((x k : ℤ) : ℝ)|)
      ≤ ∑ x ∈ Fintype.piFinset t, Real.exp (-μ * ∑ k, |((x k : ℤ) : ℝ)|) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => (Real.exp_pos _).le
    _ = ∏ k, ∑ j ∈ t k, g1 μ j := by
        rw [Finset.prod_univ_sum]
        exact Finset.sum_congr rfl fun x _ => smu_term_eq μ x
    _ ≤ ∏ _k : Fin 3, ∑' j : ℤ, g1 μ j :=
        Finset.prod_le_prod₀ (fun k _ => Finset.sum_nonneg fun j _ => (Real.exp_pos _).le)
          fun k _ => (summable_g1 hμ).sum_le_tsum _ fun j _ => (Real.exp_pos _).le
    _ = (∑' j : ℤ, g1 μ j) ^ 3 := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

lemma smu_nonneg (μ : ℝ) : 0 ≤ Params.Smu μ := tsum_nonneg fun _ => (Real.exp_pos _).le

theorem lift (y : NewLeanP5.Cube M) : ∃ w : NewLeanP5.Cube M → (Fin 3 → ℤ), Function.Injective w ∧
    ∀ z, (∀ k, ((w z k : ℤ) : ZMod M) = z k - y k) ∧ ∑ k, (w z k).natAbs = cubeDist1 y z := by
  choose w hw using fun (z : NewLeanP5.Cube M) (k : Fin 3) => tg_exists_cast_cd (z k) (y k)
  refine ⟨w, ?_, fun z => ⟨fun k => (hw z k).1, ?_⟩⟩
  · intro z z' h
    funext k
    have h1 := (hw z k).1
    have h2 := (hw z' k).1
    rw [h] at h1
    have := h1.symm.trans h2
    exact sub_left_injective this
  · rw [cubeDist1_eq]
    exact Finset.sum_congr rfl fun k _ => by rw [(hw z k).2, tg_cd_comm]

theorem sum_exp_cubeDist1_le_smu {μ : ℝ} (hμ : 0 < μ) (y : NewLeanP5.Cube M) :
    ∑ z, Real.exp (-μ * (cubeDist1 y z : ℝ)) ≤ Params.Smu μ := by
  obtain ⟨w, hinj, hw⟩ := lift y
  have hterm : ∀ z, Real.exp (-μ * (cubeDist1 y z : ℝ)) = Real.exp (-μ * ∑ k, |((w z k : ℤ) : ℝ)|) := by
    intro z
    congr 2
    rw [← (hw z).2]
    push_cast
    exact Finset.sum_congr rfl fun k _ => by rw [Nat.cast_natAbs, Int.cast_abs]
  calc ∑ z, Real.exp (-μ * (cubeDist1 y z : ℝ))
      = ∑ x ∈ univ.image w, Real.exp (-μ * ∑ k, |((x k : ℤ) : ℝ)|) := by
        rw [Finset.sum_image fun a _ b _ h => hinj h]
        exact Finset.sum_congr rfl fun z _ => hterm z
    _ ≤ Params.Smu μ := (summable_smu hμ).sum_le_tsum _ fun _ _ => (Real.exp_pos _).le

theorem card_ball_cubeDist1_le (ρ : ℕ) (y : NewLeanP5.Cube M) :
    (univ.filter fun z => cubeDist1 y z ≤ ρ).card ≤ (2 * ρ + 1) ^ 3 := by
  have hsub : (univ.filter fun z => cubeDist1 y z ≤ ρ) ⊆
      Fintype.piFinset (fun k => univ.filter fun b : ZMod M => cd (y k) b ≤ ρ) := by
    intro z hz
    simp only [mem_filter, mem_univ, true_and] at hz
    rw [Fintype.mem_piFinset]
    intro k
    simp only [mem_filter, mem_univ, true_and]
    refine le_trans ?_ hz
    rw [cubeDist1_eq]
    exact Finset.single_le_sum (f := fun k => cd (y k) (z k)) (fun _ _ => Nat.zero_le _) (mem_univ k)
  refine (Finset.card_le_card hsub).trans ?_
  rw [Fintype.card_piFinset, Fin.prod_univ_three]
  have h0 := tg_card_ball1_le (y 0) ρ
  have h1 := tg_card_ball1_le (y 1) ρ
  have h2 := tg_card_ball1_le (y 2) ρ
  calc _ ≤ (2 * ρ + 1) * (2 * ρ + 1) * (2 * ρ + 1) := Nat.mul_le_mul (Nat.mul_le_mul h0 h1) h2
    _ = (2 * ρ + 1) ^ 3 := by ring

theorem card_own_fiber_le (z : NewLeanP5.Cube M) :
    (univ.filter fun v : NewLeanP5.A0Var M => NewLeanP5.own v = z).card ≤ 4 := by
  have hsub : (univ.filter fun v : NewLeanP5.A0Var M => NewLeanP5.own v = z) ⊆
      insert (Sum.inl z) (univ.image fun i : Fin 3 => (Sum.inr (z, i) : NewLeanP5.A0Var M)) := by
    intro v hv
    simp only [mem_filter, mem_univ, true_and] at hv
    rcases v with z' | ⟨z', i⟩
    · simp only [NewLeanP5.own] at hv
      subst hv
      exact mem_insert_self _ _
    · simp only [NewLeanP5.own] at hv
      subst hv
      exact mem_insert_of_mem (mem_image_of_mem _ (mem_univ i))
  refine (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans ?_)
  have := Finset.card_image_le (s := (univ : Finset (Fin 3)))
    (f := fun i : Fin 3 => (Sum.inr (z, i) : NewLeanP5.A0Var M))
  rw [Finset.card_univ, Fintype.card_fin] at this
  omega

theorem sum_exp_dVar_le {μ : ℝ} (hμ : 0 < μ) (N : ℕ) (hN : 4 ≤ N) (u : NewLeanP5.A0Var M) :
    ∑ v, Real.exp (-μ * (dVar u v : ℝ)) ≤ (N : ℝ) * Params.Smu μ := by
  have hfib := Finset.sum_fiberwise (s := (univ : Finset (NewLeanP5.A0Var M))) (g := NewLeanP5.own)
    (f := fun v => Real.exp (-μ * (cubeDist1 (NewLeanP5.own u) (NewLeanP5.own v) : ℝ)))
  unfold dVar
  rw [← hfib]
  calc ∑ z, ∑ v ∈ univ.filter (fun v => NewLeanP5.own v = z),
        Real.exp (-μ * (cubeDist1 (NewLeanP5.own u) (NewLeanP5.own v) : ℝ))
      = ∑ z, ((univ.filter (fun v : NewLeanP5.A0Var M => NewLeanP5.own v = z)).card : ℝ) *
          Real.exp (-μ * (cubeDist1 (NewLeanP5.own u) z : ℝ)) := by
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [Finset.sum_congr rfl (g := fun _ => Real.exp (-μ * (cubeDist1 (NewLeanP5.own u) z : ℝ)))
          (fun v hv => by rw [(mem_filter.1 hv).2]), Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ z, (N : ℝ) * Real.exp (-μ * (cubeDist1 (NewLeanP5.own u) z : ℝ)) := by
        refine Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
        have := card_own_fiber_le (M := M) z
        exact_mod_cast this.trans hN
    _ = (N : ℝ) * ∑ z, Real.exp (-μ * (cubeDist1 (NewLeanP5.own u) z : ℝ)) := by rw [Finset.mul_sum]
    _ ≤ (N : ℝ) * Params.Smu μ :=
        mul_le_mul_of_nonneg_left (sum_exp_cubeDist1_le_smu hμ _) (Nat.cast_nonneg _)

theorem card_dVar_ball_le (D₀ N : ℕ) (hN : 4 ≤ N) (u : NewLeanP5.A0Var M) :
    (univ.filter fun v => dVar u v ≤ D₀).card ≤ N * (2 * D₀ + 1) ^ 3 := by
  set s := (univ.filter fun v : NewLeanP5.A0Var M => dVar u v ≤ D₀) with hs
  have h1 : s.card ≤ 4 * (s.image NewLeanP5.own).card := by
    refine Finset.card_le_mul_card_image s 4 fun z _ => ?_
    refine (Finset.card_le_card ?_).trans (card_own_fiber_le z)
    intro v hv
    simp only [mem_filter, mem_univ, true_and] at hv ⊢
    exact hv.2
  have h2 : s.image NewLeanP5.own ⊆ univ.filter fun z => cubeDist1 (NewLeanP5.own u) z ≤ D₀ := by
    intro z hz
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hz
    rw [hs, mem_filter] at hv
    simp only [mem_filter, mem_univ, true_and]
    exact hv.2
  have h3 := (Finset.card_le_card h2).trans (card_ball_cubeDist1_le D₀ (NewLeanP5.own u))
  calc s.card ≤ 4 * (2 * D₀ + 1) ^ 3 := h1.trans (Nat.mul_le_mul_left 4 h3)
    _ ≤ N * (2 * D₀ + 1) ^ 3 := Nat.mul_le_mul_right _ hN

end RecB.GenPK110.GTiT125

end
