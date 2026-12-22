import HxE
import PaperFormProof

/-! # HExOf, part F: decay between blocks, with constants that are the same for all levels and tori -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false

open Finset Matrix
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

namespace LitG

open ToP (Ssh shell Ssh_nonneg)
open NewLeanP5 (dT)

/-! ## the rules of part B with existential constants -/

theorem uIn {δ₁ C₁ δ₂ C₂ : ℝ} (a1 : 0 < δ₁) (a2 : 0 < C₁) (b1 : 0 < δ₂) (b2 : 0 < C₂) : ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ {Q ι : Type} [Fintype Q] [Fintype ι] {d : Q → Q → ℕ} (hQ : Cubes Q d) {w : ℝ} (hw : 0 ≤ w) {π : ι → Q} {f g : ι → ℝ} {y y' : Q},
    Dc d w π C₁ δ₁ f y → Dc d w π C₂ δ₂ g y' → |w * ∑ x, f x * g x| ≤ C * Real.exp (-δ * (d y y' : ℝ)) := by
  have hm : 0 < min δ₁ δ₂ := lt_min a1 b1
  refine ⟨min δ₁ δ₂ / 2, C₁ * C₂ * Ssh (min δ₁ δ₂ / 2) + 1, by positivity, by have := Ssh_nonneg (min δ₁ δ₂ / 2); positivity, ?_⟩
  intro Q ι _ _ d hQ w hw π f g y y' hf hg
  have h1 := Dc.inn hQ hw hm a2.le b2.le (hf.mono le_rfl (min_le_left _ _) a2.le) (hg.mono le_rfl (min_le_right _ _) b2.le)
  exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)

theorem uMM (n₀ : ℕ) {δ₁ C₁ δ₂ C₂ : ℝ} (a1 : 0 < δ₁) (a2 : 0 < C₁) (b1 : 0 < δ₂) (b2 : 0 < C₂) : ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ {Q κ : Type} [Fintype Q] [Fintype κ] {d : Q → Q → ℕ} (hQ : Cubes Q d) (cb : κ → Q) (hn : ∀ q, (univ.filter fun k => cb k = q).card ≤ n₀)
    {a b : κ → ℝ} {y y' : Q}, (∀ k, |a k| ≤ C₁ * Real.exp (-δ₁ * (d (cb k) y : ℝ))) → (∀ k, |b k| ≤ C₂ * Real.exp (-δ₂ * (d (cb k) y' : ℝ))) → |∑ k, a k * b k| ≤ C * Real.exp (-δ * (d y y' : ℝ)) := by
  have hm : 0 < min δ₁ δ₂ := lt_min a1 b1
  refine ⟨min δ₁ δ₂ / 2, C₁ * C₂ * (n₀ * Ssh (min δ₁ δ₂ / 2)) + 1, by positivity, by have := Ssh_nonneg (min δ₁ δ₂ / 2); positivity, ?_⟩
  intro Q κ _ _ d hQ cb hn a b y y' ha hb
  have h1 := mm' hQ cb hn hm a2.le b2.le (fun k => (ha k).trans (ex_mono (min_le_left _ _) le_rfl a2.le (Nat.cast_nonneg _))) (fun k => (hb k).trans (ex_mono (min_le_right _ _) le_rfl b2.le (Nat.cast_nonneg _)))
  exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)

theorem uLin (n₀ : ℕ) {δ₁ C₁ δ₂ C₂ : ℝ} (a1 : 0 < δ₁) (a2 : 0 < C₁) (b1 : 0 < δ₂) (b2 : 0 < C₂) : ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ {Q κ ι : Type} [Fintype Q] [Fintype κ] [Fintype ι] {d : Q → Q → ℕ} (hQ : Cubes Q d) {w : ℝ} (hw : 0 ≤ w) {π : ι → Q} (cb : κ → Q)
    (hn : ∀ q, (univ.filter fun k => cb k = q).card ≤ n₀) {a : κ → ℝ} {F : κ → ι → ℝ} {y : Q}, (∀ k, |a k| ≤ C₁ * Real.exp (-δ₁ * (d (cb k) y : ℝ))) → (∀ k, Dc d w π C₂ δ₂ (F k) (cb k)) → Dc d w π C δ (fun x => ∑ k, a k * F k x) y := by
  have hm : 0 < min δ₁ δ₂ := lt_min a1 b1
  refine ⟨min δ₁ δ₂ / 2, C₁ * C₂ * (n₀ * Ssh (min δ₁ δ₂ / 2)) + 1, by positivity, by have := Ssh_nonneg (min δ₁ δ₂ / 2); positivity, ?_⟩
  intro Q κ ι _ _ _ d hQ w hw π cb hn a F y ha hF
  have h1 := Dc.lin hQ hw cb hn hm a2.le b2.le (fun k => (ha k).trans (ex_mono (min_le_left _ _) le_rfl a2.le (Nat.cast_nonneg _))) fun k => (hF k).mono le_rfl (min_le_right _ _) b2.le
  exact h1.mono (by linarith) le_rfl (by have := Ssh_nonneg (min δ₁ δ₂ / 2); positivity)

theorem uAdd {δ₁ C₁ δ₂ C₂ : ℝ} (a1 : 0 < δ₁) (a2 : 0 < C₁) (b1 : 0 < δ₂) (b2 : 0 < C₂) : ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ {Q ι : Type} [Fintype Q] [Fintype ι] {d : Q → Q → ℕ} {w : ℝ} (hw : 0 ≤ w) {π : ι → Q} {f g : ι → ℝ} {y : Q},
    Dc d w π C₁ δ₁ f y → Dc d w π C₂ δ₂ g y → Dc d w π C δ (fun x => f x + g x) y :=
  ⟨min δ₁ δ₂, C₁ + C₂, lt_min a1 b1, by positivity, @fun Q ι _ _ d w hw π f g y hf hg z => (bn_add hw _ _ z).trans ((add_le_add ((hf.mono le_rfl (min_le_left _ _) a2.le) z) ((hg.mono le_rfl (min_le_right _ _) b2.le) z)).trans (le_of_eq (by ring)))⟩

/-- the norm over a block, for any way to decide the block. -/
theorem bn_val {Q ι : Type} [Fintype ι] (w : ℝ) (π : ι → Q) (f : ι → ℝ) (z : Q) [D : DecidablePred fun x => π x = z] : bn w π f z = Real.sqrt (w * ∑ x ∈ univ.filter (fun x => π x = z), f x ^ 2) := by
  unfold bn; congr!
theorem Dc.of_sq' {Q ι : Type} [Fintype Q] [Fintype ι] {d : Q → Q → ℕ} {w : ℝ} {π : ι → Q} [D : ∀ z, DecidablePred fun x => π x = z] (hw : 0 ≤ w) {C δ : ℝ} (hC : 0 ≤ C) {f : ι → ℝ} {y : Q}
    (h : ∀ z, w * ∑ x ∈ univ.filter (fun x => π x = z), f x ^ 2 ≤ C * Real.exp (-δ * (d z y : ℝ))) : Dc d w π (Real.sqrt C) (δ / 2) f y :=
  Dc.of_sq hw hC fun z => (le_of_eq (by congr!)).trans (h z)

/-! ## the lattices -/

section Lat
variable {M N : ℕ} [NeZero M] {h : ℕ}

/-- the cube of a fine bond. -/
def pB (N h : ℕ) {M : ℕ} (b : Bo (side M N)) : Si (side M h) := prj N h b.1

theorem lab1 (q : Si (side M h)) : (univ.filter fun k : Si (side M h) => (fun y => y) k = q).card ≤ 1 := by simp [filter_eq']
theorem lab3 (q : Si (side M h)) : (univ.filter fun k : Bo (side M h) => k.1 = q).card ≤ 3 := by
  have : (univ.filter fun k : Bo (side M h) => k.1 = q) = univ.image fun μ : Fin 3 => (q, μ) := by ext ⟨x, μ⟩; simp [eq_comm]
  rw [this]; exact card_image_le.trans (by simp)

theorem sum_pB (f : Bo (side M N) → ℝ) (z : Si (side M h)) : ∑ b ∈ univ.filter (fun b : Bo (side M N) => pB N h b = z), f b = ∑ μ : Fin 3, ∑ x ∈ univ.filter (fun x : Si (side M N) => prj N h x = z), f (x, μ) := by
  simp only [sum_filter]
  rw [Fintype.sum_prod_type_right]; rfl

theorem card_fb (hh : h ≤ N) (z : Si (side M h)) : wt N h * ((univ.filter fun x : Si (side M N) => prj N h x = z).card : ℝ) = 1 := by
  have hc : ((univ.filter fun x : Si (side M N) => prj N h x = z).card : ℝ) = 125 ^ (N - h) := by exact_mod_cast MiP.card_fib hh z
  unfold wt; rw [hc, ← mul_pow]; norm_num

/-- `‖QA‖² ≤ 2 ‖A‖²`. -/
theorem Qr_sq (q : QbF) (hh : h ≤ N) (A : Bo (side M N) → ℝ) : ∑ e : Bo (side M h), Qr h A e ^ 2 ≤ 2 * nS N h A := by
  have hw := (wt_pos N h).le
  have h1 : ∀ e : Bo (side M h), Qr h A e ^ 2 ≤ 2 * (wt N h * ∑ x, tent h e.2 e.1 x * A (x, e.2) ^ 2) := fun e => by
    rw [Qr_eq q hh]
    have t := fun x => ((q M N h hh).2.2 e.2 x).1 e.1
    have k1 : wt N h * ∑ x : Si (side M N), tent h e.2 e.1 x ≤ 2 := by
      have a1 : ∑ x : Si (side M N), tent h e.2 e.1 x ≤ ∑ x : Si (side M N), ((if prj N h x = e.1 then (1 : ℝ) else 0) + if prj N h x = e.1 + ev _ e.2 then 1 else 0) := sum_le_sum fun x _ => by
        by_cases h0 : tent h e.2 e.1 x = 0
        · rw [h0]; split_ifs <;> norm_num
        · rcases (t x).2.2 h0 with h2 | h2
          · rw [if_pos h2]; have := (t x).2.1; split_ifs <;> linarith
          · rw [if_pos h2]; have := (t x).2.1; split_ifs <;> linarith
      rw [sum_add_distrib, ← sum_filter, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_one] at a1
      calc _ ≤ wt N h * _ := mul_le_mul_of_nonneg_left a1 hw
        _ = 2 := by rw [mul_add, card_fb hh, card_fb hh]; norm_num
    have k2 := sum_mul_sq_le_sq_mul_sq univ (fun x => Real.sqrt (tent (M := M) (N := N) h e.2 e.1 x)) fun x => Real.sqrt (tent h e.2 e.1 x) * A (x, e.2)
    have k3 : ∀ x : Si (side M N), Real.sqrt (tent h e.2 e.1 x) * (Real.sqrt (tent h e.2 e.1 x) * A (x, e.2)) = tent h e.2 e.1 x * A (x, e.2) := fun x => by rw [← mul_assoc, Real.mul_self_sqrt (t x).1]
    have k4 : ∀ x : Si (side M N), (Real.sqrt (tent h e.2 e.1 x) * A (x, e.2)) ^ 2 = tent h e.2 e.1 x * A (x, e.2) ^ 2 := fun x => by rw [mul_pow, Real.sq_sqrt (t x).1]
    simp only [k3, k4, fun x : Si (side M N) => Real.sq_sqrt (t x).1] at k2
    have k5 : 0 ≤ ∑ x : Si (side M N), tent h e.2 e.1 x * A (x, e.2) ^ 2 := sum_nonneg fun x _ => mul_nonneg (t x).1 (sq_nonneg _)
    calc _ = wt N h ^ 2 * (∑ x, tent h e.2 e.1 x * A (x, e.2)) ^ 2 := by ring
      _ ≤ wt N h ^ 2 * ((∑ x : Si (side M N), tent h e.2 e.1 x) * ∑ x, tent h e.2 e.1 x * A (x, e.2) ^ 2) := by gcongr
      _ = (wt N h * ∑ x : Si (side M N), tent h e.2 e.1 x) * (wt N h * ∑ x, tent h e.2 e.1 x * A (x, e.2) ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right k1 (mul_nonneg hw k5)
  refine (sum_le_sum fun e _ => h1 e).trans ?_
  rw [← mul_sum, ← mul_sum]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_of_eq ?_) hw) (by norm_num)
  rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
  refine sum_congr rfl fun μ _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun x _ => by simp only []; rw [← sum_mul, ((q M N h hh).2.2 μ x).2, one_mul]

/-- the source `Q*` of one unit bond. -/
theorem Qs_one (e : Bo (side M h)) (b : Bo (side M N)) : Qs h (Pi.single e 1) b = if b.2 = e.2 then tent h e.2 e.1 b.1 else 0 := by
  unfold Qs
  obtain ⟨y, μ⟩ := e
  by_cases h1 : b.2 = μ
  · simp [Pi.single_apply, Prod.ext_iff, h1]
  · simp [Pi.single_apply, Prod.ext_iff, h1]

end Lat

abbrev DS (M N h : ℕ) [NeZero M] (C δ : ℝ) (f : Si (side M N) → ℝ) (y : Si (side M h)) : Prop := Dc (dT (M := side M h)) (wt N h) (prj N h) C δ f y
abbrev DB (M N h : ℕ) [NeZero M] (C δ : ℝ) (f : Bo (side M N) → ℝ) (y : Si (side M h)) : Prop := Dc (dT (M := side M h)) (wt N h) (pB N h) C δ f y

/-! ## the decay of the pieces -/

/-- `Y` and `dY`. -/
theorem uY (hY : YDec) : ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ (M N h : ℕ) [NeZero M], h < N → ∀ (S : Sol M N h) (y : Si (side M h)), DS M N h C δ (S.Y y) y ∧ DB M N h C δ (gr1 h (S.Y y)) y := by
  obtain ⟨δ, c, hδ, hc, H⟩ := hY
  refine ⟨δ / 2, Real.sqrt c, by positivity, Real.sqrt_pos.2 hc, fun M N h _ hh S y => ?_⟩
  have h1 := H M N h hh y (S.Y y) fun x => S.hY y x
  have n0 : ∀ (f : Si (side M N) → ℝ) z, 0 ≤ nQ h f z := fun f z => mul_nonneg (wt_pos _ _).le (sum_nonneg fun _ _ => sq_nonneg _)
  constructor
  · refine Dc.of_sq' (wt_pos _ _).le hc.le fun z => ?_
    have := sum_nonneg fun (ν : Fin 3) (_ : ν ∈ univ) => n0 (Dn h ν (S.Y y)) z
    exact (le_add_of_nonneg_right this).trans (h1 z)
  · refine Dc.of_sq' (wt_pos _ _).le hc.le fun z => ?_
    rw [sum_pB, mul_sum]
    exact (le_add_of_nonneg_left (n0 _ z)).trans (h1 z)

/-- the inverse `G` keeps decay. -/
theorem uG (q : QbF) (hT : TentD) {δ₁ C₁ : ℝ} (a1 : 0 < δ₁) (a2 : 0 < C₁) : ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ (M N h : ℕ) [NeZero M], h < N → ∀ (S : Sol M N h) (u : Bo (side M N) → ℝ) (y : Si (side M h)), DB M N h C₁ δ₁ u y → DB M N h C δ (S.G u) y := by
  obtain ⟨δ₀, c, hδ, hc, H⟩ := hT
  have hm : 0 < min δ₁ (δ₀ / 2) := lt_min a1 (by positivity)
  refine ⟨min δ₁ (δ₀ / 2) / 2, Real.sqrt c * C₁ * Ssh (min δ₁ (δ₀ / 2) / 2) + 1, by positivity, by have := Ssh_nonneg (min δ₁ (δ₀ / 2) / 2); positivity, fun M N h _ hh S u y hu z => ?_⟩
  have hw := (wt_pos N h).le
  set m := min δ₁ (δ₀ / 2) with hm'
  -- the parts of `u`
  let U : Si (side M h) → Bo (side M N) → ℝ := fun y' b => if pB N h b = y' then u b else 0
  have h1 : u = fun b => ∑ y', (1 : ℝ) * U y' b := funext fun b => by simp [U]
  have h2 : S.G u = fun b => ∑ y', (1 : ℝ) * S.G (U y') b := by
    rw [← S.lnG.sum univ (fun _ => 1) U]; exact congrArg S.G h1
  have h3 : ∀ y', bn (wt N h) (pB N h) (S.G (U y')) z ≤ Real.sqrt c * Real.exp (-(δ₀ / 2) * (dT z y' : ℝ)) * bn (wt N h) (pB N h) u y' := fun y' => by
    rw [bn_val (f := S.G (U y'))]
    refine Real.sqrt_le_iff.2 ⟨mul_nonneg (by positivity) (bn0 _ _), ?_⟩
    have k1 := H M N h hh (S.G (U y')) (U y') y' (fun b hb => if_neg hb) (fun β => S.G_fB q hh.le (U y') β) z
    have k2 : nS N h (U y') = bn (wt N h) (pB N h) u y' ^ 2 := by
      rw [bn_val, Real.sq_sqrt (mul_nonneg hw (sum_nonneg fun _ _ => sq_nonneg _))]; unfold nS; rw [sum_filter]; congr 1
      exact sum_congr rfl fun b _ => by simp only [U]; split_ifs <;> simp
    rw [k2] at k1
    refine k1.trans (le_of_eq ?_)
    rw [mul_pow, mul_pow, Real.sq_sqrt hc.le, ← Real.exp_nat_mul]; congr 3; push_cast; ring
  rw [h2]
  refine (bn_sum hw univ (fun y' b => (1 : ℝ) * S.G (U y') b) z).trans ?_
  simp only [one_mul]
  calc _ ≤ ∑ y', (Real.sqrt c * C₁) * (Real.exp (-m * (dT y' z : ℝ)) * Real.exp (-m * (dT y' y : ℝ))) := sum_le_sum fun y' _ => by
        refine (h3 y').trans ?_
        have e1 : Real.exp (-(δ₀ / 2) * (dT z y' : ℝ)) ≤ Real.exp (-m * (dT y' z : ℝ)) := by
          rw [MiP.cubesT.symm]; exact Real.exp_le_exp.2 (by have := min_le_right δ₁ (δ₀ / 2); have : (0 : ℝ) ≤ (dT y' z : ℝ) := Nat.cast_nonneg _; nlinarith)
        have e2 := (hu.mono le_rfl (min_le_left δ₁ (δ₀ / 2)) a2.le) y'
        calc _ ≤ Real.sqrt c * Real.exp (-m * (dT y' z : ℝ)) * (C₁ * Real.exp (-m * (dT y' y : ℝ))) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left e1 (Real.sqrt_nonneg _)) e2 (bn0 _ _) (by positivity)
          _ = _ := by ring
    _ ≤ (Real.sqrt c * C₁) * (Ssh (m / 2) * Real.exp (-(m / 2) * (dT z y : ℝ))) := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (ex2 MiP.cubesT hm z y) (by positivity)
    _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

/-- the source of one unit bond. -/
theorem uQs (q : QbF) : ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ (M N h : ℕ) [NeZero M], h < N → ∀ e : Bo (side M h), DB M N h C δ (Qs h (Pi.single e 1)) e.1 := by
  refine ⟨1, 3 * Real.exp 1, one_pos, by positivity, fun M N h _ hh e z => ?_⟩
  have t := fun x => ((q M N h hh.le).2.2 e.2 x).1 e.1
  rw [bn_val]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  by_cases hz : dT z e.1 ≤ 1
  · have h1 : ∀ b : Bo (side M N), Qs h (Pi.single e 1) b ^ 2 ≤ 1 := fun b => by
      rw [Qs_one]; split_ifs
      · exact pow_le_one₀ (t _).1 (t _).2.1
      · norm_num
    calc _ ≤ wt N h * ∑ b ∈ univ.filter (fun b : Bo (side M N) => pB N h b = z), (1 : ℝ) := mul_le_mul_of_nonneg_left (sum_le_sum fun b _ => h1 b) (wt_pos _ _).le
      _ = 3 := by rw [sum_pB]; simp only [sum_const, nsmul_eq_mul, mul_one, card_univ, Fintype.card_fin]; rw [mul_left_comm, card_fb hh.le]; norm_num
      _ ≤ (3 * 1) ^ 2 := by norm_num
      _ ≤ (3 * Real.exp 1 * Real.exp (-1 * (dT z e.1 : ℝ))) ^ 2 := by
          have : (1 : ℝ) ≤ Real.exp 1 * Real.exp (-1 * (dT z e.1 : ℝ)) := by
            rw [← Real.exp_add]; refine Real.one_le_exp ?_
            have : (dT z e.1 : ℝ) ≤ 1 := by exact_mod_cast hz
            linarith
          rw [mul_assoc]; gcongr
  · have h1 : ∀ b ∈ univ.filter (fun b : Bo (side M N) => pB N h b = z), Qs h (Pi.single e 1) b ^ 2 = 0 := fun b hb => by
      have h2 : prj N h b.1 = z := (mem_filter.1 hb).2
      rw [Qs_one]; split_ifs
      · by_contra h3
        have h4 : tent h e.2 e.1 b.1 ≠ 0 := fun h5 => h3 (by rw [h5]; norm_num)
        refine hz ?_
        rcases (t b.1).2.2 h4 with h5 | h5
        · rw [← h2, h5, MiP.dT_self]; exact Nat.zero_le _
        · rw [← h2, h5, MiP.cubesT.symm]; exact MiP.dT_ev1 _ _
      · norm_num
    rw [sum_eq_zero h1, mul_zero]; positivity

end LitG

end

end PaperLean

#print axioms PaperLean.LitG.uY
#print axioms PaperLean.LitG.uG
#print axioms PaperLean.LitG.uQs
#print axioms PaperLean.LitG.Qr_sq
