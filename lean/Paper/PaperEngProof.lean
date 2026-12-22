import PaperVaci
import PaperAvProof
import PaperAlgProof

/-!
# The energy, the fluctuations of one step, the curvature floor: proofs

Proofs of `EngRec`, `DatEq`, `FlucCoord`, `DensEq` (module `PaperEni`) and `CurvFloor`, `EnStep`, `EngCube`, `EngTot` (module `PaperVaci`). `DatEq`, `EngCube` and `EngTot` use `minF2` (a critical configuration of one height is critical at the next one) and `EnStep` uses `rsdEq`, both of the module `PaperAlgProof`. No hypotheses.
The constant of the second part of `CurvFloor` is `1 / 279936000 = 1 / (125 * 432² * 12)`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.deprecated false

open Finset MeasureTheory
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

namespace EnG

variable {M N : ℕ} [NeZero M]

/-! ## descending -/

theorem prj_top (x : Si (side M N)) : prj N N x = x := by
  unfold prj
  rw [desc_ge _ _ _ (lt_irrefl N)]
  exact emb_self (F := fun i => Si (side M i)) N x

theorem prj_step {h : ℕ} (hh : h < N) (x : Si (side M N)) : prj N h x = bl (n := side M h) (prj N (h + 1) x) := by
  unfold prj
  exact desc_lt _ _ _ hh

theorem Qb_top (A : Bf M N) : Qb N N A = A := by
  unfold Qb
  rw [desc_ge _ _ _ (lt_irrefl N)]
  exact emb_self (F := fun i => Bf M i) N A

theorem Qb_step {h : ℕ} (hh : h < N) (A : Bf M N) : Qb N h A = qbar (n := side M h) (Qb N (h + 1) A) := by
  unfold Qb
  exact desc_lt _ _ _ hh

/-- a site is `pt q t` if and only if its block is `q` and its offset is `t`. -/
theorem eq_pt_iff {n : ℕ} [NeZero n] (x : Si (5 * n)) (q : Si n) (t : Offs) : x = pt q t ↔ bl x = q ∧ off x = t := by
  constructor
  · rintro rfl; exact ⟨AvP.bl_pt q t, AvP.off_pt q t⟩
  · rintro ⟨rfl, rfl⟩; exact (AvP.pt_bl_off x).symm

/-- the sum over the elements that lie under a site splits into the 125 sums over the elements under the sites of its block. -/
theorem sum_split {n : ℕ} [NeZero n] {X E : Type} [Fintype X] [AddCommMonoid E] (g : X → Si (5 * n)) (f : X → E) (q : Si n) :
    ∑ x ∈ univ.filter (fun x => bl (g x) = q), f x = ∑ t : Offs, ∑ x ∈ univ.filter (fun x => g x = pt q t), f x := by
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hb : bl (g x) = q
  · rw [if_pos hb, Finset.sum_eq_single (off (g x))]
    · rw [if_pos ((eq_pt_iff _ _ _).2 ⟨hb, rfl⟩)]
    · intro t _ ht
      rw [if_neg]
      intro h; exact ht ((eq_pt_iff _ _ _).1 h).2.symm
    · intro h; exact absurd (mem_univ _) h
  · rw [if_neg hb]
    symm
    refine Finset.sum_eq_zero fun t _ => if_neg fun h => hb ((eq_pt_iff _ _ _).1 h).1

/-- the sum over the sites under `q` splits. -/
theorem sum_under {E : Type} [AddCommMonoid E] {h i : ℕ} (hi : h < i) (f : Si (side M i) → E) (q : Si (side M h)) :
    ∑ y ∈ univ.filter (fun y : Si (side M i) => prj i h y = q), f y =
      ∑ t : Offs, ∑ y ∈ univ.filter (fun y : Si (side M i) => @Eq (Si (side M (h + 1))) (prj i (h + 1) y) (pt (n := side M h) q t)), f y := by
  have e : (univ.filter fun y : Si (side M i) => prj i h y = q) = univ.filter fun y : Si (side M i) => bl (n := side M h) (prj i (h + 1) y) = q := by
    ext x; simp only [mem_filter, mem_univ, true_and, prj_step hi]
  rw [e]
  refine (sum_split (n := side M h) (fun y => prj i (h + 1) y) f q).trans (Finset.sum_congr rfl fun t _ => Finset.sum_congr ?_ fun _ _ => rfl)
  ext y; simp only [mem_filter, mem_univ, true_and]; exact Iff.rfl

/-- sums over a fine lattice by blocks. -/
theorem sum_blocks {n : ℕ} [NeZero n] {E : Type} [AddCommMonoid E] (f : Si (5 * n) → E) : ∑ x, f x = ∑ y : Si n, ∑ t : Offs, f (pt y t) := by
  rw [← Fintype.sum_prod_type']
  refine (Fintype.sum_equiv ⟨fun p : Si n × Offs => pt p.1 p.2, fun x => (bl x, off x), fun p => ?_, fun x => AvP.pt_bl_off x⟩ _ _ fun p => rfl).symm
  exact Prod.ext (AvP.bl_pt _ _) (AvP.off_pt _ _)

end EnG

open EnG in
/-- the recursion of the energy. -/
theorem engRec [LamR] : EngRec := by
  intro M N h _ hh x₀ F q
  unfold mE
  have e3 : (univ.filter fun y : Si (side M h) => prj h h y = q) = {q} := by
    ext x; simp only [mem_filter, mem_univ, true_and, prj_top, mem_singleton]
  rw [Finset.sum_eq_sum_Ico_succ_bot hh, e3, Finset.sum_singleton, sum_under hh]
  have e4 : ∀ G : ∀ i, Si (side M i) → ℂ, ∑ i ∈ Ico (h + 1) N, ∑ y ∈ univ.filter (fun y : Si (side M i) => prj i h y = q), G i y =
      ∑ t : Offs, ∑ i ∈ Ico (h + 1) N, ∑ y ∈ univ.filter (fun y : Si (side M i) => @Eq (Si (side M (h + 1))) (prj i (h + 1) y) (pt (n := side M h) q t)), G i y := by
    intro G
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi => ?_
    exact sum_under (Finset.mem_Ico.1 hi).1 _ q
  rw [e4 fun i y => kerE N i F.α (F.dat (i + 1) x₀) (F.dat' (i + 1) x₀) (F.dat i x₀) (F.dat' i x₀) y, Finset.sum_add_distrib, add_left_comm, add_comm]
  congr!

/-- `SDat.dens` is `densF` of the integrand. -/
theorem densEq : DensEq := by
  intro Q L _ _ s x cb q ω
  have h1 : labs cb {q} = univ.filter fun u => cb u = q := by
    ext u; simp [labs]
  have h2 : ∀ (t : ℝ) (y : L → ℝ), x.wgt t y ω = x.wgt 0 y ω * Complex.exp (-(t / 2 * ∑ u, y u ^ 2 : ℝ)) := by
    intro t y
    have h3 : x.act t y ω = x.act 0 y ω + ((t / 2 * ∑ u, y u ^ 2 : ℝ) : ℂ) := by
      unfold SDat.act
      have h4 : ∀ r : ℝ, ∑ u, ∑ u', (((x.H u u' : ℝ) : ℂ) + ∑ T, x.H1 T u u' ω + if u = u' then (r : ℂ) else 0) * ((y u * y u' : ℝ) : ℂ) =
          ∑ u, ∑ u', (((x.H u u' : ℝ) : ℂ) + ∑ T, x.H1 T u u' ω) * ((y u * y u' : ℝ) : ℂ) + r * ∑ u, (y u : ℂ) ^ 2 := by
        intro r
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u _ => ?_
        have h5 : (r : ℂ) * (y u : ℂ) ^ 2 = ∑ u', (if u = u' then (r : ℂ) else 0) * ((y u * y u' : ℝ) : ℂ) := by
          simp only [ite_mul, zero_mul, Finset.sum_ite_eq, mem_univ, if_true]
          push_cast; ring
        rw [h5, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u' _ => ?_
        ring
      rw [h4 t, h4 0]
      push_cast; ring
    unfold SDat.wgt
    rw [h3, neg_add, Complex.exp_add, mul_assoc]
  obtain ⟨w, hw⟩ : ∃ w : (L → ℝ) → ℂ, w = fun y => x.wgt 0 y ω := ⟨_, rfl⟩
  have h2' : ∀ (t : ℝ) (y : L → ℝ), x.wgt t y ω = w y * Complex.exp (-(t / 2 * ∑ u, y u ^ 2 : ℝ)) := fun t y => by rw [hw]; exact h2 t y
  rw [← hw]
  unfold SDat.dens densF SDat.sq SDat.Z
  simp only [h1, h2']

namespace EnG

variable {M N : ℕ} [NeZero M]

/-! ## the numbers `a_κ`, `σ_κ` -/

theorem sig_zero : sig 0 = 0 := by simp [sig]
theorem pin_zero : pin 0 = 0 := by simp [pin]

theorem sig_succ (κ : ℕ) : sig (κ + 1) = 1 + 1 / 25 * sig κ := by
  unfold sig
  rw [Finset.sum_range_succ', Finset.mul_sum, pow_zero, add_comm]
  congr 1
  exact Finset.sum_congr rfl fun i _ => pow_succ' _ _

theorem sig_nonneg (κ : ℕ) : 0 ≤ sig κ := Finset.sum_nonneg fun i _ => by positivity

theorem sig_pos (κ : ℕ) : 0 < sig (κ + 1) := by
  rw [sig_succ]; have := sig_nonneg κ; linarith

theorem pin_sig (κ : ℕ) : pin (κ + 1) * sig (κ + 1) = 2 := by
  have h1 : sig (κ + 1) * (1 - 1 / 25) = 1 - (1 / 25 : ℝ) ^ (κ + 1) := geom_sum_mul_neg _ _
  have h2 : (1 - (1 / 25 : ℝ) ^ (κ + 1)) ≠ 0 := by
    rw [← h1]; exact mul_ne_zero (sig_pos κ).ne' (by norm_num)
  unfold pin
  rw [div_mul_eq_mul_div, div_eq_iff h2, ← h1]; ring

theorem pin_ne (κ : ℕ) : pin (κ + 1) ≠ 0 := fun h => by have := pin_sig κ; rw [h] at this; norm_num at this

/-- the identity of the exponents of the kernels. -/
theorem key (κ : ℕ) : pin (κ + 1) / 2 * 5 ^ (κ + 1) = 5 ^ (κ + 1) * (1 / sig (κ + 1)) ^ 2 + 125 * (pin κ / 2 * 5 ^ κ) * (1 / 25 * sig κ / sig (κ + 1)) ^ 2 := by
  have h1 := (sig_pos κ).ne'
  have h2 : pin (κ + 1) = 2 / sig (κ + 1) := by rw [eq_div_iff h1]; exact pin_sig κ
  have h3 : pin κ * sig κ ^ 2 = 2 * sig κ := by
    cases κ with
    | zero => simp [sig_zero]
    | succ k => rw [sq, ← mul_assoc, pin_sig]
  have h4 : 125 * (pin κ / 2 * 5 ^ κ) * (1 / 25 * sig κ / sig (κ + 1)) ^ 2 = 125 * 5 ^ κ / 1250 * (pin κ * sig κ ^ 2) / sig (κ + 1) ^ 2 := by
    field_simp; ring
  rw [h4, h3, h2]
  have h5 := sig_succ κ
  field_simp
  rw [h5]; ring

/-! ## averages -/

/-- the fine sites under a site. -/
def und (i h : ℕ) (q : Si (side M h)) : Finset (Si (side M i)) := univ.filter fun y : Si (side M i) => prj i h y = q

theorem mem_und {i h : ℕ} {q : Si (side M h)} {y : Si (side M i)} : y ∈ und i h q ↔ prj i h y = q := by simp [und]

theorem sum_und {E : Type} [AddCommMonoid E] {h i : ℕ} (hi : h < i) (f : Si (side M i) → E) (q : Si (side M h)) :
    ∑ y ∈ univ.filter (fun y : Si (side M i) => prj i h y = q), f y = ∑ t : Offs, ∑ y ∈ und i (h + 1) (pt (n := side M h) q t), f y := by
  rw [sum_under hi]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr ?_ fun _ _ => rfl
  unfold und; congr!

theorem qbar_neg {n : ℕ} (A : Bo (5 * n) → ℂ) : qbar (-A) = -qbar A := by
  funext b
  simp only [qbar, Pi.neg_apply, Finset.sum_neg_distrib, mul_neg]

theorem Qb_neg (A : Bf M N) : ∀ (k h : ℕ), N - h = k → h ≤ N → Qb N h (-A) = -Qb N h A := by
  intro k
  induction k with
  | zero =>
    intro h hk hh
    obtain rfl : h = N := by omega
    rw [Qb_top, Qb_top]
  | succ k ih =>
    intro h hk hh
    rw [Qb_step (show h < N by omega), Qb_step (show h < N by omega), ih (h + 1) (by omega) (by omega)]
    exact qbar_neg (n := side M h) _

theorem tw_neg {n : ℕ} (c : Bo (5 * n) → ℂ) (x : Si (5 * n)) : tw (-c) x = -tw c x := by
  have h : ∀ y t, treeS (-c) y t = -treeS c y t := by
    intro y t; simp only [treeS, Pi.neg_apply, Finset.sum_neg_distrib]; ring
  simp only [tw, h, Finset.sum_neg_distrib]; ring

theorem phs_neg {h : ℕ} (hh : h < N) (α : Bf M N) (x : Si (side M (h + 1))) : phs N h (-α) x = -phs N h α x := by
  unfold phs
  rw [Qb_neg α _ (h + 1) rfl hh]
  have := tw_neg (n := side M h) (Qb N (h + 1) α) x
  rw [show tw (n := side M h) (-Qb N (h + 1) α) x = -tw (n := side M h) (Qb N (h + 1) α) x from this]; ring

theorem th_top (α : Bf M N) (x : Si (side M N)) : th N N α x = 0 := by simp [th]

theorem th_step {h : ℕ} (hh : h < N) (α : Bf M N) (x : Si (side M N)) : th N h α x = phs N h α (prj N (h + 1) x) + th N (h + 1) α x := by
  unfold th phs
  rw [Finset.sum_eq_sum_Ico_succ_bot hh]

theorem mea_top (α : Bf M N) (ψ : Sc M N) (y : Si (side M N)) : mea N N α ψ y = ψ y := by
  unfold mea
  have : (univ.filter fun x : Si (side M N) => prj N N x = y) = {y} := by ext x; simp [prj_top]
  rw [this, Finset.sum_singleton, th_top]; simp

theorem card_under (N : ℕ) : ∀ (k h : ℕ), N - h = k → h ≤ N → ∀ y : Si (side M h), ∑ _x ∈ univ.filter (fun x : Si (side M N) => prj N h x = y), (1 : ℂ) = 125 ^ (N - h) := by
  intro k
  induction k with
  | zero =>
    intro h hk hh y
    obtain rfl : h = N := by omega
    have : (univ.filter fun x : Si (side M h) => prj h h x = y) = {y} := by ext x; simp [prj_top]
    rw [this]; simp
  | succ k ih =>
    intro h hk hh y
    rw [sum_und (show h < N by omega)]
    have h1 : ∀ t : Offs, ∑ _x ∈ und N (h + 1) (pt (n := side M h) y t), (1 : ℂ) = 125 ^ (N - (h + 1)) := fun t => ih (h + 1) (by omega) (by omega) (pt (n := side M h) y t)
    rw [Finset.sum_congr rfl fun t _ => h1 t, Finset.sum_const, show N - h = N - (h + 1) + 1 by omega, pow_succ']
    simp

/-- the composed mean of a constant on the block, with the phases removed. -/
theorem mea_phase {h : ℕ} (hh : h ≤ N) (α : Bf M N) (f : Sc M h) (y : Si (side M h)) :
    mea N h α (fun x => Complex.exp (-Complex.I * th N h α x) * f (prj N h x)) y = f y := by
  unfold mea
  have h1 : ∑ x ∈ univ.filter (fun x : Si (side M N) => prj N h x = y), Complex.exp (Complex.I * th N h α x) * (Complex.exp (-Complex.I * th N h α x) * f (prj N h x)) =
      ∑ x ∈ univ.filter (fun x : Si (side M N) => prj N h x = y), f y * 1 := by
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [(Finset.mem_filter.1 hx).2, ← mul_assoc, ← Complex.exp_add]
    simp
  rw [h1, ← Finset.mul_sum, card_under N _ h rfl hh, mul_left_comm, ← mul_pow]
  norm_num

theorem mea_sub (h : ℕ) (α : Bf M N) (ψ g : Sc M N) (y : Si (side M h)) : mea N h α (fun x => ψ x - g x) y = mea N h α ψ y - mea N h α g y := by
  unfold mea
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun x _ => mul_sub _ _ _

/-! ## the residual of one step -/

theorem zdn_sub (h : ℕ) (α : Bf M N) (ψ : Sc M N) (ζ : Sc M h) (q : Si (side M h)) (t : Offs) :
    zdn N h α ψ ζ (pt (n := side M h) q t) - mea N (h + 1) α ψ (pt (n := side M h) q t) =
      (1 / 25 * sig (N - (h + 1)) / sig (N - h) : ℝ) * (Complex.exp (-Complex.I * phs N h α (pt (n := side M h) q t)) * (ζ q - mea N h α ψ q)) := by
  have h1 : bl (n := side M h) (pt (n := side M h) q t) = q := AvP.bl_pt q t
  unfold zdn
  rw [add_sub_cancel_left, h1]

end EnG

open EnG in
/-- **the step identity**. -/
theorem enStep [LamR] : EnStep := by
  intro M N h _ hh x₀ F ζ ζ' q
  unfold enC kerE
  rw [rsdEq M N h hh, rsdEq M N h hh, Finset.sum_add_distrib, sum_und hh]
  obtain ⟨κ, hκ⟩ : ∃ κ, N - (h + 1) = κ := ⟨_, rfl⟩
  have hκ' : N - h = κ + 1 := by omega
  have h1 : ∀ t : Offs, (pin (N - (h + 1)) / 2 * 5 ^ (N - (h + 1)) : ℝ) * ((zdn N h F.α F.ψ ζ (pt (n := side M h) q t) - mea N (h + 1) F.α F.ψ (pt (n := side M h) q t)) *
      (zdn N h (-F.α) F.ψ' ζ' (pt (n := side M h) q t) - mea N (h + 1) (-F.α) F.ψ' (pt (n := side M h) q t))) =
      ((pin κ / 2 * 5 ^ κ * (1 / 25 * sig κ / sig (κ + 1)) ^ 2 : ℝ) : ℂ) * ((ζ q - mea N h F.α F.ψ q) * (ζ' q - mea N h (-F.α) F.ψ' q)) := by
    intro t
    have e3 : phs N h (-F.α) (pt (n := side M h) q t) = -phs N h F.α (pt (n := side M h) q t) := phs_neg hh F.α _
    rw [zdn_sub, zdn_sub, e3, hκ, hκ']
    have e2 : Complex.exp (-Complex.I * phs N h F.α (pt (n := side M h) q t)) * Complex.exp (-Complex.I * -phs N h F.α (pt (n := side M h) q t)) = 1 := by
      rw [← Complex.exp_add]; simp
    push_cast
    linear_combination (pin κ / 2 * 5 ^ κ : ℂ) * (1 / 25 * sig κ / sig (κ + 1) : ℂ) ^ 2 * ((ζ q - mea N h F.α F.ψ q) * (ζ' q - mea N h (-F.α) F.ψ' q)) * e2
  rw [Finset.sum_congr rfl fun t _ => h1 t, Finset.sum_const, hκ']
  have h2 := congrArg (fun r : ℝ => (r : ℂ)) (key κ)
  simp only [card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
  push_cast at h2 ⊢
  unfold und
  rw [h2]
  ring

namespace EnG

variable {M N : ℕ} [NeZero M]

theorem dat_top [LamR] (x₀ : ℝ) (α : Bf M N) (ψ ψ' : Sc M N) : dat N N x₀ α ψ ψ' = ψ := by
  funext y
  unfold dat
  rw [mea_top]
  simp [pin_zero]

theorem dat_eq [LamR] {h : ℕ} (hh : h < N) (x₀ : ℝ) (α : Bf M N) (ψ ψ' : Sc M N) (ζ : Sc M h) (he : ∀ x, eqS h x₀ α ψ ψ' ζ x = 0) : dat N h x₀ α ψ ψ' = ζ := by
  funext y
  unfold dat
  obtain ⟨κ, hκ⟩ : ∃ κ, N - h = κ + 1 := ⟨N - h - 1, by omega⟩
  have h1 : (fun x => ψ x + ((25 : ℝ) ^ (N - h) / pin (N - h) : ℝ) * (lapA α ψ x + 4 * lamR * (ψ' x * ψ x - (x₀ : ℂ) ^ 2) * ψ x)) =
      fun x => ψ x - Complex.exp (-Complex.I * th N h α x) * (fun y => mea N h α ψ y - ζ y) (prj N h x) := by
    funext x
    have h2 := he x
    unfold eqS at h2
    have h3 : (((25 : ℝ) ^ (N - h) / pin (N - h) : ℝ) : ℂ) * ((pin (N - h) * (1 / 25 : ℝ) ^ (N - h) : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, hκ]
      have h4 := pin_ne κ
      have h5 : (25 : ℝ) ^ (κ + 1) * (1 / 25 : ℝ) ^ (κ + 1) = 1 := by rw [← mul_pow]; norm_num
      rw [show (25 : ℝ) ^ (κ + 1) / pin (κ + 1) * (pin (κ + 1) * (1 / 25 : ℝ) ^ (κ + 1)) = (25 : ℝ) ^ (κ + 1) * (1 / 25 : ℝ) ^ (κ + 1) * (pin (κ + 1) / pin (κ + 1)) by ring, h5, div_self h4]
      simp
    linear_combination (((25 : ℝ) ^ (N - h) / pin (N - h) : ℝ) : ℂ) * h2 - (Complex.exp (-Complex.I * th N h α x) * (mea N h α ψ (prj N h x) - ζ (prj N h x))) * h3
  rw [h1, mea_sub, mea_phase hh.le α (fun y => mea N h α ψ y - ζ y) y]; ring

theorem dat_crit [LamR] {δ Mc : ℝ} {h : ℕ} (hh : h ≤ N) {K : GKer M N δ Mc} {x₀ : ℝ} {F : FF M N} {ζ ζ' : Sc M h} {a : Bf M h} (hc : Crit K h x₀ F ζ ζ' a) :
    F.dat h x₀ = ζ ∧ F.dat' h x₀ = ζ' := by
  unfold FF.dat FF.dat'
  rcases hh.lt_or_eq with hh | rfl
  · exact ⟨dat_eq hh _ _ _ _ _ fun x => (hc.sca hh x).1, dat_eq hh _ _ _ _ _ fun x => (hc.sca hh x).2⟩
  · rw [dat_top, dat_top]
    constructor
    · funext x; have := (hc.top rfl x).1; rw [prj_top] at this; exact this.symm
    · funext x; have := (hc.top rfl x).2; rw [prj_top] at this; exact this.symm

end EnG

open EnG in
/-- the data of a critical configuration. -/
theorem datEq [LamR] : DatEq := by
  intro δ Mc M N h _ hh K x₀ F ζ ζ' a hc
  obtain ⟨h1, h2⟩ := dat_crit hh hc
  refine ⟨h1, h2, fun i hi => ?_⟩
  induction i, hi using Nat.le_induction with
  | base => intro _; rw [h1, h2, hc.avg]; exact hc
  | succ i hi ih =>
    intro hi'
    have h3 := minF2 δ Mc M N i (by omega) K x₀ F _ _ _ (ih (by omega))
    obtain ⟨h4, h5⟩ := dat_crit hi' h3
    rw [h4, h5]; exact h3

open EnG in
/-- the local energy of a critical configuration in closed form. -/
theorem engCube [LamR] : EngCube := by
  intro δ Mc M N h _ hh K x₀ F
  obtain ⟨k, hk⟩ : ∃ k, N - h = k := ⟨_, rfl⟩
  induction k generalizing h with
  | zero =>
    intro ζ ζ' a hc q
    obtain rfl : h = N := by omega
    unfold mE enC
    simp [pin_zero]
  | succ k ih =>
    intro ζ ζ' a hc q
    have hh' : h < N := by omega
    have hc' := minF2 δ Mc M N h hh' K x₀ F _ _ _ hc
    obtain ⟨h1, h2⟩ := dat_crit hh hc
    obtain ⟨h3, h4⟩ := dat_crit hh' hc'
    rw [engRec M N h hh', enStep M N h hh', h1, h2, h3, h4, add_comm]
    congr 1
    exact Finset.sum_congr rfl fun t _ => ih (h + 1) hh' (by omega) _ _ _ hc' _

/-- the total energy of a critical configuration. -/
theorem engTot [LamR] : EngTot := by
  intro δ Mc M N h _ hh K x₀ F ζ ζ' a hc
  rw [Finset.sum_congr rfl fun q _ => engCube δ Mc M N h hh K x₀ F ζ ζ' a hc q]
  unfold enC
  rw [Finset.sum_add_distrib, Finset.sum_fiberwise, Finset.mul_sum]

namespace EnG

variable {n : ℕ} [NeZero n]

/-! ## faces and averages -/

/-- the bonds of the fine lattice by coarse bonds and offsets. -/
theorem sum_bonds {E : Type} [AddCommMonoid E] (f : Bo (5 * n) → E) : ∑ b, f b = ∑ c : Bo n, ∑ t : Offs, f (pt c.1 t, c.2) := by
  rw [Fintype.sum_prod_type, sum_blocks, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_comm]

/-- a bond of the average of a coarse bond that lies in the face belongs to the block of the coarse bond. -/
theorem face_iff (y : Si n) (t : Offs) (μ : Fin 3) (s : ℕ) (hs : s < 5) :
    ((off (pt y t + s • ev (5 * n) μ) μ : ℕ) = 4 ↔ (t μ : ℕ) + s = 4) ∧ ((t μ : ℕ) + s = 4 → bl (pt y t + s • ev (5 * n) μ) = y) := by
  have ht := (t μ).isLt
  by_cases h : (t μ : ℕ) + s < 5
  · rw [AvP.pt_step y t μ s h, AvP.off_pt, AvP.bl_pt, Function.update_self]
    exact ⟨Iff.rfl, fun _ => rfl⟩
  · rw [AvP.pt_step' y t μ s (by omega) (by omega), AvP.off_pt, Function.update_self]
    refine ⟨?_, fun h' => by omega⟩
    show (t μ : ℕ) + s - 5 = 4 ↔ _
    omega

/-- the field with the value `v c` on the 25 bonds of the face of every coarse bond `c`. -/
def faceF (v : Bo n → ℂ) (b : Bo (5 * n)) : ℂ := if (off b.1 b.2 : ℕ) = 4 then v (bl b.1, b.2) else 0

theorem qbar_faceF (v : Bo n → ℂ) (c : Bo n) : qbar (faceF v) c = 1 / 5 * v c := by
  unfold qbar faceF
  have h1 : ∀ t : Offs, ∑ s ∈ range 5, (if (off (pt c.1 t + s • ev (5 * n) c.2) c.2 : ℕ) = 4 then v (bl (pt c.1 t + s • ev (5 * n) c.2), c.2) else 0) = v c := by
    intro t
    have ht := (t c.2).isLt
    rw [Finset.sum_eq_single (4 - (t c.2 : ℕ))]
    · have h2 := face_iff c.1 t c.2 (4 - (t c.2 : ℕ)) (by omega)
      rw [if_pos (h2.1.2 (by omega)), h2.2 (by omega)]
    · intro s hs hs'
      have hs5 := Finset.mem_range.1 hs
      rw [if_neg]
      intro h; have := (face_iff c.1 t c.2 s hs5).1.1 h; omega
    · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
  rw [Finset.sum_congr rfl fun t _ => h1 t, Finset.sum_const]
  simp only [card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
  push_cast; ring

theorem qbar_sub (A B : Bo (5 * n) → ℂ) (c : Bo n) : qbar (fun b => A b - B b) c = qbar A c - qbar B c := by
  simp only [qbar, Finset.sum_sub_distrib, mul_sub]

theorem qbar_smul (r : ℂ) (A : Bo (5 * n) → ℂ) (c : Bo n) : qbar (fun b => r * A b) c = r * qbar A c := by
  simp only [qbar, ← Finset.mul_sum]; ring

/-- the average is bounded by the largest of its bonds. -/
theorem norm_qbar_le (A : Bo (5 * n) → ℂ) (c : Bo n) (P : ℝ) (h : ∀ t : Offs, ∀ s < 5, ‖A (pt c.1 t + s • ev (5 * n) c.2, c.2)‖ ≤ P) : ‖qbar A c‖ ≤ P := by
  unfold qbar
  have h1 : ‖∑ t : Offs, ∑ s ∈ range 5, A (pt c.1 t + s • ev (5 * n) c.2, c.2)‖ ≤ ∑ t : Offs, ∑ s ∈ range 5, P :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun s hs => h t s (Finset.mem_range.1 hs)))
  rw [norm_mul]
  have h2 : ‖(1 / 625 : ℂ)‖ = 1 / 625 := by norm_num
  have h3 : ∑ t : Offs, ∑ s ∈ range 5, P = 625 * P := by
    simp only [Finset.sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, card_range]; push_cast; ring
  rw [h2]; rw [h3] at h1; linarith

/-! ## the reference bonds -/

/-- the offset of the reference bond. -/
def t0 (μ : Fin 3) : Offs := fun i => if i = μ then 4 else 0

theorem t0_self (μ : Fin 3) : ((t0 μ μ : Fin 5) : ℕ) = 4 := by simp [t0]

theorem refB_eq (b : Bo (5 * n)) : refB b = (pt (bl b.1) (t0 b.2), b.2) := rfl

theorem refB_off (b : Bo (5 * n)) : (off (refB b).1 (refB b).2 : ℕ) = 4 := by
  rw [refB_eq]; show ((off (pt (bl b.1) (t0 b.2)) b.2 : Fin 5) : ℕ) = 4
  rw [AvP.off_pt, t0_self]

theorem refB_bl (b : Bo (5 * n)) : bl (refB b).1 = bl b.1 := AvP.bl_pt _ _

theorem mem_fcB (b : Bo (5 * n)) : b ∈ fcB n ↔ off b.1 = t0 b.2 := by
  constructor
  · rintro ⟨h1, h2⟩
    funext i
    apply Fin.ext
    by_cases hi : i = b.2
    · subst hi; rw [h1, t0_self]
    · rw [h2 i hi]; simp [t0, hi]
  · intro h
    refine ⟨by rw [h, t0_self], fun i hi => ?_⟩
    rw [h]; simp [t0, hi]

theorem refB_mem (b : Bo (5 * n)) : refB b ∈ fcB n := by
  rw [mem_fcB]; exact AvP.off_pt _ _

theorem refB_fix {b : Bo (5 * n)} (h : b ∈ fcB n) : refB b = b := by
  rw [mem_fcB] at h
  rw [refB_eq, ← h, AvP.pt_bl_off]

theorem tree_off {b : Bo (5 * n)} (h : b ∈ treeB n) : (off b.1 b.2 : ℕ) ≠ 4 := fun h' => by
  have := h.1; omega

/-- the field of the labels, `0` at the trees and at the reference bonds. -/
def ext0 (y : frB n → ℂ) (b : Bo (5 * n)) : ℂ := if hb : b ∉ treeB n ∧ b ∉ fcB n then y ⟨b, hb⟩ else 0

theorem extB_eq (y : frB n → ℂ) (b : Bo (5 * n)) : extB y b = ext0 y b - 5 * faceF (qbar (ext0 y)) b := by
  have h : extB y b = if (off b.1 b.2 : ℕ) = 4 then ext0 y b - 5 * qbar (ext0 y) (bl b.1, b.2) else ext0 y b := rfl
  rw [h]; unfold faceF
  split_ifs <;> simp

theorem ext0_free (y : frB n → ℂ) (b : frB n) : ext0 y b.1 = y b := by
  unfold ext0; rw [dif_pos b.2]; rfl

theorem ext0_tree (y : frB n → ℂ) {b : Bo (5 * n)} (h : b ∈ treeB n) : ext0 y b = 0 := by
  unfold ext0; rw [dif_neg]; exact fun h' => h'.1 h

theorem ext0_ref (y : frB n → ℂ) {b : Bo (5 * n)} (h : b ∈ fcB n) : ext0 y b = 0 := by
  unfold ext0; rw [dif_neg]; exact fun h' => h'.2 h

theorem qbar_extB (y : frB n → ℂ) (c : Bo n) : qbar (extB y) c = 0 := by
  rw [show extB y = fun b => ext0 y b - 5 * faceF (qbar (ext0 y)) b from funext (extB_eq y), qbar_sub, qbar_smul, qbar_faceF]; ring

theorem extB_tree (y : frB n → ℂ) {b : Bo (5 * n)} (h : b ∈ treeB n) : extB y b = 0 := by
  rw [extB_eq, ext0_tree y h, faceF, if_neg (tree_off h)]; simp

theorem extB_ref (y : frB n → ℂ) (b : Bo (5 * n)) : extB y (refB b) = - (5 * qbar (ext0 y) (bl b.1, b.2)) := by
  rw [extB_eq, ext0_ref y (refB_mem b), faceF, if_pos (refB_off b), refB_bl]; simp [refB_eq]

/-- the label field in terms of the bond field. -/
theorem ext0_eq (y : frB n → ℂ) (b : Bo (5 * n)) : ext0 y b = extB y b - if (off b.1 b.2 : ℕ) = 4 then extB y (refB b) else 0 := by
  rw [extB_eq, extB_ref]; unfold faceF
  split_ifs <;> simp

/-- a field that vanishes on the trees minus its values at the reference bonds. -/
theorem ext0_of (A : Bo (5 * n) → ℂ) (hA : ∀ b ∈ treeB n, A b = 0) :
    ext0 (fun b : frB n => A b.1 - if (off b.1.1 b.1.2 : ℕ) = 4 then A (refB b.1) else 0) = fun b => A b - faceF (fun c => A (pt c.1 (t0 c.2), c.2)) b := by
  funext b
  have h0 : (if (off b.1 b.2 : ℕ) = 4 then A (refB b) else 0) = faceF (fun c => A (pt c.1 (t0 c.2), c.2)) b := rfl
  rw [← h0]
  by_cases h1 : b ∈ treeB n
  · rw [ext0_tree _ h1, hA b h1, if_neg (tree_off h1)]; simp
  · by_cases h2 : b ∈ fcB n
    · rw [ext0_ref _ h2, refB_fix h2, if_pos h2.1]; simp
    · exact ext0_free (fun b : frB n => A b.1 - if (off b.1.1 b.1.2 : ℕ) = 4 then A (refB b.1) else 0) ⟨b, h1, h2⟩

/-- there is a free bond. -/
theorem exists_free : Nonempty (frB n) := by
  refine ⟨⟨(pt 0 ![4, 1, 0], 0), ?_, ?_⟩⟩
  · intro h; have := h.1; simp only [AvP.off_pt] at this; simp at this
  · intro h; have := h.2 1 (show (1 : Fin 3) ≠ 0 by decide); simp only [AvP.off_pt] at this; simp at this

theorem ext0_le (y : frB n → ℂ) (P : ℝ) (h : ∀ b, ‖y b‖ ≤ P) (b : Bo (5 * n)) : ‖ext0 y b‖ ≤ P := by
  have hP : 0 ≤ P := by obtain ⟨b₀⟩ := exists_free (n := n); exact (norm_nonneg _).trans (h b₀)
  unfold ext0; split_ifs
  · exact h _
  · simpa using hP

theorem card24 (μ : Fin 3) : (univ.filter fun t : Offs => ((t μ : ℕ) = 4 ∧ t ≠ t0 μ)).card = 24 := by
  have h : (univ.filter fun t : Offs => ((t μ : ℕ) = 4 ∧ t ≠ t0 μ)) = (univ.filter fun t : Offs => (t μ : ℕ) = 4).erase (t0 μ) := by
    ext t; simp [and_comm]
  have h2 : (univ.filter fun t : Offs => (t μ : ℕ) = 4).card = 25 := by
    have : (univ.filter fun t : Offs => (t μ : ℕ) = 4) = Fintype.piFinset fun i => if i = μ then {4} else univ := by
      ext t
      simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
      constructor
      · intro h i
        by_cases hi : i = μ
        · subst hi; simp only [if_true, mem_singleton]; exact Fin.ext h
        · simp [hi]
      · intro h
        have := h μ; simp only [if_true, mem_singleton] at this; rw [this]; rfl
    rw [this, Fintype.card_piFinset]
    fin_cases μ <;> simp [Fin.prod_univ_three]
  rw [h, Finset.card_erase_of_mem, h2]
  simp [t0_self]

end EnG

open EnG in
/-- the coordinates of the fluctuations. -/
theorem flucCoord : FlucCoord := by
  intro n _
  refine ⟨fun y => ⟨funext (qbar_extB y), fun b hb => extB_tree y hb, fun b => ?_⟩, fun A hA ht => ?_, fun y P hP b => ?_, fun y => ?_, fun x => ⟨?_, ?_⟩⟩
  · rw [← ext0_eq, ext0_free]
  · have h1 := ext0_of A ht
    funext b
    rw [extB_eq, h1]
    have h2 : qbar (fun b => A b - faceF (fun c => A (pt c.1 (t0 c.2), c.2)) b) = fun c => -(1 / 5 * A (pt c.1 (t0 c.2), c.2)) := by
      funext c; rw [qbar_sub, qbar_faceF, hA]; simp
    rw [h2]; unfold faceF
    by_cases hf : (off b.1 b.2 : ℕ) = 4
    · simp only [hf, if_true]; ring
    · simp only [hf, if_false]; ring
  · have h0 : ∀ b, ‖ext0 y b‖ ≤ P := ext0_le y P hP
    have hP0 : 0 ≤ P := (norm_nonneg _).trans (h0 b)
    have h1 : ‖faceF (qbar (ext0 y)) b‖ ≤ P := by
      unfold faceF; split_ifs
      · exact norm_qbar_le _ _ _ fun _ _ _ => h0 _
      · simpa using hP0
    rw [extB_eq]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul]
    have h2 : ‖(5 : ℂ)‖ = 5 := by norm_num
    rw [h2]; linarith [h0 b]
  · have h1 : ∑ b : frB n, ‖y b‖ ^ 2 ≤ ∑ b : Bo (5 * n), ‖ext0 y b‖ ^ 2 := by
      have e1 : ∑ b : frB n, ‖y b‖ ^ 2 = ∑ b ∈ univ.map ⟨fun b : frB n => b.1, Subtype.val_injective⟩, ‖ext0 y b‖ ^ 2 := by
        rw [Finset.sum_map]
        exact Finset.sum_congr rfl fun b _ => by rw [← ext0_free y b]; rfl
      rw [e1]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by positivity
    have h2 : ∀ (c : Bo n) (t : Offs), ‖ext0 y (pt c.1 t, c.2)‖ ^ 2 ≤ 2 * ‖extB y (pt c.1 t, c.2)‖ ^ 2 + if (t c.2 : ℕ) = 4 ∧ t ≠ t0 c.2 then 2 * ‖extB y (pt c.1 (t0 c.2), c.2)‖ ^ 2 else 0 := by
      intro c t
      by_cases h3 : t = t0 c.2
      · have : ext0 y (pt c.1 t, c.2) = 0 := ext0_ref y ((mem_fcB _).2 (by rw [h3]; exact AvP.off_pt _ _))
        rw [this, if_neg fun h => h.2 h3]; simp
      · rw [ext0_eq]
        have e2 : refB (pt c.1 t, c.2) = (pt c.1 (t0 c.2), c.2) := by rw [refB_eq]; simp only [AvP.bl_pt]
        rw [e2]; simp only [AvP.off_pt]
        by_cases h4 : (t c.2 : ℕ) = 4
        · rw [if_pos h4, if_pos ⟨h4, h3⟩]
          have h5 := norm_sub_le (extB y (pt c.1 t, c.2)) (extB y (pt c.1 (t0 c.2), c.2))
          have h6 := norm_nonneg (extB y (pt c.1 t, c.2) - extB y (pt c.1 (t0 c.2), c.2))
          nlinarith [sq_nonneg (‖extB y (pt c.1 t, c.2)‖ - ‖extB y (pt c.1 (t0 c.2), c.2)‖)]
        · rw [if_neg h4, if_neg fun h => h4 h.1]; simp only [sub_zero, add_zero]
          nlinarith [sq_nonneg ‖extB y (pt c.1 t, c.2)‖]
    refine h1.trans ?_
    rw [sum_bonds, sum_bonds (fun b => ‖extB y b‖ ^ 2), Finset.mul_sum]
    refine Finset.sum_le_sum fun c _ => (Finset.sum_le_sum fun t _ => h2 c t).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter, Finset.sum_const, card24]
    have h7 : ‖extB y (pt c.1 (t0 c.2), c.2)‖ ^ 2 ≤ ∑ t : Offs, ‖extB y (pt c.1 t, c.2)‖ ^ 2 :=
      Finset.single_le_sum (f := fun t : Offs => ‖extB y (pt c.1 t, c.2)‖ ^ 2) (fun _ _ => by positivity) (mem_univ (t0 c.2))
    simp only [nsmul_eq_mul]; push_cast; linarith
  · have h1 : ({Sum.inl (x, 0), Sum.inl (x, 1)} : Finset (Lb n)) ⊆ univ.filter fun u : Lb n => cbL u = x := by
      intro u hu
      simp only [mem_insert, mem_singleton] at hu
      rw [mem_filter]
      rcases hu with rfl | rfl <;> exact ⟨mem_univ _, rfl⟩
    refine le_trans ?_ (Finset.card_le_card h1)
    rw [Finset.card_pair]
    intro h; simp at h
  · let g : Lb n → Fin 2 ⊕ Fin 3 := fun u => match u with
      | Sum.inl p => Sum.inl p.2
      | Sum.inr b => Sum.inr b.1.2
    have h1 : (univ.filter fun u : Lb n => cbL u = x).card ≤ (univ : Finset (Fin 2 ⊕ Fin 3)).card := by
      refine Finset.card_le_card_of_injOn g (fun _ _ => mem_univ _) ?_
      intro u hu u' hu' h
      have hu := (Finset.mem_filter.1 hu).2
      have hu' := (Finset.mem_filter.1 hu').2
      rcases u with p | b <;> rcases u' with p' | b'
      · have h2 : p.2 = p'.2 := by simpa [g] using h
        have h3 : p.1 = p'.1 := hu.trans hu'.symm
        rw [Prod.ext h3 h2]
      · simp [g] at h
      · simp [g] at h
      · have h2 : b.1.2 = b'.1.2 := by simpa [g] using h
        have h3 : b.1.1 = b'.1.1 := hu.trans hu'.symm
        exact congrArg _ (Subtype.ext (Prod.ext h3 h2))
    simpa using h1

namespace EnG

/-! ## the curvature of the average -/

/-- the sum of the curvatures over a square of side 5 is the sum along its boundary. -/
theorem stokes {m : ℕ} (A : Bo m → ℂ) (x : Si m) (d : HiggsIF.Dir2) (k : ℕ) :
    ∑ s ∈ range k, ∑ s' ∈ range k, cur A (x + s • ev m d.1.1 + s' • ev m d.1.2, d) =
      ∑ s ∈ range k, A (x + s • ev m d.1.1, d.1.1) + ∑ s ∈ range k, A (x + k • ev m d.1.1 + s • ev m d.1.2, d.1.2) -
        ∑ s ∈ range k, A (x + k • ev m d.1.2 + s • ev m d.1.1, d.1.1) - ∑ s ∈ range k, A (x + s • ev m d.1.2, d.1.2) := by
  have h1 : ∀ s s' : ℕ, cur A (x + s • ev m d.1.1 + s' • ev m d.1.2, d) =
      -(A (x + s • ev m d.1.1 + (s' + 1) • ev m d.1.2, d.1.1) - A (x + s • ev m d.1.1 + s' • ev m d.1.2, d.1.1)) +
        (A (x + (s + 1) • ev m d.1.1 + s' • ev m d.1.2, d.1.2) - A (x + s • ev m d.1.1 + s' • ev m d.1.2, d.1.2)) := by
    intro s s'
    have e1 : x + s • ev m d.1.1 + s' • ev m d.1.2 + ev m d.1.1 = x + (s + 1) • ev m d.1.1 + s' • ev m d.1.2 := by rw [add_smul, one_smul]; abel
    have e2 : x + s • ev m d.1.1 + s' • ev m d.1.2 + ev m d.1.2 = x + s • ev m d.1.1 + (s' + 1) • ev m d.1.2 := by rw [add_smul, one_smul]; abel
    unfold cur
    simp only [e1, e2]; ring
  simp only [h1, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  have h2 : ∀ s : ℕ, ∑ s' ∈ range k, (A (x + s • ev m d.1.1 + (s' + 1) • ev m d.1.2, d.1.1) - A (x + s • ev m d.1.1 + s' • ev m d.1.2, d.1.1)) =
      A (x + k • ev m d.1.2 + s • ev m d.1.1, d.1.1) - A (x + s • ev m d.1.1, d.1.1) := by
    intro s
    rw [Finset.sum_range_sub fun s' => A (x + s • ev m d.1.1 + s' • ev m d.1.2, d.1.1), zero_smul, add_zero, add_right_comm]
  have h3 : ∑ s ∈ range k, ∑ s' ∈ range k, (A (x + (s + 1) • ev m d.1.1 + s' • ev m d.1.2, d.1.2) - A (x + s • ev m d.1.1 + s' • ev m d.1.2, d.1.2)) =
      ∑ s' ∈ range k, (A (x + k • ev m d.1.1 + s' • ev m d.1.2, d.1.2) - A (x + s' • ev m d.1.2, d.1.2)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s' _ => ?_
    rw [Finset.sum_range_sub fun s => A (x + s • ev m d.1.1 + s' • ev m d.1.2, d.1.2), zero_smul, add_zero]
  rw [h3, Finset.sum_congr rfl fun s _ => h2 s, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  ring

variable {n : ℕ} [NeZero n]

theorem cur_qbar (A : Bo (5 * n) → ℂ) (y : Si n) (d : HiggsIF.Dir2) :
    cur (qbar A) (y, d) = (1 / 625 : ℂ) * ∑ t : Offs, ∑ s ∈ range 5, ∑ s' ∈ range 5, cur A (pt y t + s • ev (5 * n) d.1.1 + s' • ev (5 * n) d.1.2, d) := by
  rw [Finset.sum_congr rfl fun t _ => stokes A (pt y t) d 5]
  simp only [cur, qbar, AvP.pt_shift, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

theorem cur_qbar_sq (A : Bo (5 * n) → ℂ) (y : Si n) (d : HiggsIF.Dir2) :
    ‖cur (qbar A) (y, d)‖ ^ 2 ≤ (1 / 125 : ℝ) * ∑ t : Offs, ∑ s ∈ range 5, ∑ s' ∈ range 5, ‖cur A (pt y t + s • ev (5 * n) d.1.1 + s' • ev (5 * n) d.1.2, d)‖ ^ 2 := by
  let S : Finset (Offs × ℕ × ℕ) := univ ×ˢ (range 5 ×ˢ range 5)
  let f : Offs × ℕ × ℕ → ℂ := fun p => cur A (pt y p.1 + p.2.1 • ev (5 * n) d.1.1 + p.2.2 • ev (5 * n) d.1.2, d)
  have h1 : ∑ t : Offs, ∑ s ∈ range 5, ∑ s' ∈ range 5, cur A (pt y t + s • ev (5 * n) d.1.1 + s' • ev (5 * n) d.1.2, d) = ∑ p ∈ S, f p := by
    simp only [S, Finset.sum_product, f]
  have h2 : ∑ t : Offs, ∑ s ∈ range 5, ∑ s' ∈ range 5, ‖cur A (pt y t + s • ev (5 * n) d.1.1 + s' • ev (5 * n) d.1.2, d)‖ ^ 2 = ∑ p ∈ S, ‖f p‖ ^ 2 := by
    simp only [S, Finset.sum_product, f]
  have h3 : (S.card : ℝ) = 3125 := by
    simp only [S, Finset.card_product, card_univ, Fintype.card_fun, Fintype.card_fin, card_range]; norm_num
  rw [cur_qbar, h1, h2, norm_mul]
  have h4 : ‖(1 / 625 : ℂ)‖ = 1 / 625 := by norm_num
  have h5 : ‖∑ p ∈ S, f p‖ ^ 2 ≤ (S.card : ℝ) * ∑ p ∈ S, ‖f p‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le S f) 2).trans sq_sum_le_card_mul_sum_sq
  rw [h4, mul_pow]; rw [h3] at h5
  nlinarith

theorem cur_qbar_sum (A : Bo (5 * n) → ℂ) : ∑ q, ‖cur (qbar A) q‖ ^ 2 ≤ (1 / 5 : ℝ) * ∑ q, ‖cur A q‖ ^ 2 := by
  rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right, Finset.mul_sum]
  refine Finset.sum_le_sum fun d _ => ?_
  refine (Finset.sum_le_sum fun y _ => cur_qbar_sq A y d).trans ?_
  rw [← Finset.mul_sum, ← sum_blocks fun x : Si (5 * n) => ∑ s ∈ range 5, ∑ s' ∈ range 5, ‖cur A (x + s • ev (5 * n) d.1.1 + s' • ev (5 * n) d.1.2, d)‖ ^ 2]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun s _ => Finset.sum_comm]
  have h1 : ∀ s s' : ℕ, ∑ x : Si (5 * n), ‖cur A (x + s • ev (5 * n) d.1.1 + s' • ev (5 * n) d.1.2, d)‖ ^ 2 = ∑ x : Si (5 * n), ‖cur A (x, d)‖ ^ 2 := by
    intro s s'
    rw [← Equiv.sum_comp (Equiv.addRight (s • ev (5 * n) d.1.1 + s' • ev (5 * n) d.1.2)) fun x => ‖cur A (x, d)‖ ^ 2]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [Equiv.coe_addRight, add_assoc]
  simp only [h1, Finset.sum_const, card_range]
  simp only [nsmul_eq_mul]
  apply le_of_eq; push_cast; ring

theorem cur_Qb_sum {M N : ℕ} [NeZero M] (A : Bf M N) : ∀ (k h : ℕ), N - h = k → h ≤ N → ∑ q, ‖cur (Qb N h A) q‖ ^ 2 ≤ (1 / 5 : ℝ) ^ (N - h) * ∑ q, ‖cur A q‖ ^ 2 := by
  intro k
  induction k with
  | zero =>
    intro h hk hh
    obtain rfl : h = N := by omega
    rw [Qb_top]; simp
  | succ k ih =>
    intro h hk hh
    rw [Qb_step (show h < N by omega), show N - h = N - (h + 1) + 1 by omega, pow_succ']
    refine (cur_qbar_sum (n := side M h) (Qb N (h + 1) A)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (ih (h + 1) (by omega) (by omega)) (by norm_num)

/-! ## the fluctuation space -/

/-- two neighbouring parallel bonds differ by one plaquette and two bonds. -/
theorem nb {m : ℕ} (A : Bo m → ℂ) (z : Si m) (μ ν : Fin 3) (h : μ ≠ ν) (R : ℝ) (hR : ∀ d, ‖cur A (z, d)‖ ≤ R) :
    ‖A (z + ev m ν, μ) - A (z, μ)‖ ≤ R + ‖A (z, ν)‖ + ‖A (z + ev m μ, ν)‖ := by
  rcases lt_or_gt_of_ne h with h | h
  · have h1 := hR ⟨(μ, ν), h⟩
    have h2 : A (z + ev m ν, μ) - A (z, μ) = -cur A (z, ⟨(μ, ν), h⟩) + A (z + ev m μ, ν) - A (z, ν) := by simp only [cur]; ring
    rw [h2]
    refine (norm_sub_le _ _).trans ?_
    have h3 := norm_add_le (-cur A (z, ⟨(μ, ν), h⟩)) (A (z + ev m μ, ν))
    rw [norm_neg] at h3; linarith
  · have h1 := hR ⟨(ν, μ), h⟩
    have h2 : A (z + ev m ν, μ) - A (z, μ) = cur A (z, ⟨(ν, μ), h⟩) + A (z + ev m μ, ν) - A (z, ν) := by simp only [cur]; ring
    rw [h2]
    refine (norm_sub_le _ _).trans ?_
    have h3 := norm_add_le (cur A (z, ⟨(ν, μ), h⟩)) (A (z + ev m μ, ν))
    linarith

/-- the points of a block with offsets that are natural numbers. -/
def pn (y : Si n) (a b c : ℕ) : Si (5 * n) := corner y + c • ev (5 * n) 2 + b • ev (5 * n) 1 + a • ev (5 * n) 0

theorem pn_eq (y : Si n) (t : Offs) : pn y (t 0) (t 1) (t 2) = pt y t := AvP.corner_legs y t

theorem pn_off (y : Si n) {a b c : ℕ} (ha : a < 5) (hb : b < 5) (hc : c < 5) : pn y a b c = pt y ![⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩] := by
  rw [← pn_eq]; rfl

theorem pn_0 (y : Si n) (a b c : ℕ) : pn y (a + 1) b c = pn y a b c + ev (5 * n) 0 := by unfold pn; rw [add_smul, one_smul]; abel
theorem pn_1 (y : Si n) (a b c : ℕ) : pn y a (b + 1) c = pn y a b c + ev (5 * n) 1 := by unfold pn; rw [add_smul, one_smul]; abel
theorem pn_2 (y : Si n) (a b c : ℕ) : pn y a b (c + 1) = pn y a b c + ev (5 * n) 2 := by unfold pn; rw [add_smul, one_smul]; abel

theorem tree_0 (y : Si n) {a b c : ℕ} (ha : a < 4) (hb : b < 5) (hc : c < 5) : (pn y a b c, (0 : Fin 3)) ∈ treeB n := by
  rw [pn_off y (by omega : a < 5) hb hc]
  refine ⟨?_, fun i hi => absurd hi (by simp)⟩
  show ((off (pt y _) 0 : Fin 5) : ℕ) ≤ 3
  rw [AvP.off_pt]; show a ≤ 3; omega

theorem tree_1 (y : Si n) {b c : ℕ} (hb : b < 4) (hc : c < 5) : (pn y 0 b c, (1 : Fin 3)) ∈ treeB n := by
  rw [pn_off y (by omega : 0 < 5) (by omega : b < 5) hc]
  refine ⟨?_, fun i hi => ?_⟩
  · show ((off (pt y _) 1 : Fin 5) : ℕ) ≤ 3
    rw [AvP.off_pt]; show b ≤ 3; omega
  · have hi : i < (1 : Fin 3) := hi
    have : i = 0 := by omega
    subst this
    show ((off (pt y _) 0 : Fin 5) : ℕ) = 0
    rw [AvP.off_pt]; rfl

theorem tree_2 (y : Si n) {c : ℕ} (hc : c < 4) : (pn y 0 0 c, (2 : Fin 3)) ∈ treeB n := by
  rw [pn_off y (by omega : 0 < 5) (by omega : 0 < 5) (by omega : c < 5)]
  refine ⟨?_, fun i hi => ?_⟩
  · show ((off (pt y _) 2 : Fin 5) : ℕ) ≤ 3
    rw [AvP.off_pt]; show c ≤ 3; omega
  · have hi : i < (2 : Fin 3) := hi
    show ((off (pt y _) i : Fin 5) : ℕ) = 0
    rw [AvP.off_pt]
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl <;> rfl

section fluc

variable (A : Bo (5 * n) → ℂ) (hA : ∀ b ∈ treeB n, A b = 0) (y : Si n) (R : ℝ) (hR : ∀ t d, ‖cur A (pt y t, d)‖ ≤ R)

include hA hR

theorem in_1 {b c : ℕ} (hb : b < 4) (hc : c < 5) : ∀ a, a < 5 → ‖A (pn y a b c, 1)‖ ≤ a * R := by
  intro a
  induction a with
  | zero => intro _; rw [hA _ (tree_1 y hb hc)]; simp
  | succ a ih =>
    intro ha
    have h1 := nb A (pn y a b c) 1 0 (by decide) R (by rw [pn_off y (by omega : a < 5) (by omega : b < 5) hc]; exact hR _)
    rw [hA _ (tree_0 y (by omega : a < 4) (by omega : b < 5) hc), ← pn_1, hA _ (tree_0 y (by omega : a < 4) (by omega : b + 1 < 5) hc), ← pn_0] at h1
    have h2 := ih (by omega)
    have h3 := norm_sub_norm_le (A (pn y (a + 1) b c, 1)) (A (pn y a b c, 1))
    simp only [norm_zero, add_zero] at h1
    push_cast; linarith

theorem in_2' {c : ℕ} (hc : c < 4) : ∀ b, b < 5 → ‖A (pn y 0 b c, 2)‖ ≤ b * R := by
  intro b
  induction b with
  | zero => intro _; rw [hA _ (tree_2 y hc)]; simp
  | succ b ih =>
    intro hb
    have h1 := nb A (pn y 0 b c) 2 1 (by decide) R (by rw [pn_off y (by omega : 0 < 5) (by omega : b < 5) (by omega : c < 5)]; exact hR _)
    rw [hA _ (tree_1 y (by omega : b < 4) (by omega : c < 5)), ← pn_2, hA _ (tree_1 y (by omega : b < 4) (by omega : c + 1 < 5)), ← pn_1] at h1
    have h2 := ih (by omega)
    have h3 := norm_sub_norm_le (A (pn y 0 (b + 1) c, 2)) (A (pn y 0 b c, 2))
    simp only [norm_zero, add_zero] at h1
    push_cast; linarith

theorem in_2 {b c : ℕ} (hb : b < 5) (hc : c < 4) : ∀ a, a < 5 → ‖A (pn y a b c, 2)‖ ≤ (a + b) * R := by
  intro a
  induction a with
  | zero => intro _; simpa using in_2' A hA y R hR hc b hb
  | succ a ih =>
    intro ha
    have h1 := nb A (pn y a b c) 2 0 (by decide) R (by rw [pn_off y (by omega : a < 5) hb (by omega : c < 5)]; exact hR _)
    rw [hA _ (tree_0 y (by omega : a < 4) hb (by omega : c < 5)), ← pn_2, hA _ (tree_0 y (by omega : a < 4) hb (by omega : c + 1 < 5)), ← pn_0] at h1
    have h2 := ih (by omega)
    have h3 := norm_sub_norm_le (A (pn y (a + 1) b c, 2)) (A (pn y a b c, 2))
    simp only [norm_zero, add_zero] at h1
    push_cast; linarith

/-- the bonds inside a block. -/
theorem inner (t : Offs) (μ : Fin 3) (h : (t μ : ℕ) < 4) : ‖A (pt y t, μ)‖ ≤ 8 * R := by
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR t ⟨(0, 1), by decide⟩)
  have h0 := (t 0).isLt
  have h1 := (t 1).isLt
  have h2 := (t 2).isLt
  have c0 : ((t 0 : ℕ) : ℝ) ≤ 4 := by exact_mod_cast (by omega : (t 0 : ℕ) ≤ 4)
  have c1 : ((t 1 : ℕ) : ℝ) ≤ 4 := by exact_mod_cast (by omega : (t 1 : ℕ) ≤ 4)
  rw [← pn_eq]
  have hμ : μ = 0 ∨ μ = 1 ∨ μ = 2 := by omega
  rcases hμ with rfl | rfl | rfl
  · rw [hA _ (tree_0 y h h1 h2)]; simp; linarith
  · refine (in_1 A hA y R hR h h2 _ h0).trans ?_
    nlinarith
  · refine (in_2 A hA y R hR h1 h _ h0).trans ?_
    nlinarith

end fluc

/-- the bonds of a face differ from the reference bond by plaquettes and inner bonds. -/
theorem face_diff (A : Bo (5 * n) → ℂ) (hA : ∀ b ∈ treeB n, A b = 0) (y : Si n) (μ : Fin 3) (R R' : ℝ) (hR : ∀ t d, ‖cur A (pt y t, d)‖ ≤ R) (hR' : ∀ t d, ‖cur A (pt (y + ev n μ) t, d)‖ ≤ R') :
    ∀ (m : ℕ) (t : Offs), (t μ : ℕ) = 4 → ∑ i, (t i : ℕ) = m + 4 → ‖A (pt y t, μ) - A (pt y (t0 μ), μ)‖ ≤ m * (R + 8 * R + 8 * R') := by
  intro m
  induction m with
  | zero =>
    intro t h4 hs
    have : t = t0 μ := by
      funext i
      apply Fin.ext
      by_cases hi : i = μ
      · subst hi; rw [h4, t0_self]
      · have h1 : (t i : ℕ) + (t μ : ℕ) ≤ ∑ i, (t i : ℕ) := by
          rw [← Finset.sum_pair (f := fun i => (t i : ℕ)) hi]
          exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
        simp only [t0, hi, if_false]; show (t i : ℕ) = 0; omega
    rw [this]; simp
  | succ m ih =>
    intro t h4 hs
    obtain ⟨i, hi, hti⟩ : ∃ i, i ≠ μ ∧ 1 ≤ (t i : ℕ) := by
      by_contra hcon
      push Not at hcon
      have : ∑ i, (t i : ℕ) = (t μ : ℕ) := Finset.sum_eq_single μ (fun i _ hi => by have := hcon i hi; omega) fun h => absurd (mem_univ _) h
      omega
    have hlt := (t i).isLt
    let t' : Offs := Function.update t i ⟨(t i : ℕ) - 1, by omega⟩
    have ht'i : (t' i : ℕ) = (t i : ℕ) - 1 := by simp [t']
    have ht'μ : (t' μ : ℕ) = 4 := by simp only [t']; rw [Function.update_of_ne (Ne.symm hi)]; exact h4
    have hs' : ∑ j, (t' j : ℕ) = m + 4 := by
      have e1 : ∑ j, (t j : ℕ) = (t i : ℕ) + ∑ j ∈ univ.erase i, (t j : ℕ) := (Finset.add_sum_erase _ _ (mem_univ i)).symm
      have e2 : ∑ j, (t' j : ℕ) = (t' i : ℕ) + ∑ j ∈ univ.erase i, (t' j : ℕ) := (Finset.add_sum_erase _ _ (mem_univ i)).symm
      have e3 : ∑ j ∈ univ.erase i, (t' j : ℕ) = ∑ j ∈ univ.erase i, (t j : ℕ) := Finset.sum_congr rfl fun j hj => by
        simp only [t']; rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      omega
    have hpt : pt y t' + ev (5 * n) i = pt y t := by
      have := AvP.pt_step y t' i 1 (by omega)
      rw [one_smul] at this
      rw [this]; congr 1
      funext j
      apply Fin.ext
      by_cases hj : j = i
      · subst hj; simp only [Function.update_self]; omega
      · rw [Function.update_of_ne hj]; simp only [t']; rw [Function.update_of_ne hj]
    have hpt' : pt y t' + ev (5 * n) μ = pt (y + ev n μ) (Function.update t' μ ⟨(t' μ : ℕ) + 1 - 5, by omega⟩) := by
      have := AvP.pt_step' y t' μ 1 (by omega) (by omega)
      rw [one_smul] at this; exact this
    have h1 := nb A (pt y t') μ i (Ne.symm hi) R (hR t')
    rw [hpt, hpt'] at h1
    have h2 := inner A hA y R hR t' i (by omega)
    have h3 := inner A hA (y + ev n μ) R' hR' (Function.update t' μ ⟨(t' μ : ℕ) + 1 - 5, by omega⟩) i (by rw [Function.update_of_ne hi]; omega)
    have h5 := ih t' ht'μ hs'
    have h6 := norm_sub_le_norm_sub_add_norm_sub (A (pt y t, μ)) (A (pt y t', μ)) (A (pt y (t0 μ), μ))
    push_cast; linarith

/-- all bonds that start in a block. -/
theorem bond_le (A : Bo (5 * n) → ℂ) (hq : qbar A = 0) (hA : ∀ b ∈ treeB n, A b = 0) (y : Si n) (μ : Fin 3) (R R' : ℝ) (hR : ∀ t d, ‖cur A (pt y t, d)‖ ≤ R)
    (hR' : ∀ t d, ‖cur A (pt (y + ev n μ) t, d)‖ ≤ R') (t : Offs) : ‖A (pt y t, μ)‖ ≤ 432 * (R + R') := by
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR t ⟨(0, 1), by decide⟩)
  have hR0' : 0 ≤ R' := (norm_nonneg _).trans (hR' t ⟨(0, 1), by decide⟩)
  have hf : ∀ t : Offs, (t μ : ℕ) = 4 → ‖A (pt y t, μ) - A (pt y (t0 μ), μ)‖ ≤ 72 * (R + R') := by
    intro t h4
    have h1 : 4 ≤ ∑ i, (t i : ℕ) := h4 ▸ Finset.single_le_sum (f := fun i => (t i : ℕ)) (fun _ _ => Nat.zero_le _) (mem_univ μ)
    have h2 : ∑ i, (t i : ℕ) ≤ 12 := by
      have : ∑ i, (t i : ℕ) ≤ ∑ _i : Fin 3, 4 := Finset.sum_le_sum fun i _ => by have := (t i).isLt; omega
      simpa using this
    have h3 := face_diff A hA y μ R R' hR hR' (∑ i, (t i : ℕ) - 4) t h4 (by omega)
    have h5 : ((∑ i, (t i : ℕ) - 4 : ℕ) : ℝ) ≤ 8 := by exact_mod_cast (by omega : ∑ i, (t i : ℕ) - 4 ≤ 8)
    refine h3.trans ?_
    nlinarith
  let v : Bo n → ℂ := fun c => A (pt c.1 (t0 c.2), c.2)
  have h1 : qbar (fun b => A b - faceF v b) (y, μ) = -(1 / 5 * A (pt y (t0 μ), μ)) := by
    rw [qbar_sub, qbar_faceF, hq]; simp [v]
  have h2 : ‖qbar (fun b => A b - faceF v b) (y, μ)‖ ≤ 72 * (R + R') := by
    refine norm_qbar_le _ _ _ fun t s hs => ?_
    have ht := (t μ).isLt
    simp only
    by_cases h5 : (t μ : ℕ) + s < 5
    · rw [AvP.pt_step y t μ s h5]
      unfold faceF
      simp only [AvP.off_pt, AvP.bl_pt, Function.update_self]
      by_cases h4 : (t μ : ℕ) + s = 4
      · rw [if_pos h4]
        exact hf _ (by rw [Function.update_self]; exact h4)
      · rw [if_neg h4, sub_zero]
        refine (inner A hA y R hR _ μ (by rw [Function.update_self]; show (t μ : ℕ) + s < 4; omega)).trans ?_
        linarith
    · rw [AvP.pt_step' y t μ s (by omega) (by omega)]
      unfold faceF
      simp only [AvP.off_pt, AvP.bl_pt, Function.update_self]
      rw [if_neg (by omega), sub_zero]
      refine (inner A hA (y + ev n μ) R' hR' _ μ (by rw [Function.update_self]; show (t μ : ℕ) + s - 5 < 4; omega)).trans ?_
      linarith
  rw [h1, norm_neg, norm_mul] at h2
  have h3 : ‖(1 / 5 : ℂ)‖ = 1 / 5 := by norm_num
  rw [h3] at h2
  have ht := (t μ).isLt
  by_cases h4 : (t μ : ℕ) = 4
  · have h5 := hf t h4
    have h6 := norm_sub_norm_le (A (pt y t, μ)) (A (pt y (t0 μ), μ))
    linarith
  · have h5 := inner A hA y R hR t μ (by omega)
    linarith

theorem fluc_floor (A : Bo (5 * n) → ℂ) (hq : qbar A = 0) (hA : ∀ b ∈ treeB n, A b = 0) : ∑ b, ‖A b‖ ^ 2 ≤ 279936000 * ∑ q, ‖cur A q‖ ^ 2 := by
  let W : Si n → ℝ := fun y => ∑ t : Offs, ∑ d, ‖cur A (pt y t, d)‖ ^ 2
  have hW0 : ∀ y, 0 ≤ W y := fun y => Finset.sum_nonneg fun t _ => Finset.sum_nonneg fun d _ => by positivity
  let R : Si n → ℝ := fun y => Real.sqrt (W y)
  have hRsq : ∀ y, R y ^ 2 = W y := fun y => Real.sq_sqrt (hW0 y)
  have hR : ∀ y t d, ‖cur A (pt y t, d)‖ ≤ R y := by
    intro y t d
    refine Real.le_sqrt_of_sq_le ?_
    have h1 : ‖cur A (pt y t, d)‖ ^ 2 ≤ ∑ d, ‖cur A (pt y t, d)‖ ^ 2 := Finset.single_le_sum (f := fun d => ‖cur A (pt y t, d)‖ ^ 2) (fun _ _ => by positivity) (mem_univ d)
    exact h1.trans (Finset.single_le_sum (f := fun t => ∑ d, ‖cur A (pt y t, d)‖ ^ 2) (fun _ _ => Finset.sum_nonneg fun d _ => by positivity) (mem_univ t))
  have hWs : ∑ y, W y = ∑ q, ‖cur A q‖ ^ 2 := by
    rw [Fintype.sum_prod_type, sum_blocks]
  have h1 : ∀ (y : Si n) (μ : Fin 3), ∑ t : Offs, ‖A (pt y t, μ)‖ ^ 2 ≤ 46656000 * (W y + W (y + ev n μ)) := by
    intro y μ
    have h2 : ∀ t : Offs, ‖A (pt y t, μ)‖ ^ 2 ≤ 373248 * (W y + W (y + ev n μ)) := by
      intro t
      have h3 := bond_le A hq hA y μ (R y) (R (y + ev n μ)) (hR y) (hR _) t
      have h4 := pow_le_pow_left₀ (norm_nonneg _) h3 2
      rw [← hRsq, ← hRsq]
      nlinarith [sq_nonneg (R y - R (y + ev n μ))]
    refine (Finset.sum_le_sum fun t _ => h2 t).trans ?_
    rw [Finset.sum_const]
    simp only [card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
    apply le_of_eq; push_cast; ring
  rw [sum_bonds, Fintype.sum_prod_type_right]
  refine (Finset.sum_le_sum fun μ _ => Finset.sum_le_sum fun y _ => h1 y μ).trans ?_
  have h5 : ∀ μ : Fin 3, ∑ y : Si n, W (y + ev n μ) = ∑ y, W y := fun μ => Equiv.sum_comp (Equiv.addRight (ev n μ)) W
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, h5, hWs, Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  apply le_of_eq; push_cast; ring

end EnG

open EnG in
/-- the two elementary estimates for the gauge part. -/
theorem curvFloor : CurvFloor := by
  refine ⟨fun M N h _ hh A _ => cur_Qb_sum A _ h rfl hh, 1 / 279936000, by norm_num, fun n _ A hq hA => ?_⟩
  have h1 := fluc_floor A hq hA
  linarith

end

end PaperLean

#print axioms PaperLean.engRec
#print axioms PaperLean.datEq
#print axioms PaperLean.flucCoord
#print axioms PaperLean.densEq
#print axioms PaperLean.curvFloor
#print axioms PaperLean.enStep
#print axioms PaperLean.engCube
#print axioms PaperLean.engTot
