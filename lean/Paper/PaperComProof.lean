import PaperIndF
import PaperMinProof
import PaperNetProof
import PaperTayProof
import PaperMinfProof

/-!
# Proof of `Compar` (L2: comparison of hole-free functions at two families)

* `CoP.core`: two families over ONE system whose data differ by `κ'` in the ball of radius `R` around the site of `y₀`. One more parameter with two values and the weight `W x = max 1 (E exp(-g₂ 5^(-κ) d(x, y₀)))`, `E = τ / max κ' (τ exp(-g₂ R)) ≤ exp(g₂ R)`: in the ball `W κ' ≤ τ`, outside of it `W ≤ 3`,
  so the family of data with this parameter has a bound of the size `τ` and the rate `(gf - g₂) + g₂ = gf`; by `MinF1` it has a family of solutions, by uniqueness this is the family at the two values. The mixed difference (`prodNB`) gives the factor `2/W y₀`.
* `CoP.two`: the systems `s` and `s.comap fld`; the solution for the data cut off outside of the ball is a family with the same bounds for both systems; use `core` twice.
* `CoP.gau`: the gauge function `lam` is replaced by `ν = -(lam q + χ (lam - lam q))`, which has small differences everywhere (`CoP.walk`, `CoP.nu_d`); the family for the data multiplied by `exp(∓ i ν)` is again a family of critical configurations, and `Loc.gauge` removes `ν`.
* `CoP.dat_bd`, `CoP.phs_bd`: the bounds of the data, averages and phases one height above, from `minF4All`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Finset
open scoped BigOperators Classical

namespace PaperLean
namespace CoP

noncomputable section

open NewLeanP5 (cd dT)

/-! ## walks in a ball, the cut off gauge function -/

section
variable {n : ℕ} [NeZero n]

theorem cd_comm (a b : ZMod n) : cd a b = cd b a := by simp [cd, min_comm]

theorem dT_upd {q z : Si n} {r : ℕ} (hz : dT z q ≤ r) (μ : Fin 3) (t : ZMod n) (ht : cd t (q μ) ≤ r) : dT (Function.update z μ t) q ≤ r := by
  refine Finset.sup_le fun i _ => ?_
  by_cases h : i = μ
  · subst h; simpa using ht
  · simpa [Function.update_of_ne h] using (MiP.cd_le z q i).trans hz

theorem upd_ev (z : Si n) (μ : Fin 3) (t : ZMod n) : Function.update z μ t + ev n μ = Function.update z μ (t + 1) := by
  funext i
  have h := AvP.add_smul_ev (Function.update z μ t) 1 μ i
  rw [one_smul] at h
  rw [h]
  by_cases hi : i = μ
  · subst hi; simp
  · simp [hi]

/-- one leg of a walk that does not leave the ball. -/
theorem leg {f : Si n → ℝ} {q : Si n} {r : ℕ} {a : ℝ} (ha : 0 ≤ a) (h : ∀ y μ, dT y q ≤ r → dT (y + ev n μ) q ≤ r → |f (y + ev n μ) - f y| ≤ a) {z : Si n} (hz : dT z q ≤ r) (μ : Fin 3) (hzq : z μ = q μ)
    (t : ZMod n) (ht : cd t (q μ) ≤ r) : |f (Function.update z μ t) - f z| ≤ r * a := by
  have key : ∀ j : ℕ, j ≤ r → |f (Function.update z μ (q μ + (j : ℕ))) - f z| ≤ j * a ∧ |f (Function.update z μ (q μ - (j : ℕ))) - f z| ≤ j * a := by
    intro j
    induction j with
    | zero => intro _; rw [← hzq]; simp
    | succ j ih =>
      intro hj
      obtain ⟨h1, h2⟩ := ih (by omega)
      have hb : ∀ m : ℕ, m ≤ r → dT (Function.update z μ (q μ + (m : ℕ))) q ≤ r ∧ dT (Function.update z μ (q μ - (m : ℕ))) q ≤ r := fun m hm =>
        ⟨dT_upd hz μ _ ((MiP.cd_cast (m : ℤ) (by push_cast; ring)).trans (by simpa using hm)), dT_upd hz μ _ ((MiP.cd_cast (-(m : ℤ)) (by push_cast; ring)).trans (by simpa using hm))⟩
      constructor
      · have h3 := h (Function.update z μ (q μ + (j : ℕ))) μ (hb j (by omega)).1
        rw [upd_ev, show q μ + (j : ZMod n) + 1 = q μ + ((j + 1 : ℕ) : ZMod n) by push_cast; ring] at h3
        have h4 := h3 (hb (j + 1) hj).1
        have h5 := abs_sub_le (f (Function.update z μ (q μ + ((j + 1 : ℕ) : ZMod n)))) (f (Function.update z μ (q μ + (j : ZMod n)))) (f z)
        push_cast at h4 h5 h1 ⊢; linarith
      · have h3 := h (Function.update z μ (q μ - ((j + 1 : ℕ) : ZMod n))) μ (hb (j + 1) hj).2
        rw [upd_ev, show q μ - ((j + 1 : ℕ) : ZMod n) + 1 = q μ - (j : ZMod n) by push_cast; ring] at h3
        have h4 := h3 (hb j (by omega)).2
        rw [abs_sub_comm] at h4
        have h5 := abs_sub_le (f (Function.update z μ (q μ - ((j + 1 : ℕ) : ZMod n)))) (f (Function.update z μ (q μ - (j : ZMod n)))) (f z)
        push_cast at h4 h5 h2 ⊢; linarith
  obtain ⟨k, hk, e⟩ := MiP.cd_ex t (q μ)
  have hkr : k.natAbs ≤ r := e ▸ ht
  have h6 := key k.natAbs hkr
  have h7 : ((k.natAbs : ℕ) : ℝ) * a ≤ r * a := mul_le_mul_of_nonneg_right (by exact_mod_cast hkr) ha
  obtain ⟨m, hm⟩ := Int.eq_nat_or_neg k
  rcases hm with hm | hm
  · have : t = q μ + ((k.natAbs : ℕ) : ZMod n) := by
      have : ((k.natAbs : ℕ) : ZMod n) = (k : ZMod n) := by rw [hm]; simp
      rw [this, hk]; ring
    rw [this]; exact h6.1.trans h7
  · have : t = q μ - ((k.natAbs : ℕ) : ZMod n) := by
      have : ((k.natAbs : ℕ) : ZMod n) = -(k : ZMod n) := by rw [hm]; simp
      rw [this, hk]; ring
    rw [this]; exact h6.2.trans h7

/-- a function with small differences in a ball is close to its value at the centre. -/
theorem walk {f : Si n → ℝ} {q : Si n} {r : ℕ} {a : ℝ} (ha : 0 ≤ a) (h : ∀ y μ, dT y q ≤ r → dT (y + ev n μ) q ≤ r → |f (y + ev n μ) - f y| ≤ a) {y : Si n} (hy : dT y q ≤ r) : |f y - f q| ≤ 3 * r * a := by
  have hc := fun i => (MiP.cd_le y q i).trans hy
  have h0 : dT q q ≤ r := by rw [MiP.dT_self]; omega
  have h1 := dT_upd h0 0 (y 0) (hc 0)
  have h2 := dT_upd h1 1 (y 1) (hc 1)
  have l1 := leg ha h h0 0 rfl (y 0) (hc 0)
  have l2 := leg ha h h1 1 (by simp) (y 1) (hc 1)
  have l3 := leg ha h h2 2 (by simp) (y 2) (hc 2)
  have e : Function.update (Function.update (Function.update q 0 (y 0)) 1 (y 1)) 2 (y 2) = y := by
    funext i; fin_cases i <;> simp
  rw [e] at l3
  have h5 := abs_sub_le (f y) (f (Function.update (Function.update q 0 (y 0)) 1 (y 1))) (f q)
  have h6 := abs_sub_le (f (Function.update (Function.update q 0 (y 0)) 1 (y 1))) (f (Function.update q 0 (y 0))) (f q)
  linarith

/-- the cut off: `1` on the ball `R`, `0` from the distance `2R` on. -/
def chi (R : ℕ) (q y : Si n) : ℝ := max 0 (min 1 (2 - (dT y q : ℝ) / R))
theorem chi_nn (R : ℕ) (q y : Si n) : 0 ≤ chi R q y := le_max_left _ _
theorem chi_le (R : ℕ) (q y : Si n) : chi R q y ≤ 1 := max_le zero_le_one (min_le_left _ _)
theorem chi_in {R : ℕ} (hR : 1 ≤ R) {q y : Si n} (h : dT y q ≤ R) : chi R q y = 1 := by
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  have h1 : (dT y q : ℝ) / R ≤ 1 := (div_le_one hR').2 (by exact_mod_cast h)
  unfold chi; rw [min_eq_left (by linarith), max_eq_right zero_le_one]
theorem chi_out {R : ℕ} (hR : 1 ≤ R) {q y : Si n} (h : 2 * R ≤ dT y q) : chi R q y = 0 := by
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  have h1 : 2 ≤ (dT y q : ℝ) / R := (le_div_iff₀ hR').2 (by exact_mod_cast h)
  unfold chi; exact max_eq_left ((min_le_right _ _).trans (by linarith))
theorem chi_lip {R : ℕ} (hR : 1 ≤ R) (q y y' : Si n) (h : dT y q ≤ dT y' q + 1) (h' : dT y' q ≤ dT y q + 1) : |chi R q y - chi R q y'| ≤ 1 / R := by
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  have h1 : (dT y q : ℝ) ≤ dT y' q + 1 := by exact_mod_cast h
  have h2 : (dT y' q : ℝ) ≤ dT y q + 1 := by exact_mod_cast h'
  unfold chi
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp) ((abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp) ?_)))
  rw [show 2 - (dT y q : ℝ) / R - (2 - (dT y' q : ℝ) / R) = ((dT y' q : ℝ) - dT y q) / R by ring, abs_div, abs_of_pos hR']
  exact div_le_div_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) hR'.le

/-- **the cut off gauge function**: minus `lam` in the ball `R`, constant outside of the ball `2R`, with small differences everywhere. -/
def nu (R : ℕ) (q : Si n) (lam : Si n → ℝ) (y : Si n) : ℝ := -(lam q + chi R q y * (lam y - lam q))
theorem nu_in {R : ℕ} (hR : 1 ≤ R) {q y : Si n} (lam : Si n → ℝ) (h : dT y q ≤ R) : nu R q lam y = -lam y := by
  unfold nu; rw [chi_in hR h]; ring
theorem nu_d {R : ℕ} (hR : 1 ≤ R) {q : Si n} {lam : Si n → ℝ} {a : ℝ} (ha : 0 ≤ a) (h : ∀ y μ, dT y q ≤ 2 * R → dT (y + ev n μ) q ≤ 2 * R → |lam (y + ev n μ) - lam y| ≤ a) (y : Si n) (μ : Fin 3) :
    |nu R q lam (y + ev n μ) - nu R q lam y| ≤ 7 * a := by
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  have d1 : dT y q ≤ dT (y + ev n μ) q + 1 := by
    have h1 := MiP.dT_tri y (y + ev n μ) q; have h2 := MiP.dT_ev1 y μ; omega
  have d2 : dT (y + ev n μ) q ≤ dT y q + 1 := by
    have h1 := MiP.dT_tri (y + ev n μ) y q; have h2 := MiP.dT_ev1 y μ; rw [MiP.dT_comm (y + ev n μ) y] at h1; omega
  by_cases h1 : dT y q ≤ 2 * R
  · by_cases h2 : dT (y + ev n μ) q ≤ 2 * R
    · have h3 := h y μ h1 h2
      have h4 := walk ha h h1
      have h5 := chi_lip hR q (y + ev n μ) y d2 d1
      have h6 : |(chi R q (y + ev n μ) - chi R q y) * (lam y - lam q)| ≤ 6 * a := by
        rw [abs_mul]
        calc _ ≤ 1 / (R : ℝ) * (3 * ((2 * R : ℕ) : ℝ) * a) := mul_le_mul h5 h4 (abs_nonneg _) (by positivity)
          _ = 6 * a := by push_cast; field_simp; ring
      have h7 : |chi R q (y + ev n μ) * (lam (y + ev n μ) - lam y)| ≤ a := by
        rw [abs_mul, abs_of_nonneg (chi_nn _ _ _)]
        exact (mul_le_of_le_one_left (abs_nonneg _) (chi_le _ _ _)).trans h3
      have e : nu R q lam (y + ev n μ) - nu R q lam y = -(chi R q (y + ev n μ) * (lam (y + ev n μ) - lam y) + (chi R q (y + ev n μ) - chi R q y) * (lam y - lam q)) := by unfold nu; ring
      rw [e, abs_neg]
      exact (abs_add_le _ _).trans (by linarith)
    · have e : nu R q lam (y + ev n μ) - nu R q lam y = 0 := by unfold nu; rw [chi_out hR (by omega : 2 * R ≤ dT y q), chi_out hR (by omega : 2 * R ≤ dT (y + ev n μ) q)]; ring
      rw [e, abs_zero]; positivity
  · have e : nu R q lam (y + ev n μ) - nu R q lam y = 0 := by unfold nu; rw [chi_out hR (by omega : 2 * R ≤ dT y q), chi_out hR (by omega : 2 * R ≤ dT (y + ev n μ) q)]; ring
    rw [e, abs_zero]; positivity

end

/-! ## the parameter with two values, with a weight that depends on the point -/

section
variable {Q : Type}

/-- one more parameter with the weight `W x`. -/
def oneW (W : Q → ℝ) (hW : ∀ x, 1 ≤ W x) : Wts Q Unit where
  wt := fun x T => if T = ∅ then 1 else W x
  wt_empty := fun x => by simp
  one_le := fun x T => by split_ifs; exacts [le_rfl, hW x]
  wt_mono := fun x S T h => by
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact hW x
    · exact absurd (Finset.subset_empty.1 (h2 ▸ h)) h1
    · exact le_rfl
  wt_union := fun x S T => by
    have := hW x
    by_cases h1 : S = ∅ <;> by_cases h2 : T = ∅ <;> simp [h1, h2, Finset.union_eq_empty]
    nlinarith

variable {s : Sys Q} {W : Q → ℝ} {hW : ∀ x, 1 ≤ W x}

theorem oneW_wt (x : Q) (T : Finset Unit) (hT : T ≠ ∅) : (oneW W hW).swi.wt x T = W x := ite_eq_right hT

theorem oneW_lip {d : Q → Q → ℕ} {γ : ℝ} (hγ : 0 ≤ γ) (h : ∀ x x', W x ≤ Real.exp (γ * (d x x' : ℝ)) * W x') : (oneW W hW).swi.Lip d 1 γ := by
  intro x x' T
  rw [one_mul]
  by_cases hT : T = ∅
  · subst hT
    rw [Sys.wt_empty, Sys.wt_empty, mul_one]; exact Real.one_le_exp (by positivity)
  · rw [oneW_wt x T hT, oneW_wt x' T hT]
    exact h x x'

def bv (ω : (oneW W hW).swi.Om) : Bool := ω ()
/-- the value of the parameter. -/
def tg (ω : (s.prod (oneW W hW).swi).Om) : Bool := bv (sndO ω)

theorem tg_NB (x : Q) : (s.prod (oneW W hW).swi).NB x (fun ω => if tg ω then (1 : ℂ) else 0) (W x) := by
  have h6 := Sys.NB.of_reads (s := (oneW W hW).swi) x ({()} : Finset Unit) (F := fun ω => if bv ω then (1 : ℂ) else 0) (M := 1) zero_le_one
      (fun ω ω' hω => by
        have : bv ω = bv ω' := hω () (Finset.mem_singleton_self _)
        simp only [this]) (fun ω => by split_ifs <;> simp)
  exact (NeP.snd_NB (s := s) h6).mono (le_of_eq (by rw [oneW_wt _ _ (Finset.singleton_ne_empty _), mul_one]))

theorem sumU (g : (Unit → Bool) → ℂ) : ∑ S' ∈ ({()} : Finset Unit).powerset, (-1 : ℂ) ^ (({()} : Finset Unit).card - S'.card) * g (fun i => if i ∈ S' then true else false) = g (fun _ => true) - g (fun _ => false) := by
  have e1 : (({()} : Finset Unit)).powerset = {∅, {()}} := by decide
  rw [e1, Finset.sum_pair (by decide)]
  simp
  ring

/-- the family that interpolates between two families. -/
theorem mix_NB {x : Q} {F G : s.Om → ℂ} {A D : ℝ} (hG : s.NB x G A) (hD : s.NB x (fun ω => F ω - G ω) D) :
    (s.prod (oneW W hW).swi).NB x (fun ω => if tg ω then F (fstO ω) else G (fstO ω)) (A + W x * D) := by
  refine ((NeP.fst_NB hG).add ((tg_NB x).mul (NeP.fst_NB hD))).congr fun ω => ?_
  split_ifs <;> ring

theorem mix_diff {x : Q} {Φ : (s.prod (oneW W hW).swi).Om → ℂ} {B : ℝ} (h : (s.prod (oneW W hW).swi).NB x Φ B) :
    s.NB x (fun ω => Φ (pairO ω fun _ => true) - Φ (pairO ω fun _ => false)) (2 * B / W x) := by
  have h1 := (prodNB s (oneW W hW).swi x).2.2.2.2 Φ B h ({()} : Finset Unit) (fun _ => false) (fun _ => true)
  rw [oneW_wt _ _ (Finset.singleton_ne_empty _)] at h1
  refine (h1.congr fun ω => ?_).mono (le_of_eq (by show (2 : ℝ) ^ (1 : ℕ) * B / W x = _; rw [pow_one]))
  refine (sumU fun v => Φ (pairO ω v)).symm.trans ?_
  refine Finset.sum_congr rfl fun S' _ => ?_
  congr 3
  funext i
  congr

end

/-! ## families of critical configurations with given data -/

section
variable [LamR]
variable {M N i : ℕ} [NeZero M] {δ Mc gM x₀ : ℝ} {k : MinC} {s : Sys (Si (side M N))}

theorem sys_mono {g g' : ℝ} (hs : SysH N i g s) (hg : g ≤ g') : SysH N i g' s := fun x x' T => by
  refine (hs x x' T).trans (mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans (s.one_le _ _)))
  rw [one_mul, one_mul]
  exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hg (by positivity)) (by positivity))

/-- a system seen through a 1-Lipschitz map has the same rate. -/
theorem sys_comap {g : ℝ} (hs : SysH N i g s) (hg : 0 ≤ g) {fld : Si (side M N) → Si (side M N)} (hf : ∀ x x', dT (fld x) (fld x') ≤ dT x x') : SysH N i g (s.comap fld) := fun x x' T => by
  refine (hs (fld x) (fld x') T).trans (mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans (s.one_le _ _)))
  rw [one_mul, one_mul]
  exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by exact_mod_cast hf x x') (by positivity))

/-- critical for its own data. -/
def CrF (K : GKer M N δ Mc) (i : ℕ) (x₀ : ℝ) (F : FF M N) : Prop := Crit K i x₀ F (F.dat i x₀) (F.dat' i x₀) (Qb N i F.α)

theorem ex_fam (hF1 : MinF1 δ Mc gM k) (hM : 2 * k.M₁ ∣ M) (hi : i ≤ N) (K : GKer M N δ Mc) (hx0 : 0 ≤ x₀) (hx : x₀ * 5 ^ (N - i) ≤ k.c₂) (hs : SysH N i gM s) {ζ ζ' : s.Om → Sc M i} {a : s.Om → Bf M i} {τ : ℝ}
    (hτ : 0 ≤ τ) (hτ2 : τ ≤ k.c₂) (hD : DBd N i s ζ ζ' a τ) :
    ∃ F : s.Om → FF M N, (∀ ω, CrF K i x₀ (F ω)) ∧ FBd N i s F (k.Cm * τ) ∧ ∀ ω, (F ω).dat i x₀ = ζ ω ∧ (F ω).dat' i x₀ = ζ' ω ∧ Qb N i (F ω).α = a ω := by
  obtain ⟨F, h1, h2, -⟩ := (hF1 M N i hM hi K x₀ hx0 hx).1 s hs ζ ζ' a τ hτ hτ2 hD
  have h3 : ∀ ω, (F ω).dat i x₀ = ζ ω ∧ (F ω).dat' i x₀ = ζ' ω ∧ Qb N i (F ω).α = a ω := fun ω => by
    obtain ⟨e1, e2, -⟩ := datEq δ Mc M N i hi K x₀ (F ω) _ _ _ (h1 ω)
    exact ⟨e1, e2, (h1 ω).avg⟩
  refine ⟨F, fun ω => ?_, h2, h3⟩
  unfold CrF
  rw [(h3 ω).1, (h3 ω).2.1, (h3 ω).2.2]; exact h1 ω

theorem uq (hF1 : MinF1 δ Mc gM k) (hM : 2 * k.M₁ ∣ M) (hi : i ≤ N) {K : GKer M N δ Mc} (hx0 : 0 ≤ x₀) (hx : x₀ * 5 ^ (N - i) ≤ k.c₂) {F F' : FF M N} (h : CrF K i x₀ F) (h' : CrF K i x₀ F')
    (e : F'.dat i x₀ = F.dat i x₀ ∧ F'.dat' i x₀ = F.dat' i x₀ ∧ Qb N i F'.α = Qb N i F.α) (b : FBd N i (SysPt _) (fun _ => F) k.c₀) (b' : FBd N i (SysPt _) (fun _ => F') k.c₀) : F = F' := by
  unfold CrF at h h'
  rw [e.1, e.2.1, e.2.2] at h'
  exact (hF1 M N i hM hi K x₀ hx0 hx).2 F F' _ _ _ h h' b b'

/-- **the comparison in one system.** The data of two families differ by `κ'` in the ball of radius `R` around the site of `y₀`: functions of the configuration at `y₀` differ by `2 B' (κ'/τ + exp(-g₂ R))`. -/
theorem core (hF1 : MinF1 δ Mc gM k) (hM : 2 * k.M₁ ∣ M) (hi : i ≤ N) (K : GKer M N δ Mc) (hx0 : 0 ≤ x₀) (hx : x₀ * 5 ^ (N - i) ≤ k.c₂) {gf g₂ : ℝ} (hg : 0 < g₂) (hgf : g₂ ≤ gf) (hgM : gf ≤ gM) (hg1 : gM ≤ 1)
    (hs : SysH N i (gf - g₂) s) {τ κ' : ℝ} (hτ : 0 < τ) (hτ2 : 7 * τ ≤ k.c₂) (hκ : 0 ≤ κ') (hκ2 : κ' ≤ τ) {R : ℕ} (y₀ : Si (side M N)) {G₁ G₂ : s.Om → FF M N} (c1 : ∀ ω, CrF K i x₀ (G₁ ω)) (c2 : ∀ ω, CrF K i x₀ (G₂ ω))
    (b1 : FBd N i s G₁ k.c₀) (b2 : FBd N i s G₂ k.c₀) (d1 : DBd N i s (fun ω => (G₁ ω).dat i x₀) (fun ω => (G₁ ω).dat' i x₀) (fun ω => Qb N i (G₁ ω).α) τ) (d2 : DBd N i s (fun ω => (G₂ ω).dat i x₀) (fun ω => (G₂ ω).dat' i x₀) (fun ω => Qb N i (G₂ ω).α) τ)
    (hd : ∀ x, dT (prj N i x) (prj N i y₀) < R → s.NB x (fun ω => (G₁ ω).dat i x₀ (prj N i x) - (G₂ ω).dat i x₀ (prj N i x)) (κ' * (1 / 5 : ℝ) ^ (N - i)) ∧ s.NB x (fun ω => (G₁ ω).dat' i x₀ (prj N i x) - (G₂ ω).dat' i x₀ (prj N i x)) (κ' * (1 / 5 : ℝ) ^ (N - i)) ∧
      ∀ μ, s.NB x (fun ω => Qb N i (G₁ ω).α (prj N i x, μ) - Qb N i (G₂ ω).α (prj N i x, μ)) (κ' * (1 / 5 : ℝ) ^ (N - i)))
    {Φ : FF M N → ℂ} {B' : ℝ} (hΦ : ∀ s' : Sys (Si (side M N)), SysH N i gf s' → ∀ G : s'.Om → FF M N, (∀ ω, CrF K i x₀ (G ω)) → FBd N i s' G (k.Cm * (7 * τ)) → s'.NB y₀ (fun ω => Φ (G ω)) B') :
    s.NB y₀ (fun ω => Φ (G₁ ω) - Φ (G₂ ω)) (2 * B' * (κ' / τ + Real.exp (-g₂ * R))) := by
  have hu : 0 < (1 / 5 : ℝ) ^ (N - i) := by positivity
  have hu5 : (1 / 5 : ℝ) ^ (N - i) * 5 ^ (N - i) = 1 := by rw [← mul_pow]; norm_num
  set u : ℝ := (1 / 5 : ℝ) ^ (N - i) with hudef
  have hg21 : g₂ ≤ 1 := by linarith
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  -- the weight
  set κ₁ : ℝ := max κ' (τ * Real.exp (-g₂ * R)) with hκ₁
  have hexp1 : Real.exp (-g₂ * R) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have hκ0 : 0 < κ₁ := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hκτ : κ₁ ≤ τ := max_le hκ2 (mul_le_of_le_one_right hτ.le hexp1)
  set E : ℝ := τ / κ₁ with hE
  have hE1 : 1 ≤ E := (one_le_div hκ0).2 hκτ
  have hE2 : E ≤ Real.exp (g₂ * R) := by
    rw [hE, div_le_iff₀ hκ0]
    calc τ = Real.exp (g₂ * R) * (τ * Real.exp (-g₂ * R)) := by rw [mul_left_comm, ← Real.exp_add]; simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) (Real.exp_pos _).le
  set W : Si (side M N) → ℝ := fun x => max 1 (E * Real.exp (-(g₂ * u) * (dT x y₀ : ℝ))) with hW
  have hW1 : ∀ x, 1 ≤ W x := fun x => le_max_left _ _
  have hWE : ∀ x, W x ≤ E := fun x => max_le hE1 (mul_le_of_le_one_right (by linarith) (Real.exp_le_one_iff.2 (by
    have : 0 ≤ g₂ * u * (dT x y₀ : ℝ) := by positivity
    linarith)))
  have hW0 : W y₀ = E := by
    show max 1 (E * Real.exp (-(g₂ * u) * (dT y₀ y₀ : ℝ))) = E
    rw [MiP.dT_self]; simp [hE1]
  have hWl : ∀ x x', W x ≤ Real.exp (g₂ * u * (dT x x' : ℝ)) * W x' := fun x x' => by
    refine max_le ?_ ?_
    · exact one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by positivity)) (hW1 x')
    · have h1 : (dT x' y₀ : ℝ) ≤ dT x x' + dT x y₀ := by
        have := MiP.dT_tri x' x y₀; rw [MiP.dT_comm x' x] at this; exact_mod_cast this
      calc E * Real.exp (-(g₂ * u) * (dT x y₀ : ℝ)) ≤ E * (Real.exp (g₂ * u * (dT x x' : ℝ)) * Real.exp (-(g₂ * u) * (dT x' y₀ : ℝ))) := by
            rw [← Real.exp_add]
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by linarith)
            have : 0 ≤ g₂ * u := by positivity
            nlinarith
        _ = Real.exp (g₂ * u * (dT x x' : ℝ)) * (E * Real.exp (-(g₂ * u) * (dT x' y₀ : ℝ))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) (Real.exp_pos _).le
  have hWf : ∀ x, R ≤ dT (prj N i x) (prj N i y₀) → W x ≤ 3 := fun x hx => by
    have h1 := TaP.dT_prj_low hi x y₀
    have h2 : (5 : ℝ) ^ (N - i) * (dT (prj N i x) (prj N i y₀) : ℝ) + 1 ≤ dT x y₀ + 5 ^ (N - i) := by exact_mod_cast h1
    have h3 : (R : ℝ) ≤ dT (prj N i x) (prj N i y₀) := by exact_mod_cast hx
    have h4 : (R : ℝ) - 1 ≤ u * (dT x y₀ : ℝ) := by
      have h5 := mul_le_mul_of_nonneg_left h2 hu.le
      have h6 : u * ((5 : ℝ) ^ (N - i) * (dT (prj N i x) (prj N i y₀) : ℝ) + 1) = (dT (prj N i x) (prj N i y₀) : ℝ) + u := by rw [mul_add, ← mul_assoc, hu5]; ring
      have h7 : u * ((dT x y₀ : ℝ) + 5 ^ (N - i)) = u * (dT x y₀ : ℝ) + 1 := by rw [mul_add, hu5]
      rw [h6, h7] at h5; linarith
    refine max_le (by norm_num) ?_
    calc E * Real.exp (-(g₂ * u) * (dT x y₀ : ℝ)) ≤ Real.exp (g₂ * R) * Real.exp (-(g₂ * u) * (dT x y₀ : ℝ)) := mul_le_mul_of_nonneg_right hE2 (Real.exp_pos _).le
      _ = Real.exp (g₂ * R - g₂ * (u * (dT x y₀ : ℝ))) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp 1 := Real.exp_le_exp.2 (by nlinarith)
      _ ≤ 3 := by have := Real.exp_one_lt_d9; linarith
  -- the product system
  set S := s.prod (oneW W hW1).swi with hSdef
  have hS : SysH N i gf S := by
    have h1 := (prodNB s (oneW W hW1).swi y₀).2.2.2.1 dT 1 1 _ _ zero_le_one zero_le_one hs (oneW_lip (hW := hW1) (γ := g₂ * u) (by positivity) hWl)
    have e : (gf - g₂) * u + g₂ * u = gf * u := by ring
    rw [one_mul, e] at h1
    exact h1
  have key : ∀ (x : Si (side M N)) (f₁ f₂ : s.Om → ℂ), s.NB x f₁ (τ * u) → s.NB x f₂ (τ * u) → (dT (prj N i x) (prj N i y₀) < R → s.NB x (fun ω => f₁ ω - f₂ ω) (κ' * u)) →
      S.NB x (fun ω => if tg ω then f₁ (fstO ω) else f₂ (fstO ω)) (7 * τ * u) := fun x f₁ f₂ h1 h2 h3 => by
    by_cases hx : dT (prj N i x) (prj N i y₀) < R
    · refine (mix_NB (hW := hW1) h2 (h3 hx)).mono ?_
      have h4 : W x * κ' ≤ τ := by
        calc W x * κ' ≤ E * κ₁ := mul_le_mul (hWE x) (le_max_left _ _) hκ (by linarith)
          _ = τ := by rw [hE]; field_simp
      nlinarith [mul_le_mul_of_nonneg_right h4 hu.le, mul_pos hτ hu]
    · refine (mix_NB (hW := hW1) h2 (h1.sub h2)).mono ?_
      have h4 := hWf x (not_lt.1 hx)
      nlinarith [mul_le_mul_of_nonneg_right h4 (mul_pos hτ hu).le]
  have hD : DBd N i S (fun ω => if tg ω then (G₁ (fstO ω)).dat i x₀ else (G₂ (fstO ω)).dat i x₀) (fun ω => if tg ω then (G₁ (fstO ω)).dat' i x₀ else (G₂ (fstO ω)).dat' i x₀)
      (fun ω => if tg ω then Qb N i (G₁ (fstO ω)).α else Qb N i (G₂ (fstO ω)).α) (7 * τ) := by
    refine ⟨fun x => ?_, fun x => ?_, fun x μ => ?_⟩
    · exact (key x _ _ (d1.ζ_le x) (d2.ζ_le x) fun h => (hd x h).1).congr fun ω => by split_ifs <;> rfl
    · exact (key x _ _ (d1.ζ'_le x) (d2.ζ'_le x) fun h => (hd x h).2.1).congr fun ω => by split_ifs <;> rfl
    · exact (key x _ _ (d1.a_le x μ) (d2.a_le x μ) fun h => (hd x h).2.2 μ).congr fun ω => by split_ifs <;> rfl
  obtain ⟨G, g1, g2, g3⟩ := ex_fam hF1 hM hi K hx0 hx (sys_mono hS hgM) (by positivity : 0 ≤ 7 * τ) hτ2 hD
  have hG0 : k.Cm * (7 * τ) ≤ k.c₀ := by
    have h1 := mul_le_mul_of_nonneg_left hτ2 (zero_le_one.trans k.Cm_le)
    have h2 := k.small.1; have h3 := k.c₀_pos; linarith
  have eT : ∀ ω : s.Om, G₁ ω = G (pairO ω fun _ => true) := fun ω =>
    uq hF1 hM hi hx0 hx (c1 ω) (g1 _) (g3 (pairO ω fun _ => true)) (TaP.fbd_pt b1 ω) (TaP.fbd_pt (MiP.FBd.mono' g2 hG0) _)
  have eF : ∀ ω : s.Om, G₂ ω = G (pairO ω fun _ => false) := fun ω =>
    uq hF1 hM hi hx0 hx (c2 ω) (g1 _) (g3 (pairO ω fun _ => false)) (TaP.fbd_pt b2 ω) (TaP.fbd_pt (MiP.FBd.mono' g2 hG0) _)
  have h1 := mix_diff (hW := hW1) (hΦ S hS G g1 g2)
  have hB : 0 ≤ B' := (hΦ S hS G g1 g2).nonneg
  refine (h1.congr fun ω => by rw [eT, eF]).mono ?_
  rw [hW0, hE, div_div_eq_mul_div, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [div_le_iff₀ hτ, add_mul, div_mul_cancel₀ _ hτ.ne']
  have : 0 ≤ τ * Real.exp (-g₂ * R) := by positivity
  exact max_le (by linarith) (by linarith)

end

section
variable [LamR]
variable {M N i : ℕ} [NeZero M] {δ Mc gM x₀ : ℝ} {k : MinC} {s : Sys (Si (side M N))}

theorem nb0 (x : Si (side M N)) {B : ℝ} (hB : 0 ≤ B) : s.NB x (fun _ => 0) B := (Sys.NB.const x 0).mono (by simpa using hB)

/-- **the comparison of two systems** that agree at the points over the ball of radius `R`. -/
theorem two (hF1 : MinF1 δ Mc gM k) (hM : 2 * k.M₁ ∣ M) (hi : i ≤ N) (K : GKer M N δ Mc) (hx0 : 0 ≤ x₀) (hx : x₀ * 5 ^ (N - i) ≤ k.c₂) {gf g₂ : ℝ} (hg : 0 < g₂) (hgf : g₂ ≤ gf) (hgM : gf ≤ gM) (hg1 : gM ≤ 1)
    (hs : SysH N i (gf - g₂) s) {τ κ' : ℝ} (hτ : 0 < τ) (hτ2 : 7 * τ ≤ k.c₂) (hκ : 0 ≤ κ') (hκ2 : κ' ≤ τ) {R : ℕ} (y₀ : Si (side M N)) {fld : Si (side M N) → Si (side M N)} (hfl : ∀ x x', dT (fld x) (fld x') ≤ dT x x')
    (hfix : ∀ x, dT (prj N i x) (prj N i y₀) ≤ R → fld x = x) {F₁ F₂ : s.Om → FF M N} (c1 : ∀ ω, CrF K i x₀ (F₁ ω)) (c2 : ∀ ω, CrF K i x₀ (F₂ ω))
    (b1 : FBd N i s F₁ k.c₀) (b2 : FBd N i (s.comap fld) F₂ k.c₀) (d1 : DBd N i s (fun ω => (F₁ ω).dat i x₀) (fun ω => (F₁ ω).dat' i x₀) (fun ω => Qb N i (F₁ ω).α) τ)
    (d2 : DBd N i (s.comap fld) (fun ω => (F₂ ω).dat i x₀) (fun ω => (F₂ ω).dat' i x₀) (fun ω => Qb N i (F₂ ω).α) τ)
    (hd : ∀ x, dT (prj N i x) (prj N i y₀) < R → s.NB x (fun ω => (F₁ ω).dat i x₀ (prj N i x) - (F₂ ω).dat i x₀ (prj N i x)) (κ' * (1 / 5 : ℝ) ^ (N - i)) ∧ s.NB x (fun ω => (F₁ ω).dat' i x₀ (prj N i x) - (F₂ ω).dat' i x₀ (prj N i x)) (κ' * (1 / 5 : ℝ) ^ (N - i)) ∧
      ∀ μ, s.NB x (fun ω => Qb N i (F₁ ω).α (prj N i x, μ) - Qb N i (F₂ ω).α (prj N i x, μ)) (κ' * (1 / 5 : ℝ) ^ (N - i)))
    {Φ : FF M N → ℂ} {B' : ℝ} (hΦ : ∀ s' : Sys (Si (side M N)), SysH N i gf s' → ∀ G : s'.Om → FF M N, (∀ ω, CrF K i x₀ (G ω)) → FBd N i s' G (k.Cm * (7 * τ)) → s'.NB y₀ (fun ω => Φ (G ω)) B') :
    s.NB y₀ (fun ω => Φ (F₁ ω) - Φ (F₂ ω)) (4 * B' * (κ' / τ + Real.exp (-g₂ * R))) := by
  have hu : 0 < (1 / 5 : ℝ) ^ (N - i) := by positivity
  have hτu : 0 ≤ τ * (1 / 5 : ℝ) ^ (N - i) := by positivity
  have hg0 : 0 ≤ gf - g₂ := by linarith
  have hsc : SysH N i (gf - g₂) (s.comap fld) := sys_comap hs hg0 hfl
  -- the data in the ball
  set ζ : s.Om → Sc M i := fun ω y => if dT y (prj N i y₀) < R then (F₁ ω).dat i x₀ y else 0 with hζ
  set ζ' : s.Om → Sc M i := fun ω y => if dT y (prj N i y₀) < R then (F₁ ω).dat' i x₀ y else 0 with hζ'
  set a : s.Om → Bf M i := fun ω b => if dT b.1 (prj N i y₀) < R then Qb N i (F₁ ω).α b else 0 with ha
  have D1 : DBd N i s ζ ζ' a τ := by
    refine ⟨fun x => ?_, fun x => ?_, fun x μ => ?_⟩ <;> by_cases h : dT (prj N i x) (prj N i y₀) < R
    · exact (d1.ζ_le x).congr fun ω => ite_eq_left h
    · exact (nb0 x hτu).congr fun ω => ite_eq_right h
    · exact (d1.ζ'_le x).congr fun ω => ite_eq_left h
    · exact (nb0 x hτu).congr fun ω => ite_eq_right h
    · exact (d1.a_le x μ).congr fun ω => ite_eq_left h
    · exact (nb0 x hτu).congr fun ω => ite_eq_right h
  have cm : ∀ x, dT (prj N i x) (prj N i y₀) < R → ∀ (f : s.Om → ℂ) (B : ℝ), s.NB x f B → (s.comap fld).NB x f B := fun x h f B hf => by
    show s.NB (fld x) f B
    rw [hfix x h.le]; exact hf
  have D2 : DBd N i (s.comap fld) ζ ζ' a τ := by
    refine ⟨fun x => ?_, fun x => ?_, fun x μ => ?_⟩ <;> by_cases h : dT (prj N i x) (prj N i y₀) < R
    · exact cm x h _ _ (D1.ζ_le x)
    · exact (nb0 (s := s.comap fld) x hτu).congr fun ω => ite_eq_right h
    · exact cm x h _ _ (D1.ζ'_le x)
    · exact (nb0 (s := s.comap fld) x hτu).congr fun ω => ite_eq_right h
    · exact cm x h _ _ (D1.a_le x μ)
    · exact (nb0 (s := s.comap fld) x hτu).congr fun ω => ite_eq_right h
  have hτ3 : τ ≤ k.c₂ := by linarith
  obtain ⟨G, g1, g2, g3⟩ := ex_fam hF1 hM hi K hx0 hx (sys_mono hs (by linarith : gf - g₂ ≤ gM)) hτ.le hτ3 D1
  obtain ⟨G', g1', g2', g3'⟩ := ex_fam hF1 hM hi K hx0 hx (sys_mono hsc (by linarith : gf - g₂ ≤ gM)) hτ.le hτ3 D2
  have hG0 : k.Cm * τ ≤ k.c₀ := by
    have h1 := mul_le_mul_of_nonneg_left hτ3 (zero_le_one.trans k.Cm_le)
    have h2 := k.small.1; have h3 := k.c₀_pos; linarith
  have eG : ∀ ω, G' ω = G ω := fun ω => by
    obtain ⟨e1, e2, e3⟩ := g3 ω
    obtain ⟨e1', e2', e3'⟩ := g3' ω
    exact uq hF1 hM hi hx0 hx (g1' ω) (g1 ω) ⟨e1.trans e1'.symm, e2.trans e2'.symm, e3.trans e3'.symm⟩ (TaP.fbd_pt (MiP.FBd.mono' g2' hG0) ω) (TaP.fbd_pt (MiP.FBd.mono' g2 hG0) ω)
  have eG' : G' = G := funext eG
  subst eG'
  have p1 : DBd N i s (fun ω => (G' ω).dat i x₀) (fun ω => (G' ω).dat' i x₀) (fun ω => Qb N i (G' ω).α) τ := by
    refine ⟨fun x => (D1.ζ_le x).congr fun ω => ?_, fun x => (D1.ζ'_le x).congr fun ω => ?_, fun x μ => (D1.a_le x μ).congr fun ω => ?_⟩
    · exact congrFun (g3 ω).1 _
    · exact congrFun (g3 ω).2.1 _
    · exact congrFun (g3 ω).2.2 _
  have p2 : DBd N i (s.comap fld) (fun ω => (G' ω).dat i x₀) (fun ω => (G' ω).dat' i x₀) (fun ω => Qb N i (G' ω).α) τ := by
    refine ⟨fun x => (D2.ζ_le x).congr fun ω => ?_, fun x => (D2.ζ'_le x).congr fun ω => ?_, fun x μ => (D2.a_le x μ).congr fun ω => ?_⟩
    · exact congrFun (g3 ω).1 _
    · exact congrFun (g3 ω).2.1 _
    · exact congrFun (g3 ω).2.2 _
  have near : ∀ x, dT (prj N i x) (prj N i y₀) < R → ∀ ω, (G' ω).dat i x₀ (prj N i x) = (F₁ ω).dat i x₀ (prj N i x) ∧ (G' ω).dat' i x₀ (prj N i x) = (F₁ ω).dat' i x₀ (prj N i x) ∧ ∀ μ, Qb N i (G' ω).α (prj N i x, μ) = Qb N i (F₁ ω).α (prj N i x, μ) := fun x h ω => by
    obtain ⟨e1, e2, e3⟩ := g3 ω
    exact ⟨(congrFun e1 _).trans (ite_eq_left h), (congrFun e2 _).trans (ite_eq_left h), fun μ => (congrFun e3 _).trans (ite_eq_left h)⟩
  have s1 := core hF1 hM hi K hx0 hx hg hgf hgM hg1 hs hτ hτ2 le_rfl hτ.le (R := R) y₀ c1 g1 b1 (MiP.FBd.mono' g2 hG0) d1 p1 (fun x h => by
    rw [zero_mul]
    refine ⟨(nb0 x le_rfl).congr fun ω => ?_, (nb0 x le_rfl).congr fun ω => ?_, fun μ => (nb0 x le_rfl).congr fun ω => ?_⟩
    · rw [(near x h ω).1, sub_self]
    · rw [(near x h ω).2.1, sub_self]
    · rw [(near x h ω).2.2 μ, sub_self]) hΦ
  have s2 := core (s := s.comap fld) hF1 hM hi K hx0 hx hg hgf hgM hg1 hsc hτ hτ2 hκ hκ2 (R := R) y₀ g1' c2 (MiP.FBd.mono' g2' hG0) b2 p2 d2 (fun x h => by
    refine ⟨(cm x h _ _ (hd x h).1).congr fun ω => ?_, (cm x h _ _ (hd x h).2.1).congr fun ω => ?_, fun μ => (cm x h _ _ ((hd x h).2.2 μ)).congr fun ω => ?_⟩
    · rw [(near x h ω).1]
    · rw [(near x h ω).2.1]
    · rw [(near x h ω).2.2 μ]) hΦ
  have s3 : s.NB y₀ (fun ω => Φ (G' ω) - Φ (F₂ ω)) (2 * B' * (κ' / τ + Real.exp (-g₂ * R))) := by
    have h1 : s.NB (fld y₀) (fun ω => Φ (G' ω) - Φ (F₂ ω)) (2 * B' * (κ' / τ + Real.exp (-g₂ * R))) := s2
    rwa [hfix y₀ (by rw [MiP.dT_self]; omega)] at h1
  have hB : 0 ≤ B' := (hΦ s (sys_mono hs (by linarith)) G' g1 (MiP.FBd.mono' g2 (by
    have := k.Cm_le; nlinarith))).nonneg
  refine ((s1.add s3).congr fun ω => by ring).mono ?_
  have h1 : 0 ≤ κ' / τ := by positivity
  rw [zero_div]
  nlinarith [mul_nonneg hB h1]

/-! ## the data of all heights -/

/-- bounds of the data and the averages at the height of the bounds and above. -/
theorem dat_bd (hδ : 0 < δ) (hMc : 1 ≤ Mc) (hg : 0 < gM) (hg1 : gM ≤ 1) (k : MinC) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (M N i : ℕ) [NeZero M], i ≤ N → ∀ (K : GKer M N δ Mc) (x₀ : ℝ), 0 ≤ x₀ → x₀ * 5 ^ (N - i) ≤ k.c₂ →
    ∀ s : Sys (Si (side M N)), SysH N i gM s → ∀ (F : s.Om → FF M N) (c : ℝ), 0 ≤ c → c ≤ k.c₀ → (∀ ω, CrF K i x₀ (F ω)) → FBd N i s F c → ∀ j, i ≤ j → j ≤ N → ∀ (x : Si (side M N)) (μ : Fin 3),
      s.NB x (fun ω => (F ω).dat j x₀ (prj N j x)) (C * c * (1 / 5 : ℝ) ^ (N - i)) ∧ s.NB x (fun ω => (F ω).dat' j x₀ (prj N j x)) (C * c * (1 / 5 : ℝ) ^ (N - i)) ∧ s.NB x (fun ω => Qb N j (F ω).α (prj N j x, μ)) (C * c * (1 / 5 : ℝ) ^ (N - i)) := by
  obtain ⟨C, hC, H⟩ := minF4All δ Mc gM k hδ hMc hg hg1
  refine ⟨C, hC, fun M N i _ hi K x₀ hx0 hx s hs F c hc hc0 hcr hb j hij hj x μ => ?_⟩
  have hl : ∀ ω, Lev N i (F ω) (fun j => (F ω).dat j x₀) (fun j => (F ω).dat' j x₀) := fun ω => by
    have key : ∀ j, i ≤ j → j < N → (F ω).dat (j + 1) x₀ = zdn N j (F ω).α (F ω).ψ ((F ω).dat j x₀) ∧ (F ω).dat' (j + 1) x₀ = zdn N j (-(F ω).α) (F ω).ψ' ((F ω).dat' j x₀) := fun j h1 h2 => by
      have h3 := (datEq δ Mc M N i hi K x₀ (F ω) _ _ _ (hcr ω)).2.2 j h1 h2.le
      have h4 := datEq δ Mc M N (j + 1) h2 K x₀ (F ω) _ _ _ (minF2 δ Mc M N j h2 K x₀ (F ω) _ _ _ h3)
      exact ⟨h4.1, h4.2.1⟩
    exact ⟨fun j h1 h2 => (key j h1 h2).1, fun j h1 h2 => (key j h1 h2).2⟩
  obtain ⟨h1, h2, -, -, h3, -⟩ := H M N i hi K x₀ hx0 hx s hs F (fun ω j => (F ω).dat j x₀) (fun ω j => (F ω).dat' j x₀) c hc hc0 hcr hl hb j hij hj x μ
  exact ⟨h1, h2, h3⟩

/-- the phases of one average. -/
theorem phs_bd (hs : SysH N i gM s) (hg : 0 ≤ gM) (hg1 : gM ≤ 1) (hi : i < N) {F : s.Om → FF M N} {c : ℝ} (hc : 0 ≤ c) (hb : FBd N i s F c) (x : Si (side M N)) :
    s.NB x (fun ω => phs N i (F ω).α (prj N (i + 1) x)) (44 * c) := by
  have h0 : 0 ≤ c * (1 / 5 : ℝ) ^ (N - i) := by positivity
  have h1 : s.NB x (fun ω => MiP.twS i (Qb N (i + 1) (F ω).α) (prj N (i + 1) x)) (24 * (9 * (c * (1 / 5 : ℝ) ^ (N - i)))) := by
    refine MiP.twS_NB (by positivity) fun b hb' => ?_
    have h2 := MiP.Qb_NB hs hg hg1 (i := i + 1) (by omega) (by omega) hb.α_le 1 (x := x) (y := b.1) b.2 fun x' hx' => by
      rw [one_mul]
      refine MiP.dT_fib hi.le ?_
      rw [MiP.prj_lt hi, MiP.prj_lt hi, hx', hb']
    exact h2.mono (le_of_eq (by ring))
  refine (h1.const_mul ((5 : ℂ) ^ (N - (i + 1)))).mono ?_
  have e : ‖(5 : ℂ) ^ (N - (i + 1))‖ = 5 ^ (N - (i + 1)) := by rw [norm_pow]; norm_num
  have e2 : (5 : ℝ) ^ (N - (i + 1)) * (1 / 5 : ℝ) ^ (N - i) = 1 / 5 := by
    rw [show N - i = (N - (i + 1)) + 1 by omega, pow_succ, ← mul_assoc, ← mul_pow]; norm_num
  rw [e]
  calc (5 : ℝ) ^ (N - (i + 1)) * (24 * (9 * (c * (1 / 5 : ℝ) ^ (N - i)))) = 216 * c * ((5 : ℝ) ^ (N - (i + 1)) * (1 / 5 : ℝ) ^ (N - i)) := by ring
    _ ≤ 44 * c := by rw [e2]; linarith

end

section
variable [LamR]
variable {M N i : ℕ} [NeZero M] {δ Mc gM x₀ : ℝ} {k : MinC} {s : Sys (Si (side M N))}

theorem nexp (r : ℝ) : ‖Complex.exp (-Complex.I * r)‖ = 1 := by
  rw [show -Complex.I * (r : ℂ) = ((-r : ℝ) : ℂ) * Complex.I by push_cast; ring]; exact Complex.norm_exp_ofReal_mul_I _
theorem nexp' (r : ℝ) : ‖Complex.exp (Complex.I * r)‖ = 1 := by
  rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _

/-- **the gauge transformed family**: critical, with data that agree with those of `F₁` in the ball of radius `R`. -/
theorem gau (hF1 : MinF1 δ Mc gM k) (hM : 2 * k.M₁ ∣ M) (hi : i ≤ N) (K : GKer M N δ Mc) (hx0 : 0 ≤ x₀) (hx : x₀ * 5 ^ (N - i) ≤ k.c₂) (hne : Nonempty s.Om) {fld : Si (side M N) → Si (side M N)} (hs' : SysH N i gM (s.comap fld))
    {q : Si (side M i)} {R : ℕ} (hR : 1 ≤ R) {F₁ F₂ : s.Om → FF M N} {t κd : ℝ} (ht : 0 < t) (ht2 : 22 * t ≤ k.c₂) (hκ2 : κd ≤ t)
    (d1 : DBd N i s (fun ω => (F₁ ω).dat i x₀) (fun ω => (F₁ ω).dat' i x₀) (fun ω => Qb N i (F₁ ω).α) t)
    (d2 : DBd N i (s.comap fld) (fun ω => (F₂ ω).dat i x₀) (fun ω => (F₂ ω).dat' i x₀) (fun ω => Qb N i (F₂ ω).α) t) (lam : Si (side M i) → ℝ)
    (hd : ∀ x, dT (prj N i x) q ≤ 2 * R →
      s.NB x (fun ω => (F₂ ω).dat i x₀ (prj N i x) - Complex.exp (-Complex.I * lam (prj N i x)) * (F₁ ω).dat i x₀ (prj N i x)) (κd * (1 / 5 : ℝ) ^ (N - i)) ∧
      s.NB x (fun ω => (F₂ ω).dat' i x₀ (prj N i x) - Complex.exp (Complex.I * lam (prj N i x)) * (F₁ ω).dat' i x₀ (prj N i x)) (κd * (1 / 5 : ℝ) ^ (N - i)) ∧
      ∀ μ, dT (prj N i x + ev _ μ) q ≤ 2 * R →
        s.NB x (fun ω => Qb N i (F₂ ω).α (prj N i x, μ) - Qb N i (F₁ ω).α (prj N i x, μ) - (((1 / 5 : ℝ) ^ (N - i) * (lam (prj N i x + ev _ μ) - lam (prj N i x)) : ℝ) : ℂ)) (κd * (1 / 5 : ℝ) ^ (N - i))) :
    ∃ (F : s.Om → FF M N) (ν : Si (side M i) → ℝ), (∀ ω, CrF K i x₀ (F ω)) ∧ FBd N i (s.comap fld) F (k.Cm * (22 * t)) ∧ DBd N i (s.comap fld) (fun ω => (F ω).dat i x₀) (fun ω => (F ω).dat' i x₀) (fun ω => Qb N i (F ω).α) (22 * t) ∧
      (∀ ω, (∀ y, (F ω).dat i x₀ y = Complex.exp (-Complex.I * ν y) * (F₂ ω).dat i x₀ y ∧ (F ω).dat' i x₀ y = Complex.exp (Complex.I * ν y) * (F₂ ω).dat' i x₀ y) ∧
        ∀ b, Qb N i (F ω).α b = Qb N i (F₂ ω).α b + ((1 / 5 : ℝ) ^ (N - i) * (ν (b.1 + ev _ b.2) - ν b.1) : ℝ)) ∧
      ∀ x, dT (prj N i x) q < R → s.NB x (fun ω => (F₁ ω).dat i x₀ (prj N i x) - (F ω).dat i x₀ (prj N i x)) (κd * (1 / 5 : ℝ) ^ (N - i)) ∧ s.NB x (fun ω => (F₁ ω).dat' i x₀ (prj N i x) - (F ω).dat' i x₀ (prj N i x)) (κd * (1 / 5 : ℝ) ^ (N - i)) ∧
        ∀ μ, s.NB x (fun ω => Qb N i (F₁ ω).α (prj N i x, μ) - Qb N i (F ω).α (prj N i x, μ)) (κd * (1 / 5 : ℝ) ^ (N - i)) := by
  have hu : 0 < (1 / 5 : ℝ) ^ (N - i) := by positivity
  set u : ℝ := (1 / 5 : ℝ) ^ (N - i) with hudef
  have hlam : ∀ y μ, dT y q ≤ 2 * R → dT (y + ev _ μ) q ≤ 2 * R → |lam (y + ev _ μ) - lam y| ≤ 3 * t := fun y μ h1 h2 => by
    obtain ⟨ω⟩ := hne
    have e := MiP.prj_lft hi y
    set x := MiP.lft hi y with hxd
    have n1 := ((hd x (by rw [e]; exact h1)).2.2 μ (by rw [e]; exact h2)).norm_le ω
    have n2 := (d1.a_le x μ).norm_le ω
    have n3 : ‖Qb N i (F₂ ω).α (prj N i x, μ)‖ ≤ t * u := (d2.a_le x μ).norm_le ω
    simp only [e] at n1 n2 n3
    have n4 : ‖((u * (lam (y + ev _ μ) - lam y) : ℝ) : ℂ)‖ ≤ 3 * t * u := by
      have : ((u * (lam (y + ev _ μ) - lam y) : ℝ) : ℂ) = Qb N i (F₂ ω).α (y, μ) - Qb N i (F₁ ω).α (y, μ) - (Qb N i (F₂ ω).α (y, μ) - Qb N i (F₁ ω).α (y, μ) - ((u * (lam (y + ev _ μ) - lam y) : ℝ) : ℂ)) := by ring
      rw [this]
      refine (norm_sub_le _ _).trans ?_
      have h5 := norm_sub_le (Qb N i (F₂ ω).α (y, μ)) (Qb N i (F₁ ω).α (y, μ))
      have h6 := mul_le_mul_of_nonneg_right hκ2 hu.le
      linarith
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hu, mul_comm] at n4
    exact le_of_mul_le_mul_right n4 hu
  set ν := nu R q lam with hν
  have hνd : ∀ y μ, |ν (y + ev _ μ) - ν y| ≤ 21 * t := fun y μ => (nu_d hR (by positivity : 0 ≤ 3 * t) hlam y μ).trans (le_of_eq (by ring))
  have hD : DBd N i (s.comap fld) (fun ω y => Complex.exp (-Complex.I * ν y) * (F₂ ω).dat i x₀ y) (fun ω y => Complex.exp (Complex.I * ν y) * (F₂ ω).dat' i x₀ y)
      (fun ω b => Qb N i (F₂ ω).α b + ((u * (ν (b.1 + ev _ b.2) - ν b.1) : ℝ) : ℂ)) (22 * t) := by
    have h0 : t * u ≤ 22 * t * u := by nlinarith [mul_pos ht hu]
    refine ⟨fun x => ?_, fun x => ?_, fun x μ => ?_⟩
    · refine ((d2.ζ_le x).const_mul (Complex.exp (-Complex.I * ν (prj N i x)))).mono ?_
      rw [nexp, one_mul]; exact h0
    · refine ((d2.ζ'_le x).const_mul (Complex.exp (Complex.I * ν (prj N i x)))).mono ?_
      rw [nexp', one_mul]; exact h0
    · refine ((d2.a_le x μ).add (Sys.NB.const x ((u * (ν (prj N i x + ev _ μ) - ν (prj N i x)) : ℝ) : ℂ))).mono ?_
      rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hu]
      have := mul_le_mul_of_nonneg_left (hνd (prj N i x) μ) hu.le
      linarith
  obtain ⟨F, g1, g2, g3⟩ := ex_fam hF1 hM hi K hx0 hx hs' (by positivity : 0 ≤ 22 * t) ht2 hD
  refine ⟨F, ν, g1, g2, ⟨fun x => (hD.ζ_le x).congr fun ω => congrFun (g3 ω).1 _, fun x => (hD.ζ'_le x).congr fun ω => congrFun (g3 ω).2.1 _, fun x μ => (hD.a_le x μ).congr fun ω => congrFun (g3 ω).2.2 _⟩,
    fun ω => ⟨fun y => ⟨congrFun (g3 ω).1 y, congrFun (g3 ω).2.1 y⟩, fun b => congrFun (g3 ω).2.2 b⟩, fun x hxR => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hd x (by omega)
  have hn : ν (prj N i x) = -lam (prj N i x) := nu_in hR lam hxR.le
  refine ⟨?_, ?_, fun μ => ?_⟩
  · refine ((h1.const_mul (-Complex.exp (Complex.I * lam (prj N i x)))).congr fun ω => ?_).mono (by rw [norm_neg, nexp', one_mul])
    rw [congrFun (g3 ω).1 _, hn]
    have e : Complex.exp (Complex.I * lam (prj N i x)) * Complex.exp (-Complex.I * lam (prj N i x)) = 1 := by rw [← Complex.exp_add]; simp
    have e' : Complex.exp (-Complex.I * ((-lam (prj N i x) : ℝ) : ℂ)) = Complex.exp (Complex.I * lam (prj N i x)) := by congr 1; push_cast; ring
    rw [e']
    linear_combination (-(F₁ ω).dat i x₀ (prj N i x)) * e
  · refine ((h2.const_mul (-Complex.exp (-Complex.I * lam (prj N i x)))).congr fun ω => ?_).mono (by rw [norm_neg, nexp, one_mul])
    rw [congrFun (g3 ω).2.1 _, hn]
    have e : Complex.exp (-Complex.I * lam (prj N i x)) * Complex.exp (Complex.I * lam (prj N i x)) = 1 := by rw [← Complex.exp_add]; simp
    have e' : Complex.exp (Complex.I * ((-lam (prj N i x) : ℝ) : ℂ)) = Complex.exp (-Complex.I * lam (prj N i x)) := by congr 1; push_cast; ring
    rw [e']
    linear_combination (-(F₁ ω).dat' i x₀ (prj N i x)) * e
  · have hy : dT (prj N i x + ev _ μ) q ≤ R := by
      have h4 := MiP.dT_tri (prj N i x + ev _ μ) (prj N i x) q
      have h5 := MiP.dT_ev1 (prj N i x) μ
      rw [MiP.dT_comm (prj N i x + ev _ μ) (prj N i x)] at h4; omega
    have hn' : ν (prj N i x + ev _ μ) = -lam (prj N i x + ev _ μ) := nu_in hR lam hy
    refine (h3 μ (by omega)).neg.congr fun ω => ?_
    rw [congrFun (g3 ω).2.2 _]
    simp only [hn, hn']
    push_cast; ring

end

end

end CoP

open NewLeanP5 (dT) in
open CoP in
/-- **L2: comparison of hole-free functions at two families.** -/
theorem compar [LamR] : Compar := by
  intro δ Mc gM k hδ hMc hgM hgM1 hF1
  obtain ⟨C4, hC4, H4⟩ := dat_bd hδ hMc hgM hgM1 k
  have hCm := k.Cm_le
  have hC4' : 1 ≤ C4 ^ 2 := by nlinarith
  have hC1 : 1 ≤ C4 ^ 2 * k.Cm := by nlinarith
  refine ⟨30000 * (C4 ^ 2 * k.Cm), k.c₂, by linarith, k.c₂_pos, le_rfl, ?_⟩
  intro M N i _ hi p hpδ hpM _ hM hx0 gf g₂ cR κd hg₂ hgf hgfM hcR hC hxc hκ hκ2 s hs fld q R hfl hfix F₁ F₂ c1 c2 b1 b2 lam hd
  subst hpδ hpM
  set C : ℝ := 30000 * (C4 ^ 2 * k.Cm) with hCd
  have hu : 0 < (1 / 5 : ℝ) ^ (N - i) := by positivity
  have h44 : C4 ≤ C4 ^ 2 * k.Cm := by nlinarith
  have h45 : C4 * k.Cm ≤ C4 ^ 2 * k.Cm := by nlinarith
  have hCR0 := hcR.le
  set t : ℝ := C4 * cR with ht
  have ht0 : 0 < t := by positivity
  have htR : cR ≤ t := by nlinarith
  have hCt : 1000 * (k.Cm * t) ≤ C * cR := by
    have := mul_le_mul_of_nonneg_right h45 hCR0
    rw [hCd, ht]; nlinarith
  have hCmt : t ≤ k.Cm * t := by nlinarith
  have hcR2 : cR ≤ k.c₂ := by linarith
  have hcR0 : cR ≤ k.c₀ := hcR2.trans k.c₂_le
  have hx' : p.x₀ * 5 ^ (N - i) ≤ k.c₂ := hxc.trans hcR2
  have hg0 : 0 ≤ gf - g₂ := by linarith
  have hsc : SysH N i (gf - g₂) (s.comap fld) := sys_comap hs hg0 hfl
  have hgg : gf - g₂ ≤ gM := by linarith
  have D1 : DBd N i s (fun ω => (F₁ ω).dat i p.x₀) (fun ω => (F₁ ω).dat' i p.x₀) (fun ω => Qb N i (F₁ ω).α) t := by
    have h := H4 M N i hi p.K p.x₀ hx0 hx' s (sys_mono hs hgg) F₁ cR hCR0 hcR0 c1 b1 i le_rfl hi
    exact ⟨fun x => (h x 0).1, fun x => (h x 0).2.1, fun x μ => (h x μ).2.2⟩
  have D2 : DBd N i (s.comap fld) (fun ω => (F₂ ω).dat i p.x₀) (fun ω => (F₂ ω).dat' i p.x₀) (fun ω => Qb N i (F₂ ω).α) t := by
    have h := H4 M N i hi p.K p.x₀ hx0 hx' (s.comap fld) (sys_mono hsc hgg) F₂ cR hCR0 hcR0 c2 b2 i le_rfl hi
    exact ⟨fun x => (h x 0).1, fun x => (h x 0).2.1, fun x μ => (h x μ).2.2⟩
  have hτ : 0 < 22 * t := by positivity
  have hτ2 : 7 * (22 * t) ≤ k.c₂ := by linarith
  have hB0 : k.Cm * (22 * t) ≤ k.c₀ := by have := k.c₂_le; linarith
  have B1 : FBd N i s F₁ k.c₀ := MiP.FBd.mono' b1 hcR0
  have hfr : κd / (22 * t) ≤ κd / cR := div_le_div_of_nonneg_left hκ hcR (by linarith)
  have mono22 : ∀ {s' : Sys (Si (side M N))} {ζ ζ' : s'.Om → Sc M i} {a : s'.Om → Bf M i}, DBd N i s' ζ ζ' a t → DBd N i s' ζ ζ' a (22 * t) := fun h =>
    ⟨fun x => (h.ζ_le x).mono (by nlinarith), fun x => (h.ζ'_le x).mono (by nlinarith), fun x μ => (h.a_le x μ).mono (by nlinarith)⟩
  constructor
  · rintro cD B f hcD hcD2 hL x rfl
    have hB : 0 ≤ B := (hL.bd s (sys_mono hs (by linarith)) F₁ c1 (MiP.FBd.mono' b1 (by linarith)) x).nonneg
    have hfl0 : 0 ≤ Real.exp (-g₂ * R) + κd / cR := by positivity
    have hCB : 0 ≤ C * B * (Real.exp (-g₂ * R) + κd / cR) := by positivity
    by_cases hne : Nonempty s.Om
    swap
    · have := not_nonempty_iff.1 hne
      exact (nb0 x hCB).congr fun ω => isEmptyElim ω
    have fin : 4 * B * (κd / (22 * t) + Real.exp (-g₂ * R)) ≤ C * B * (Real.exp (-g₂ * R) + κd / cR) := by
      calc 4 * B * (κd / (22 * t) + Real.exp (-g₂ * R)) ≤ 4 * B * (Real.exp (-g₂ * R) + κd / cR) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by rw [hCd]; linarith) hB) hfl0
    have hΦ : ∀ s' : Sys (Si (side M N)), SysH N i gf s' → ∀ G : s'.Om → FF M N, (∀ ω, CrF p.K i p.x₀ (G ω)) → FBd N i s' G (k.Cm * (7 * (22 * t))) → s'.NB x (fun ω => f (prj N i x) (G ω)) B := fun s' hs' G g1 g2 =>
      hL.bd s' hs' G g1 (MiP.FBd.mono' g2 (by linarith)) x
    rcases Nat.eq_zero_or_pos R with hR | hR
    · refine (two hF1 hM hi p.K hx0 hx' hg₂ hgf hgfM hgM1 hs hτ hτ2 hκ (by linarith) (R := R) x hfl (fun x' h => hfix x' (by omega)) c1 c2 B1 (MiP.FBd.mono' b2 hcR0) (mono22 D1) (mono22 D2) (fun x' h => by omega) hΦ).mono fin
    · obtain ⟨F, ν, g1, g2, g3, g4, g5⟩ := gau hF1 hM hi p.K hx0 hx' hne (sys_mono hsc hgg) hR ht0 (by linarith) (by linarith) D1 D2 lam hd
      have h1 := two hF1 hM hi p.K hx0 hx' hg₂ hgf hgfM hgM1 hs hτ hτ2 hκ (by linarith) (R := R) x hfl (fun x' h => hfix x' (by omega)) c1 g1 B1 (MiP.FBd.mono' g2 hB0) (mono22 D1) g3 g5 hΦ
      refine (h1.congr fun ω => ?_).mono fin
      rw [hL.gauge (F₂ ω) (F ω) ν (c2 ω) (g1 ω) (TaP.fbd_pt (MiP.FBd.mono' b2 (by linarith)) ω) (TaP.fbd_pt (MiP.FBd.mono' g2 (by linarith)) ω) (g4 ω).1 (g4 ω).2]
  · rintro rfl hiN x rfl
    have hd' : ∀ x', dT (prj N i x') (prj N i x) < R → s.NB x' (fun ω => (F₁ ω).dat i p.x₀ (prj N i x') - (F₂ ω).dat i p.x₀ (prj N i x')) (κd * (1 / 5 : ℝ) ^ (N - i)) ∧ s.NB x' (fun ω => (F₁ ω).dat' i p.x₀ (prj N i x') - (F₂ ω).dat' i p.x₀ (prj N i x')) (κd * (1 / 5 : ℝ) ^ (N - i)) ∧
        ∀ μ, s.NB x' (fun ω => Qb N i (F₁ ω).α (prj N i x', μ) - Qb N i (F₂ ω).α (prj N i x', μ)) (κd * (1 / 5 : ℝ) ^ (N - i)) := fun x' h => by
      obtain ⟨h1, h2, h3⟩ := hd x' (by omega)
      refine ⟨h1.neg.congr fun ω => by simp, h2.neg.congr fun ω => by simp, fun μ => (h3 μ ?_).neg.congr fun ω => by simp⟩
      have h4 := MiP.dT_tri (prj N i x' + ev _ μ) (prj N i x') (prj N i x)
      have h5 := MiP.dT_ev1 (prj N i x') μ
      rw [MiP.dT_comm (prj N i x' + ev _ μ) (prj N i x')] at h4; omega
    have main := fun {Φ : FF M N → ℂ} {B' : ℝ} hΦ => two hF1 hM hi p.K hx0 hx' hg₂ hgf hgfM hgM1 hs hτ hτ2 hκ (by linarith) (R := R) x hfl (fun x' h => hfix x' (by omega)) c1 c2 B1 (MiP.FBd.mono' b2 hcR0) (mono22 D1) (mono22 D2) hd' (Φ := Φ) (B' := B') hΦ
    set c : ℝ := k.Cm * (7 * (22 * t)) with hc
    have hc0 : 0 ≤ c := by positivity
    have hcc : c ≤ k.c₀ := by have := k.c₂_le; linarith
    have hup : ∀ s' : Sys (Si (side M N)), SysH N i gf s' → ∀ G : s'.Om → FF M N, (∀ ω, CrF p.K i p.x₀ (G ω)) → FBd N i s' G c → ∀ μ, _ := fun s' hs' G g1 g2 μ =>
      H4 M N i hi p.K p.x₀ hx0 hx' s' (sys_mono hs' hgfM) G c hc0 hcc g1 g2 (i + 1) (by omega) (by omega) x μ
    have e0 : 0 ≤ Real.exp (-g₂ * R) := (Real.exp_pos _).le
    have hq0 : 0 ≤ κd / cR := by positivity
    have e1 : cR * (κd / cR) = κd := by field_simp
    have fin : ∀ v : ℝ, 0 ≤ v → 4 * (44 * (C4 * c) * v) * (κd / (22 * t) + Real.exp (-g₂ * R)) ≤ C * (cR * Real.exp (-g₂ * R) + κd) * v := fun v hv => by
      have e2 : 4 * (44 * (C4 * c) * v) = 27104 * (C4 ^ 2 * k.Cm) * cR * v := by rw [hc, ht]; ring
      rw [e2]
      calc 27104 * (C4 ^ 2 * k.Cm) * cR * v * (κd / (22 * t) + Real.exp (-g₂ * R)) ≤ 27104 * (C4 ^ 2 * k.Cm) * cR * v * (κd / cR + Real.exp (-g₂ * R)) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = 27104 * (C4 ^ 2 * k.Cm) * (cR * Real.exp (-g₂ * R) + cR * (κd / cR)) * v := by ring
        _ ≤ _ := by
          rw [e1]
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by rw [hCd]; linarith) (by positivity)) hv
    have hcv : C4 * c * (1 / 5 : ℝ) ^ (N - i) ≤ 44 * (C4 * c) * (1 / 5 : ℝ) ^ (N - i) := by
      have : 0 ≤ C4 * c * (1 / 5 : ℝ) ^ (N - i) := by positivity
      linarith
    refine ⟨?_, ?_, fun μ => ?_, ?_⟩
    · exact (main (Φ := fun F => F.dat (i + 1) p.x₀ (prj N (i + 1) x)) fun s' hs' G g1 g2 => (hup s' hs' G g1 g2 0).1.mono hcv).mono (fin _ hu.le)
    · exact (main (Φ := fun F => F.dat' (i + 1) p.x₀ (prj N (i + 1) x)) fun s' hs' G g1 g2 => (hup s' hs' G g1 g2 0).2.1.mono hcv).mono (fin _ hu.le)
    · exact (main (Φ := fun F => Qb N (i + 1) F.α (prj N (i + 1) x, μ)) fun s' hs' G g1 g2 => (hup s' hs' G g1 g2 μ).2.2.mono hcv).mono (fin _ hu.le)
    · refine (main (Φ := fun F => phs N i F.α (prj N (i + 1) x)) (B' := 44 * (C4 * c) * 1) fun s' hs' G g1 g2 => (phs_bd (sys_mono hs' hgfM) hgM.le hgM1 hiN hc0 g2 x).mono ?_).mono ((fin 1 zero_le_one).trans (le_of_eq (mul_one _)))
      nlinarith

end PaperLean

#print axioms PaperLean.compar
