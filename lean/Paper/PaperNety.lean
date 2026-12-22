import PaperPoly
import PaperTrunc

/-!
# Systems of parameters with places: networks, products, Taylor coefficients, switches

Pure calculus of the norms `NB` for the flow of Section 6.
`netp` : the length of the shortest network from a cube to the places of a set of parameters; `netWts` : the weights `∏ a i * exp(g * netp)`; `Sys.prod` : two systems together.
`NetSum` : sums over all sets of parameters converge. `TaylorNB` : the Taylor coefficients in some of the parameters of a holomorphic function with a bound in the product system have bounds in the other system.
`BoxSwitch` : a bound on all small boxes of `[0,1]^J` gives a bound for the values at the corners as a function of the switches.
-/

set_option autoImplicit false

open Finset MeasureTheory
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

variable {Q I : Type}

/-! ## networks -/

/-- the networks that join `q` to the place of every parameter in `T`, by their lengths. -/
def netS (d : Q → Q → ℕ) (pl : I → Finset Q) (q : Q) (T : Finset I) : Set ℕ :=
  {n | ∃ G : Finset (Q × Q), ∑ e ∈ G, d e.1 e.2 = n ∧ ∀ i ∈ T, ∃ z ∈ pl i, Relation.ReflTransGen (fun u v => (u, v) ∈ G ∨ (v, u) ∈ G) q z}

/-- the length of the shortest network (finite set of edges between cubes) that joins `q` to the place of every parameter in `T`. A network that passes through a place pays for its way. -/
def netp (d : Q → Q → ℕ) (pl : I → Finset Q) (q : Q) (T : Finset I) : ℕ := sInf (netS d pl q T)

variable {d : Q → Q → ℕ} {pl : I → Finset Q}

theorem netS_ne (hne : ∀ i, (pl i).Nonempty) (q : Q) (T : Finset I) : (netS d pl q T).Nonempty := by
  choose z hz using hne
  refine ⟨_, T.image fun i => (q, z i), rfl, fun i hi => ⟨z i, hz i, Relation.ReflTransGen.single (Or.inl ?_)⟩⟩
  exact Finset.mem_image_of_mem _ hi

theorem netp_spec (hne : ∀ i, (pl i).Nonempty) (q : Q) (T : Finset I) : ∃ G : Finset (Q × Q), ∑ e ∈ G, d e.1 e.2 = netp d pl q T ∧
    ∀ i ∈ T, ∃ z ∈ pl i, Relation.ReflTransGen (fun u v => (u, v) ∈ G ∨ (v, u) ∈ G) q z := Nat.sInf_mem (netS_ne (d := d) hne q T)

theorem netp_empty (q : Q) : netp d pl q ∅ = 0 :=
  Nat.sInf_eq_zero.mpr (Or.inl ⟨∅, Finset.sum_empty, fun i hi => absurd hi (Finset.notMem_empty i)⟩)

theorem netp_mono (hne : ∀ i, (pl i).Nonempty) (q : Q) {S T : Finset I} (h : S ⊆ T) : netp d pl q S ≤ netp d pl q T := by
  obtain ⟨G, h1, h2⟩ := netp_spec (d := d) hne q T
  exact Nat.sInf_le ⟨G, h1, fun i hi => h2 i (h hi)⟩

theorem reach_mono {G G' : Finset (Q × Q)} (h : G ⊆ G') {q z : Q} (hz : Relation.ReflTransGen (fun u v => (u, v) ∈ G ∨ (v, u) ∈ G) q z) :
    Relation.ReflTransGen (fun u v => (u, v) ∈ G' ∨ (v, u) ∈ G') q z := by
  induction hz with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hs ih => exact ih.tail (hs.imp (fun x => h x) fun x => h x)

theorem netp_union (hne : ∀ i, (pl i).Nonempty) (q : Q) (S T : Finset I) : netp d pl q (S ∪ T) ≤ netp d pl q S + netp d pl q T := by
  obtain ⟨G, h1, h2⟩ := netp_spec (d := d) hne q S
  obtain ⟨G', h1', h2'⟩ := netp_spec (d := d) hne q T
  have h3 : netp d pl q (S ∪ T) ≤ ∑ e ∈ G ∪ G', d e.1 e.2 := by
    refine Nat.sInf_le ⟨G ∪ G', rfl, fun i hi => ?_⟩
    rcases Finset.mem_union.mp hi with h | h
    · obtain ⟨z, hz, hr⟩ := h2 i h; exact ⟨z, hz, reach_mono Finset.subset_union_left hr⟩
    · obtain ⟨z, hz, hr⟩ := h2' i h; exact ⟨z, hz, reach_mono Finset.subset_union_right hr⟩
  have h4 := Finset.sum_union_inter (s₁ := G) (s₂ := G') (f := fun e : Q × Q => d e.1 e.2)
  omega

theorem netp_shift (hne : ∀ i, (pl i).Nonempty) (q q' : Q) (T : Finset I) : netp d pl q T ≤ d q q' + netp d pl q' T := by
  obtain ⟨G, h1, h2⟩ := netp_spec (d := d) hne q' T
  have h3 : netp d pl q T ≤ ∑ e ∈ insert (q, q') G, d e.1 e.2 := by
    refine Nat.sInf_le ⟨insert (q, q') G, rfl, fun i hi => ?_⟩
    obtain ⟨z, hz, hr⟩ := h2 i hi
    exact ⟨z, hz, Relation.ReflTransGen.head (Or.inl (Finset.mem_insert_self _ _)) (reach_mono (Finset.subset_insert _ _) hr)⟩
  have h4 : ∑ e ∈ insert (q, q') G, d e.1 e.2 ≤ d q q' + ∑ e ∈ G, d e.1 e.2 := by
    by_cases h : (q, q') ∈ G
    · rw [Finset.insert_eq_of_mem h]; exact Nat.le_add_left _ _
    · rw [Finset.sum_insert h]
  omega

/-- a network has at least the length of the distance to a place that it joins. -/
def NetLow : Prop := ∀ {Q I : Type} [Fintype Q] (d : Q → Q → ℕ) (pl : I → Finset Q), Cubes Q d → (∀ i, (pl i).Nonempty) →
  ∀ q (T : Finset I), ∀ i ∈ T, ∃ z ∈ pl i, d q z ≤ netp d pl q T

/-! ## weights and systems -/

/-- the weights of a system with the parameters `I`. -/
structure Wts (Q I : Type) where
  wt : Q → Finset I → ℝ
  wt_empty : ∀ q, wt q ∅ = 1
  one_le : ∀ q T, 1 ≤ wt q T
  wt_mono : ∀ q S T, S ⊆ T → wt q S ≤ wt q T
  wt_union : ∀ q S T, wt q (S ∪ T) ≤ wt q S * wt q T

/-- the system with these weights and the parameter values `D`. -/
def Wts.sys [Fintype I] (w : Wts Q I) (D : I → Type) : Sys Q := ⟨I, inferInstance, D, w.wt, w.wt_empty, w.one_le, w.wt_mono, w.wt_union⟩

/-- **network weights**: a number `a i ≥ 1` for every parameter, and the length of the network with the rate `g`. -/
def netWts (d : Q → Q → ℕ) (pl : I → Finset Q) (a : I → ℝ) (g : ℝ) (hne : ∀ i, (pl i).Nonempty) (ha : ∀ i, 1 ≤ a i) (hg : 0 ≤ g) : Wts Q I where
  wt := fun q T => (∏ i ∈ T, a i) * Real.exp (g * (netp d pl q T : ℝ))
  wt_empty := by intro q; rw [netp_empty]; simp
  one_le := fun q T => one_le_mul_of_one_le_of_one_le (Finset.one_le_prod₀ fun i _ => ha i) (Real.one_le_exp (mul_nonneg hg (Nat.cast_nonneg _)))
  wt_mono := by
    intro q S T h
    refine mul_le_mul ?_ (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast netp_mono hne q h) hg)) (Real.exp_pos _).le
      (Finset.prod_nonneg fun i _ => le_trans zero_le_one (ha i))
    rw [← Finset.prod_sdiff h]
    exact le_mul_of_one_le_left (Finset.prod_nonneg fun i _ => le_trans zero_le_one (ha i)) (Finset.one_le_prod₀ fun i _ => ha i)
  wt_union := by
    intro q S T
    have h1 : ∏ i ∈ S ∪ T, a i ≤ (∏ i ∈ S, a i) * ∏ i ∈ T, a i := by
      rw [← Finset.prod_union_inter]
      exact le_mul_of_one_le_right (Finset.prod_nonneg fun i _ => le_trans zero_le_one (ha i)) (Finset.one_le_prod₀ fun i _ => ha i)
    have h2 : Real.exp (g * (netp d pl q (S ∪ T) : ℝ)) ≤ Real.exp (g * (netp d pl q S : ℝ)) * Real.exp (g * (netp d pl q T : ℝ)) := by
      rw [← Real.exp_add, ← mul_add]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast netp_union hne q S T) hg)
    calc (∏ i ∈ S ∪ T, a i) * Real.exp (g * (netp d pl q (S ∪ T) : ℝ))
        ≤ ((∏ i ∈ S, a i) * ∏ i ∈ T, a i) * (Real.exp (g * (netp d pl q S : ℝ)) * Real.exp (g * (netp d pl q T : ℝ))) :=
          mul_le_mul h1 h2 (Real.exp_pos _).le (mul_nonneg (Finset.prod_nonneg fun i _ => le_trans zero_le_one (ha i)) (Finset.prod_nonneg fun i _ => le_trans zero_le_one (ha i)))
      _ = _ := by ring

/-- the norms of a network system at two cubes. -/
theorem netWts_lip [Fintype I] (a : I → ℝ) (g : ℝ) (hne : ∀ i, (pl i).Nonempty) (ha : ∀ i, 1 ≤ a i) (hg : 0 ≤ g) (D : I → Type) : ((netWts d pl a g hne ha hg).sys D).Lip d 1 g := by
  intro q q' T
  show (∏ i ∈ T, a i) * Real.exp (g * (netp d pl q T : ℝ)) ≤ 1 * Real.exp (g * (d q q' : ℝ)) * ((∏ i ∈ T, a i) * Real.exp (g * (netp d pl q' T : ℝ)))
  have h : Real.exp (g * (netp d pl q T : ℝ)) ≤ Real.exp (g * (d q q' : ℝ)) * Real.exp (g * (netp d pl q' T : ℝ)) := by
    rw [← Real.exp_add, ← mul_add]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast netp_shift hne q q' T) hg)
  calc _ ≤ (∏ i ∈ T, a i) * (Real.exp (g * (d q q' : ℝ)) * Real.exp (g * (netp d pl q' T : ℝ))) :=
        mul_le_mul_of_nonneg_left h (Finset.prod_nonneg fun i _ => le_trans zero_le_one (ha i))
    _ = _ := by ring

/-- the parameters of `T` that belong to the first, to the second factor. -/
def lft {I I' : Type} [Fintype I] (T : Finset (I ⊕ I')) : Finset I := univ.filter fun i => Sum.inl i ∈ T
def rgt {I I' : Type} [Fintype I'] (T : Finset (I ⊕ I')) : Finset I' := univ.filter fun i => Sum.inr i ∈ T

theorem lft_mono {I I' : Type} [Fintype I] {S T : Finset (I ⊕ I')} (h : S ⊆ T) : lft S ⊆ lft T := by
  intro i hi; simp only [lft, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact h hi
theorem rgt_mono {I I' : Type} [Fintype I'] {S T : Finset (I ⊕ I')} (h : S ⊆ T) : rgt S ⊆ rgt T := by
  intro i hi; simp only [rgt, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact h hi

/-- two systems together. -/
def Sys.prod (s s' : Sys Q) : Sys Q where
  I := s.I ⊕ s'.I
  fI := inferInstance
  D := Sum.elim s.D s'.D
  wt := fun q T => s.wt q (lft T) * s'.wt q (rgt T)
  wt_empty := by intro q; simp [lft, rgt, s.wt_empty, s'.wt_empty]
  one_le := fun q T => one_le_mul_of_one_le_of_one_le (s.one_le q _) (s'.one_le q _)
  wt_mono := fun q S T h => mul_le_mul (s.wt_mono q _ _ (lft_mono h)) (s'.wt_mono q _ _ (rgt_mono h)) (le_trans zero_le_one (s'.one_le q _)) (le_trans zero_le_one (s.one_le q _))
  wt_union := by
    intro q S T
    have h1 : s.wt q (lft (S ∪ T)) = s.wt q (lft S ∪ lft T) := by congr 1; ext i; simp [lft]
    have h2 : s'.wt q (rgt (S ∪ T)) = s'.wt q (rgt S ∪ rgt T) := by congr 1; ext i; simp [rgt]
    refine le_trans (le_of_eq (by convert congrArg₂ (· * ·) h1 h2)) ?_
    refine (mul_le_mul (s.wt_union q _ _) (s'.wt_union q _ _) (le_trans zero_le_one (s'.one_le q _))
      (mul_nonneg (le_trans zero_le_one (s.one_le q _)) (le_trans zero_le_one (s.one_le q _)))).trans (le_of_eq ?_)
    ring

/-- the parameters of the first, of the second factor. -/
def fstO {s s' : Sys Q} (ω : (s.prod s').Om) : s.Om := fun i => ω (Sum.inl i)
def sndO {s s' : Sys Q} (ω : (s.prod s').Om) : s'.Om := fun i => ω (Sum.inr i)

/-- the values of the parameters of both systems. -/
def pairO {s s' : Sys Q} (ω : s.Om) (ω' : s'.Om) : (s.prod s').Om := fun i => match i with
  | Sum.inl i => ω i
  | Sum.inr i => ω' i

/-- a system seen from other cubes. -/
def Sys.comap {Q' : Type} (s : Sys Q) (f : Q' → Q) : Sys Q' where
  I := s.I
  fI := s.fI
  D := s.D
  wt := fun q T => s.wt (f q) T
  wt_empty := fun q => s.wt_empty (f q)
  one_le := fun q => s.one_le (f q)
  wt_mono := fun q => s.wt_mono (f q)
  wt_union := fun q => s.wt_union (f q)

/-- functions of the parameters of one factor keep their norms in the product, and fixing the parameters of the other factor does not increase a norm; the rates of the two systems add; the mixed difference over a
    set `S` of parameters of the second factor, as a function of the first. -/
def ProdNB : Prop := ∀ {Q : Type} (s s' : Sys Q) (q : Q),
  (∀ (F : s.Om → ℂ) (B : ℝ), s.NB q F B → (s.prod s').NB q (fun ω => F (fstO ω)) B) ∧
  (∀ (F : s'.Om → ℂ) (B : ℝ), s'.NB q F B → (s.prod s').NB q (fun ω => F (sndO ω)) B) ∧
  (∀ (F : (s.prod s').Om → ℂ) (B : ℝ) (ω' : s'.Om), (s.prod s').NB q F B → s.NB q (fun ω => F (pairO ω ω')) B) ∧
  (∀ (d : Q → Q → ℕ) (A A' g g' : ℝ), 0 ≤ A → 0 ≤ A' → s.Lip d A g → s'.Lip d A' g' → (s.prod s').Lip d (A * A') (g + g')) ∧
  ∀ (F : (s.prod s').Om → ℂ) (B : ℝ), (s.prod s').NB q F B → ∀ (S : Finset s'.I) (α β : s'.Om),
    s.NB q (fun ω => ∑ S' ∈ S.powerset, (-1 : ℂ) ^ (S.card - S'.card) * F (pairO ω fun i => if i ∈ S' then β i else α i)) (2 ^ S.card * B / s'.wt q S)

/-! ## sums over sets of parameters -/

/-- **Sums over sets of parameters.** Every cube lies in at most `m` places, the places of different parameters are at distance at least `r`; if `b m K exp(-(g/4) r) ≤ 1/2`, the sum of `b^|S| exp(-g netp)`
    over the non-empty sets is at most `2 b m K`. The second part, for parameters that sit at single cubes: the sum over the starting cubes and the sets that contain a given parameter. -/
def NetSum : Prop := ∀ g : ℝ, 0 < g → ∃ K : ℝ, 1 ≤ K ∧ ∀ {Q I : Type} [Fintype Q] [Fintype I] (d : Q → Q → ℕ) (pl : I → Finset Q) (m r : ℕ) (b : ℝ), Cubes Q d → (∀ i, (pl i).Nonempty) →
  (∀ q, (univ.filter fun i => q ∈ pl i).card ≤ m) → (∀ i j, i ≠ j → ∀ z ∈ pl i, ∀ y ∈ pl j, r ≤ d z y) → 0 ≤ b → b * m * K * Real.exp (-(g / 4) * (r : ℝ)) ≤ 1 / 2 →
    (∀ q, ∑ S ∈ (univ : Finset (Finset I)).filter (fun S => S.Nonempty), b ^ S.card * Real.exp (-g * (netp d pl q S : ℝ)) ≤ 2 * (b * m * K)) ∧
    ((∀ i, ∃ z, pl i = {z}) → b * m * K ≤ 1 / 2 → ∀ i, ∑ q, ∑ S ∈ (univ : Finset (Finset I)).filter (fun S => i ∈ S), b ^ S.card * Real.exp (-g * (netp d pl q S : ℝ)) ≤ 4 * b * K)

/-! ## Taylor coefficients -/

/-- the values of a disc parameter: complex numbers of modulus at most 1. -/
abbrev Disc := {z : ℂ // ‖z‖ ≤ 1}

/-- the system of one disc for every element of `L`. -/
def Wts.discs {L : Type} [Fintype L] (w : Wts Q L) : Sys Q := w.sys fun _ => Disc

/-- the complex numbers of the discs of radius `R`. -/
def discV {L : Type} [Fintype L] {s : Sys Q} (w : Wts Q L) (R : ℝ) (ω : (s.prod w.discs).Om) : L → ℂ := fun u => (R : ℂ) * Subtype.val (show Disc from sndO ω u)

/-- **Taylor coefficients.** `F` depends on the parameters of `s`, and holomorphically on the complex numbers `y u`, `u ∈ L`, `|y u| < R`; in the product of `s` with the system of the discs of radius `R' < R`, with
    weights `w`, its norm at `q` is at most `B`. Then `F` is an absolutely convergent power series in `y`, and the coefficient of `y^α` has in `s` the norm `2^|supp α| B / (R'^|α| w (supp α))`. -/
def TaylorNB : Prop := ∀ {Q L : Type} [Fintype L] (s : Sys Q) (w : Wts Q L) (q : Q) (R R' B : ℝ), 0 < R' → R' < R →
  ∀ F : (L → ℂ) → s.Om → ℂ, (∀ ω, DifferentiableOn ℂ (fun y => F y ω) (Metric.ball 0 R)) →
    (s.prod w.discs).NB q (fun ω => F (discV w R' ω) (fstO ω)) B →
      ∃ c : (L → ℕ) → s.Om → ℂ, (∀ ω, c (fun _ => 0) ω = F 0 ω) ∧
        (∀ α, s.NB q (c α) (2 ^ (univ.filter fun u => α u ≠ 0).card * B / (R' ^ (∑ u, α u) * w.wt q (univ.filter fun u => α u ≠ 0)))) ∧
        ∀ y : L → ℂ, (∀ u, ‖y u‖ < R') → ∀ ω, HasSum (fun α : L → ℕ => c α ω * ∏ u, y u ^ α u) (F y ω)

/-- **Schwarz lemma** in the norms: the same hypotheses; for `|y u| ≤ θ R'`, `θ ≤ 1/2`, the difference `F y - F 0` has the norm `C B` with the sum over the sets of the labels at which `y` is not `0`. -/
def SchwarzNB : Prop := ∀ {Q L : Type} [Fintype L] (s : Sys Q) (w : Wts Q L) (q : Q) (R R' B : ℝ), 0 < R' → R' < R →
  ∀ F : (L → ℂ) → s.Om → ℂ, (∀ ω, DifferentiableOn ℂ (fun y => F y ω) (Metric.ball 0 R)) →
    (s.prod w.discs).NB q (fun ω => F (discV w R' ω) (fstO ω)) B →
      ∀ (θ : ℝ), 0 ≤ θ → θ ≤ 1 / 2 → ∀ y : L → ℂ, (∀ u, ‖y u‖ ≤ θ * R') → ∀ S : Finset L,
        s.NB q (fun ω => ∑ S' ∈ S.powerset, (-1 : ℂ) ^ (S.card - S'.card) * F (fun u => if u ∈ S' then y u else 0) ω) ((4 * θ) ^ S.card * B / w.wt q S)

/-! ## switches -/

/-- a small box of the cube `[0,1]^J` around the point `z`. -/
abbrev Box {J : Type} (τ : ℝ) (z : J → ℝ) (j : J) := {r : ℝ // |r - z j| ≤ τ ∧ 0 ≤ r ∧ r ≤ 1}

/-- the systems of the boxes and of the switches, and their values as real numbers. -/
def Wts.box {J : Type} [Fintype J] (w : Wts Q J) (τ : ℝ) (z : J → ℝ) : Sys Q := w.sys (Box τ z)
def Wts.swi {J : Type} [Fintype J] (w : Wts Q J) : Sys Q := w.sys fun _ => Bool
def boxV {J : Type} [Fintype J] {s : Sys Q} (w : Wts Q J) (τ : ℝ) (z : J → ℝ) (ω : (s.prod (w.box τ z)).Om) : J → ℝ := fun j => Subtype.val (show Box τ z j from sndO ω j)
def swiV {J : Type} [Fintype J] {s : Sys Q} (w : Wts Q J) (ω : (s.prod w.swi).Om) : J → Bool := fun j => (sndO ω j : Bool)

/-- **From small boxes to the corners.** A function of the parameters of `s` and of `z ∈ [0,1]^J` has, on every box of size `1/n`, the norm `B` in the product with the weights `w`. Then its values at the corners, as a function
    of the parameters of `s` and of the switches `J → Bool`, has the norm `C B` with other weights `w'`, if `∑_S (2n)^|S| w'(S)/w(S) ≤ C`. -/
def BoxSwitch : Prop := ∀ {Q J : Type} [Fintype J] (s : Sys Q) (w w' : Wts Q J) (q : Q) (n : ℕ) (B C : ℝ), 1 ≤ n → ∑ S : Finset J, (2 * (n : ℝ)) ^ S.card * w'.wt q S / w.wt q S ≤ C →
  ∀ F : (J → ℝ) → s.Om → ℂ,
    (∀ z : J → ℝ, (∀ j, 0 ≤ z j ∧ z j ≤ 1) → (s.prod (w.box (1 / (n : ℝ)) z)).NB q (fun ω => F (boxV w (1 / (n : ℝ)) z ω) (fstO ω)) B) →
      (s.prod w'.swi).NB q (fun ω => F (fun j => if swiV w' ω j then 1 else 0) (fstO ω)) (C * B)

/-- the multi-affine interpolation of numbers given at the corners. -/
def multi {J : Type} [Fintype J] (f : (J → Bool) → ℂ) (z : J → ℝ) : ℂ := ∑ K : J → Bool, ((∏ j, if K j then z j else 1 - z j : ℝ) : ℂ) * f K

/-- **Interpolation of data.** It agrees with the data at the corners, is a convex combination on `[0,1]^J`, and keeps norms: if the data have the norm `B` as a function of the switches, the interpolation has the norm `B` on every box, and
    its difference to the value at the centre of a box of size `τ` has the norm `τ B`, if the data have the norm `B` for weights that are larger by the factor `2^|S|`. -/
def Interp : Prop := ∀ {Q J : Type} [Fintype J] (s : Sys Q) (w : Wts Q J) (q : Q) (f : (J → Bool) → s.Om → ℂ) (B : ℝ),
  (∀ (K : J → Bool) ω, multi (fun K => f K ω) (fun j => if K j then 1 else 0) = f K ω) ∧
  ((s.prod w.swi).NB q (fun ω => f (swiV w ω) (fstO ω)) B → ∀ (τ : ℝ) (z : J → ℝ), 0 ≤ τ → (∀ j, 0 ≤ z j ∧ z j ≤ 1) →
    (s.prod (w.box τ z)).NB q (fun ω => multi (fun K => f K (fstO ω)) (boxV w τ z ω)) B) ∧
  ∀ w₂ : Wts Q J, (∀ S, 2 ^ S.card * w.wt q S ≤ w₂.wt q S) → (s.prod w₂.swi).NB q (fun ω => f (swiV w₂ ω) (fstO ω)) B → ∀ (τ : ℝ) (z : J → ℝ), 0 ≤ τ → (∀ j, 0 ≤ z j ∧ z j ≤ 1) →
    (s.prod (w.box τ z)).NB q (fun ω => multi (fun K => f K (fstO ω)) (boxV w τ z ω) - multi (fun K => f K (fstO ω)) z) (τ * B)

end

end PaperLean
