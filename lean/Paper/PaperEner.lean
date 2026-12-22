import PaperAv

/-!
# The energy from below: Lemmas 9.1 and 9.2 of the paper, pointwise

For ONE configuration of the levels of a tower of block averages; no minimum, explicit constants that do not depend on the number of levels or on the volume.
The levels are indexed by the height `i` above the top lattice: `i = 0` is the top level (level `m` of the text), `i = m` the finest one. The links of every
level are the averages of the links of the level below, the scalar fields are arbitrary; the residuals `g` are the differences of a field and the average of the finer one.
-/

set_option autoImplicit false

open Finset
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

instance sideNeZero (n i : ℕ) [NeZero n] : NeZero (side n i) := ⟨by
  induction i with
  | zero => exact NeZero.ne n
  | succ i ih => exact Nat.mul_ne_zero (by norm_num) ih⟩

/-- a configuration of the levels `0..m` above a top lattice with `n` sites per side, and the curvature of the finest level. -/
structure Tow (n m : ℕ) where
  z : ∀ i, Si (side n i) → ℂ
  u : ∀ i, Bo (side n i) → ℂ
  F : Pl (side n m) → ℝ

/-- the sites of the height `i` under a set of sites of the top lattice. -/
def under {n : ℕ} [NeZero n] (X : Finset (Si n)) : ∀ i, Finset (Si (side n i))
  | 0 => X
  | i + 1 => univ.filter fun x : Si (5 * side n i) => bl x ∈ under X i

/-- the bonds with both ends, the plaquettes with all corners in a set. -/
def bondsIn {n : ℕ} [NeZero n] (S : Finset (Si n)) : Finset (Bo n) := univ.filter fun b => b.1 ∈ S ∧ b.1 + ev n b.2 ∈ S
def plaqsIn {n : ℕ} [NeZero n] (S : Finset (Si n)) : Finset (Pl n) :=
  univ.filter fun p => p.1 ∈ S ∧ p.1 + ev n p.2.1.1 ∈ S ∧ p.1 + ev n p.2.1.2 ∈ S ∧ p.1 + ev n p.2.1.1 + ev n p.2.1.2 ∈ S

namespace Tow

variable {n m : ℕ} [NeZero n] (c : Tow n m)

/-- the residual at the height `i`. -/
def g (i : ℕ) (y : Si (side n i)) : ℂ := c.z i y - avz (n := side n i) (c.u (i + 1)) (c.z (i + 1)) y

/-- the angle of a plaquette of the height `i`. -/
def om (i : ℕ) (p : Pl (side n i)) : ℝ := Complex.arg (plaqU (c.u i) p)

/-- kinetic energy, potential, curvature energy of the finest level and the exponents of the kernels, over a set `X` of the top lattice; `e`, `ρ` : coupling and vacuum value of the
    TOP level, so that the finest level has `e 5^(-m/2)` and `ρ 5^(-m/2)`. The potential has the coefficient `e²/8`, that is the ratio 1/8 of the couplings. The energy of the model with the ratio `lamR` is at least `lamLo` times `En` (`EwP.En_le` in `PaperEnlProof`). -/
def Kin (X : Finset (Si n)) : ℝ := 1 / 2 * ∑ b ∈ bondsIn (under X m), ‖covD (c.u m) (c.z m) b‖ ^ 2
def Pot (e ρ : ℝ) (X : Finset (Si n)) : ℝ := (e ^ 2 / 5 ^ m) / 8 * ∑ x ∈ under X m, (‖c.z m x‖ ^ 2 - ρ ^ 2 / 5 ^ m) ^ 2
def Cur (X : Finset (Si n)) : ℝ := 1 / 2 * ∑ p ∈ plaqsIn (under X m), c.F p ^ 2
def Ker (X : Finset (Si n)) : ℝ := ∑ i ∈ range m, ∑ y ∈ under X i, ‖c.g i y‖ ^ 2
def En (e ρ : ℝ) (X : Finset (Si n)) : ℝ := c.Kin X + c.Pot e ρ X + c.Cur X + c.Ker X

/-- the curvature of the top level. -/
def fT : ∀ {m : ℕ}, Tow n m → ℝ → Pl (side n 0) → ℝ
  | 0, c, _ => c.F
  | _ + 1, c, e => fun p => c.om 0 p / e

/-- the hypotheses: links of modulus 1, averages; on the levels strictly below the top level the plaquettes and the scaled fields are bounded by summable numbers. -/
structure OK (e ρ : ℝ) (th ph : ℕ → ℝ) (X : Finset (Si n)) : Prop where
  e_pos : 0 < e
  rho_pos : 0 < ρ
  unit : ∀ b, ‖c.u m b‖ = 1
  avg : ∀ i, i < m → c.u i = avu (n := side n i) (c.u (i + 1))
  th_nonneg : ∀ i, 0 ≤ th i
  ph_nonneg : ∀ i, 0 ≤ ph i
  small : ∀ i, 1 ≤ i → i ≤ m → ∀ p ∈ plaqsIn (under X i), |c.om i p| ≤ th i
  th_sum : ∑ i ∈ Icc 1 m, th i ≤ 1 / 100
  curv : 1 ≤ m → ∀ p ∈ plaqsIn (under X m), c.F p = c.om m p / (e / Real.sqrt 5 ^ m)
  field : ∀ i, 1 ≤ i → i ≤ m → ∀ x ∈ under X i, e / Real.sqrt 5 ^ i * ‖c.z i x‖ ≤ ph i
  ph_sum : ∑ i ∈ Icc 1 m, ph i ≤ 1 / 80

end Tow

/-- **Lemma P**: the curvature energy does not increase under averaging. -/
def EnergyP : Prop := ∀ (n m : ℕ) [NeZero n] (c : Tow n m) (e ρ : ℝ) (th ph : ℕ → ℝ) (X : Finset (Si n)), c.OK e ρ th ph X →
  ∑ p ∈ plaqsIn X, c.fT e p ^ 2 ≤ 2 * c.Cur X

/-- **Lemma B**: the kinetic energy of the top level. -/
def EnergyB : Prop := ∀ (n m : ℕ) [NeZero n] (c : Tow n m) (e ρ : ℝ) (th ph : ℕ → ℝ) (X : Finset (Si n)), c.OK e ρ th ph X →
  ∑ b ∈ bondsIn X, ‖covD (c.u 0) (c.z 0) b‖ ^ 2 ≤ 17 * c.En e ρ X

/-- **Lemma 9.1**: the energy of the sites, bonds and plaquettes of the top level at which a condition fails. -/
def EnergyOrigins : Prop := ∀ (n m : ℕ) [NeZero n] (c : Tow n m) (e ρ : ℝ) (th ph : ℕ → ℝ) (X : Finset (Si n)), c.OK e ρ th ph X →
  ∀ t : ℝ, 15 ≤ t → t ≤ 1 / (10 ^ 4 * e) → e * ρ ≤ 1 → ∀ (Sx : Finset (Si n)) (Sb : Finset (Bo n)) (Sp : Finset (Pl n)),
    Sx ⊆ X → Sb ⊆ bondsIn X → Sp ⊆ plaqsIn X →
    (∀ x ∈ Sx, if Real.sqrt e ≤ e * ρ then 9 / 10 * t ≤ e * ρ * |‖c.z 0 x‖ - ρ| else 9 / 10 * t ≤ Real.sqrt e * ‖c.z 0 x‖) →
    (∀ b ∈ Sb, 9 / 10 * t ≤ ‖covD (c.u 0) (c.z 0) b‖) → (∀ p ∈ Sp, 9 / 10 * t ≤ |c.fT e p|) →
      15 / 1000 * t ^ 2 * ((Sx.card : ℝ) + Sb.card + Sp.card) ≤ c.En e ρ X

/-- the label of a bond in unitary gauge: the angle of the covariant bond divided by `e`. -/
def bondLab {n : ℕ} (e : ℝ) (u : Bo n → ℂ) (z : Si n → ℂ) (b : Bo n) : ℝ := Complex.arg (u b * z (b.1 + ev n b.2) * (starRingEnd ℂ) (z b.1)) / e

/-- **Lemma 9.2**: the floor of the energy in the labels of the top level, and the energy of the labels larger than `P`. -/
def EnergyFloor : Prop := ∀ (n m : ℕ) [NeZero n] (c : Tow n m) (e ρ : ℝ) (th ph : ℕ → ℝ) (X : Finset (Si n)), c.OK e ρ th ph X →
  e * ρ ≤ 1 / 20 → ∀ P : ℝ, 0 < P → P ≤ e * ρ / (3 * e) →
    (e * ρ) ^ 2 / 300 * (∑ x ∈ X, (‖c.z 0 x‖ - ρ) ^ 2 +
      ∑ b ∈ (bondsIn X).filter (fun b : Bo n => c.z 0 (b.1 : Si n) ≠ 0 ∧ c.z 0 ((b.1 + ev n b.2 : Si n)) ≠ 0), min (bondLab e (c.u 0) (c.z 0) b ^ 2) (P ^ 2)) ≤ c.En e ρ X

end

end PaperLean
