import ShipBase.B2
import NewLean.Phase2_v3_p435_ag
import RecB.GenP1663.BprimeT

set_option autoImplicit false

noncomputable section

open MeasureTheory Finset

open scoped Classical

namespace RecB.GenPK80.GTiIface

section Metric

variable {V : Type} [Fintype V] [DecidableEq V]

def setDist (d : V → V → ℕ) (A B : Finset V) : ℕ :=
  if h : (A ×ˢ B).Nonempty then (A ×ˢ B).inf' h (fun p => d p.1 p.2) else 0

end Metric

section Torus

variable {M : ℕ} [NeZero M]

def cubeDist1 (x y : NewLeanP5.Cube M) : ℕ := ∑ k : Fin 3, min ((x k - y k).val) ((y k - x k).val)

def dVar (u v : NewLeanP5.A0Var M) : ℕ := cubeDist1 (NewLeanP5.own u) (NewLeanP5.own v)

end Torus

structure Params where

  ν : ℝ

  K : ℝ

  M₁ : ℝ

  Rp : ℝ

  p : ℝ

  η₁ : ℝ

  GΓ : ℝ

  cρ : ℝ

  Lab : ℝ

  δF : ℝ

  NVar : ℕ

namespace Params

variable (P : Params)

def Kp : ℝ := P.K * Real.exp (3 * P.ν)

def Smu (μ : ℝ) : ℝ := ∑' x : Fin 3 → ℤ, Real.exp (-μ * ∑ k, |((x k : ℤ) : ℝ)|)

def a : ℝ := (4 * (4 * P.Rp + 1) ^ 3)⁻¹

def κbar : ℝ := Real.sqrt (P.a / 2)

def θ₀ : ℝ := P.κbar / (P.M₁ * P.Kp * P.NVar * Smu (P.ν / 2))

def D₀ : ℕ := ⌈2 * Real.log (1 / P.θ₀) / P.ν⌉₊ + 1

def VD₀ : ℝ := P.NVar * (2 * (P.D₀ : ℝ) + 1) ^ 3

def G : ℝ := P.θ₀⁻¹ * P.NVar * Smu (P.ν / 4)

def ε₂ : ℝ := P.a / (8 * (P.VD₀ + P.G))

def εY : ℝ := 10 * Real.exp (-(24 / 100) * P.p ^ 2)

def ct : ℝ := 2187

def sc : ℝ := 540

def C : ℝ := 4 * Real.exp (P.ν / 2 * ((P.D₀ : ℝ) + 1)) / P.ε₂

def η3 : ℝ := P.η₁ * Real.exp (P.ν / 2 * P.δF + P.ν / 2 * ((P.D₀ : ℝ) + 1))

def ε3 : ℝ := P.εY * Real.exp (P.ν / 2 * ((P.D₀ : ℝ) + 1))

def g2 : ℝ := P.GΓ - P.cρ - Real.log P.Lab - sc * P.a - P.ν / 2 * (ct + (P.D₀ : ℝ) + 1)

end Params

structure GasFrame (V : Type) [Fintype V] [DecidableEq V] (n : ℕ) where
  d : V → V → ℕ
  d_symm : ∀ u v, d u v = d v u
  d_self : ∀ u, d u u = 0
  Fac : Type
  facFin : Fintype Fac
  facDec : DecidableEq Fac
  Core : Type
  coreFin : Fintype Core
  coreDec : DecidableEq Core
  Vr : Fin n → Finset V
  fsupp : Fac → Finset V
  U : Finset V
  S : Core → Finset V
  cellObj : Core → Finset V
  cell_sub : ∀ Y, cellObj Y ⊆ S Y
  keep : Core → Finset V
  keep_sub : ∀ Y, keep Y ⊆ S Y \ cellObj Y
  Om : Core → ℕ
  Ffun : Fin n → (V → ℝ) → ℂ
  facF : Fac → (V → ℝ) → ℂ
  Yfun : V → (V → ℝ) → ℂ
  aCore : Core → (V → ℝ) → ℂ
  mom : Finset Core → ((V → ℝ) → ℂ) → ℂ

attribute [instance] GasFrame.facFin GasFrame.facDec GasFrame.coreFin GasFrame.coreDec

namespace GasFrame

variable {V : Type} [Fintype V] [DecidableEq V] {n : ℕ} (Fr : GasFrame V n)

abbrev Piece : Type := Fin n ⊕ Fr.Fac ⊕ V ⊕ Fr.Core

def psupp : Fr.Piece → Finset V
  | Sum.inl i => Fr.Vr i
  | Sum.inr (Sum.inl F) => Fr.fsupp F
  | Sum.inr (Sum.inr (Sum.inl u)) => {u}
  | Sum.inr (Sum.inr (Sum.inr Y)) => Fr.S Y

def pfun : Fr.Piece → (V → ℝ) → ℂ
  | Sum.inl i => Fr.Ffun i
  | Sum.inr (Sum.inl F) => fun φ => Fr.facF F φ - 1
  | Sum.inr (Sum.inr (Sum.inl u)) => fun φ => -Fr.Yfun u φ
  | Sum.inr (Sum.inr (Sum.inr Y)) => Fr.aCore Y

abbrev Config : Type := Finset (Fin n) × Finset Fr.Fac × Finset V × Finset Fr.Core

def pieces (c : Fr.Config) : Finset Fr.Piece :=
  c.1.image Sum.inl ∪ c.2.1.image (fun F => Sum.inr (Sum.inl F)) ∪
    c.2.2.1.image (fun u => Sum.inr (Sum.inr (Sum.inl u))) ∪ c.2.2.2.image (fun Y => Sum.inr (Sum.inr (Sum.inr Y)))

def Valid (c : Fr.Config) : Prop :=
  (∀ Y₁ ∈ c.2.2.2, ∀ Y₂ ∈ c.2.2.2, Y₁ ≠ Y₂ → Disjoint (Fr.S Y₁) (Fr.S Y₂)) ∧
  (∀ F ∈ c.2.1, ∀ Y ∈ c.2.2.2, Disjoint (Fr.fsupp F) (Fr.cellObj Y)) ∧
  c.2.2.1 ⊆ Fr.U ∧ Disjoint c.2.2.1 (c.2.1.biUnion Fr.fsupp ∪ c.2.2.2.biUnion Fr.S)

theorem setDist_comm (A B : Finset V) : setDist Fr.d A B = setDist Fr.d B A := by
  unfold setDist
  by_cases h : (A ×ˢ B).Nonempty
  · have h' : (B ×ˢ A).Nonempty := by
      obtain ⟨⟨x, y⟩, hxy⟩ := id h
      exact ⟨⟨y, x⟩, Finset.mem_product.2 ⟨(Finset.mem_product.1 hxy).2, (Finset.mem_product.1 hxy).1⟩⟩
    rw [dif_pos h, dif_pos h']
    apply le_antisymm
    · apply Finset.le_inf'
      intro q hq
      have hq' : (q.2, q.1) ∈ A ×ˢ B :=
        Finset.mem_product.2 ⟨(Finset.mem_product.1 hq).2, (Finset.mem_product.1 hq).1⟩
      calc (A ×ˢ B).inf' h (fun p => Fr.d p.1 p.2) ≤ Fr.d q.2 q.1 := Finset.inf'_le _ hq'
        _ = Fr.d q.1 q.2 := Fr.d_symm _ _
    · apply Finset.le_inf'
      intro q hq
      have hq' : (q.2, q.1) ∈ B ×ˢ A :=
        Finset.mem_product.2 ⟨(Finset.mem_product.1 hq).2, (Finset.mem_product.1 hq).1⟩
      calc (B ×ˢ A).inf' h' (fun p => Fr.d p.1 p.2) ≤ Fr.d q.2 q.1 := Finset.inf'_le _ hq'
        _ = Fr.d q.1 q.2 := Fr.d_symm _ _
  · have h' : ¬ (B ×ˢ A).Nonempty := by
      rintro ⟨⟨x, y⟩, hxy⟩
      exact h ⟨⟨y, x⟩, Finset.mem_product.2 ⟨(Finset.mem_product.1 hxy).2, (Finset.mem_product.1 hxy).1⟩⟩
    rw [dif_neg h, dif_neg h']

theorem setDist_self_le (A : Finset V) (D₀ : ℕ) : setDist Fr.d A A ≤ D₀ := by
  unfold setDist
  by_cases h : (A ×ˢ A).Nonempty
  · rw [dif_pos h]
    obtain ⟨p, hp⟩ := id h
    have hp1 : p.1 ∈ A := (Finset.mem_product.1 hp).1
    have h1 : (A ×ˢ A).inf' h (fun q => Fr.d q.1 q.2) ≤ Fr.d p.1 p.1 :=
      Finset.inf'_le (fun q : V × V => Fr.d q.1 q.2) (b := (p.1, p.1)) (Finset.mem_product.2 ⟨hp1, hp1⟩)
    rw [Fr.d_self] at h1
    omega
  · rw [dif_neg h]
    exact Nat.zero_le _

end GasFrame

end RecB.GenPK80.GTiIface

end
