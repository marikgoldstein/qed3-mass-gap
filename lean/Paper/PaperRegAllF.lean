import PaperIndF

/-!
# The induction over the heights (assembly)

`RPre.and` : two lemmas of the common form hold together. `regAll` : the induction statement at all heights from its four steps.
-/

set_option autoImplicit false

open Finset MeasureTheory
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

theorem RPar.Good.mono [LamR] {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {A : RBase} {K cR η η' : ℝ} (h : P.Good A K cR η) (h0 : 0 < η) (hη : η ≤ η') : P.Good A K cR η' :=
  { h with
    x_le := h.x_le.trans hη
    L_large := fun i hi => (one_div_le_one_div_of_le h0 hη).trans (h.L_large i hi)
    small := fun i hi => (h.small i hi).trans hη }

/-- two lemmas of the common form hold together (the class constants and `Cd` are those of the first). -/
theorem RLem.and [LamR] {C₁ C₂ : ∀ (_A : RBase) (_K _cR : ℝ) {M κ : ℕ} [NeZero M] {g : Geom M κ} (_P : RPar g), Prop} (h₁ : RLem C₁) (h₂ : RLem C₂) :
    RLem fun A K cR => fun {_ _} _ {_} P => C₁ A K cR P ∧ C₂ A K cR P := by
  intro δ Mc gM k hδ hMc h0 h1 F1 F3 hol
  obtain ⟨cH, CH, ν₀, a1, a2, a3, a4, γ₁, hγ₁, H₁⟩ := h₁ δ Mc gM k hδ hMc h0 h1 F1 F3 hol
  obtain ⟨_, _, _, _, _, _, _, γ₂, hγ₂, H₂⟩ := h₂ δ Mc gM k hδ hMc h0 h1 F1 F3 hol
  refine ⟨cH, CH, ν₀, a1, a2, a3, a4, min γ₁ γ₂, lt_min hγ₁ hγ₂, fun A hA e1 e2 e3 e4 hγ κ₁ ε hκ hε => ?_⟩
  obtain ⟨Cd, K₁, b1, b2, H₁⟩ := H₁ A hA e1 e2 e3 e4 (hγ.trans (min_le_left _ _)) κ₁ ε hκ hε
  obtain ⟨_, K₂, _, b3, H₂⟩ := H₂ A hA e1 e2 e3 e4 (hγ.trans (min_le_right _ _)) κ₁ ε hκ hε
  refine ⟨Cd, max K₁ K₂, b1, b2.trans (le_max_left _ _), fun K hK => ?_⟩
  obtain ⟨c₁, d1, H₁⟩ := H₁ K ((le_max_left _ _).trans hK)
  obtain ⟨c₂, d2, H₂⟩ := H₂ K ((le_max_right _ _).trans hK)
  refine ⟨min c₁ c₂, lt_min d1 d2, fun cR hc hc' => ?_⟩
  obtain ⟨η₁, f1, H₁⟩ := H₁ cR hc (hc'.trans (min_le_left _ _))
  obtain ⟨η₂, f2, H₂⟩ := H₂ cR hc (hc'.trans (min_le_right _ _))
  refine ⟨min η₁ η₂, lt_min f1 f2, fun M κ _ g P hP => ⟨H₁ M κ g P (hP.mono (lt_min f1 f2) (min_le_left _ _)), H₂ M κ g P (hP.mono (lt_min f1 f2) (min_le_right _ _))⟩⟩

theorem RLem.imp [LamR] {C₁ C₂ : ∀ (_A : RBase) (_K _cR : ℝ) {M κ : ℕ} [NeZero M] {g : Geom M κ} (_P : RPar g), Prop} (h₁ : RLem C₁)
    (h : ∀ (A : RBase) (K cR : ℝ) (M κ : ℕ) [NeZero M] (g : Geom M κ) (P : RPar g), C₁ A K cR P → C₂ A K cR P) : RLem C₂ := by
  intro δ Mc gM k hδ hMc h0 h1 F1 F3 hol
  obtain ⟨cH, CH, ν₀, a1, a2, a3, a4, γ₁, hγ₁, H₁⟩ := h₁ δ Mc gM k hδ hMc h0 h1 F1 F3 hol
  refine ⟨cH, CH, ν₀, a1, a2, a3, a4, γ₁, hγ₁, fun A hA e1 e2 e3 e4 hγ κ₁ ε hκ hε => ?_⟩
  obtain ⟨Cd, K₁, b1, b2, H₁⟩ := H₁ A hA e1 e2 e3 e4 hγ κ₁ ε hκ hε
  refine ⟨Cd, K₁, b1, b2, fun K hK => ?_⟩
  obtain ⟨c₁, d1, H₁⟩ := H₁ K hK
  refine ⟨c₁, d1, fun cR hc hc' => ?_⟩
  obtain ⟨η₁, f1, H₁⟩ := H₁ cR hc hc'
  exact ⟨η₁, f1, fun M κ _ g P hP => h A K cR M κ g P (H₁ M κ g P hP)⟩

/-- **the induction.** -/
theorem regAll [LamR] (h0 : StepC0) (h1 : StepC1) (h3 : StepC3) (hN : RegTop) : RegAll := by
  refine (((RLem.and h0 h1).and h3).and hN).imp fun A K cR M κ _ g P H => ?_
  obtain ⟨⟨⟨H0, H1⟩, H3⟩, HN⟩ := H
  have key : ∀ n h, h + n = g.N → ∀ j, h ≤ j → j ≤ g.N → P.RegInd A K cR j := by
    intro n
    induction n with
    | zero => intro h hh j h1 h2; have : j = g.N := by omega
              rw [this]; exact HN
    | succ n ih =>
      intro h hh j h1 h2
      have hall := ih (h + 1) (by omega)
      rcases Nat.lt_or_ge h j with hj | hj
      · exact hall j hj h2
      · have e : j = h := by omega
        subst e
        have hlt : j < g.N := by omega
        exact ⟨H0 j hlt (hall (j + 1) le_rfl hlt), H1 j hlt (hall (j + 1) le_rfl hlt), (H3 j hlt fun i hi hi' => hall i hi hi').1, (H3 j hlt fun i hi hi' => hall i hi hi').2⟩
  exact fun h hh => key (g.N - h) h (by omega) h le_rfl hh

end

end PaperLean

#print axioms PaperLean.regAll
