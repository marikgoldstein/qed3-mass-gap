import PaperIntB
import PaperRegAllG
import PaperOneG

/-!
# The sum over the families of components: `IntSum`, part C: the integrand of a family
-/

set_option autoImplicit false

open Finset MeasureTheory Matrix
open scoped BigOperators Classical ENNReal

namespace PaperLean

noncomputable section

namespace IsP

open NewLeanP5 ShipGas

section Pt

variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {K : ℝ} {n sR : ℕ} {hB : GeomB g sR}
  {σ : Finset (P.cmp n sR hB).C} (hσ : (P.cmp n sR hB).Sep σ) (x : A0Var M → ℝ) (w : ∀ c, (P.cmp n sR hB).Om c) {X : Fin 2 → (Pl (5 * side M n) → ℝ) → ℂ}

/-- the cutoffs of all labels of the structure of a family. -/
def cutA (P : RPar g) (S : Str g.p) (y : A0Var M → ℝ) : ℝ := (∏ u ∈ S.fl, (1 - chU P.Pw y u)) * ∏ u ∈ univ \ S.fl, chU P.Pw y u

omit [NeZero M] in
theorem chU_01 {M : ℕ} (Pw : ℝ) (y : A0Var M → ℝ) (u : A0Var M) : chU Pw y u = 0 ∨ chU Pw y u = 1 := by unfold chU; split_ifs <;> simp

/-- where the cutoffs are not 0 the labels are small off the failed ones. -/
theorem cutA_ne {S : Str g.p} {y : A0Var M → ℝ} (h : cutA P S y ≠ 0) {u : A0Var M} (hu : u ∉ S.fl) : |y u| ≤ P.Pw := by
  have h1 := prod_ne_zero_iff.1 (right_ne_zero_of_mul h) u (mem_sdiff.2 ⟨mem_univ _, hu⟩)
  unfold chU at h1
  by_contra h2
  exact h1 (if_neg h2)

include hσ in
/-- the reads of the region factor. -/
theorem Rgc_z [LamR] (hread : ∀ c : Str g.p, IsComp g c → ∀ (y y' : Yy (side M 0)) (w : HV n c), (∀ x, (∃ z ∈ ovR 0 c, dT x z ≤ P.s 0 + 1) → agr y y' x) → P.Rgc n c y w K X = P.Rgc n c y' w K X)
    (hs : P.s 0 + 1 ≤ g.ρw) {c : (P.cmp n sR hB).C} (hc : c ∈ σ) : P.Rgc n c.1 (conf (P.p.eh 0) P.rho (zcl c x (w c)) : Yy (side M 0)) (w c).1 K X = P.Rgc n c.1 (cfgF P n σ x w) (w c).1 K X := by
  refine hread c.1 c.2 _ _ _ fun z hz => ?_
  obtain ⟨z', hz', h1⟩ := hz
  have h2 : (z : Si M) ∈ Wc c := (SbP.mem_enl _ _ _).2 ⟨z', (FsP.mem_ovR0 c.1 z').1 hz', h1.trans hs⟩
  constructor
  · show (((P.rho + zcl c x (w c) (Sum.inl z) : ℝ) : ℂ)) = ((P.rho + labF P n σ x w (Sum.inl z) : ℝ) : ℂ)
    rw [zcl_eq hσ x w hc (u := (Sum.inl z : A0Var M)) h2]
  · intro μ
    show Circle.exp (P.p.eh 0 * zcl c x (w c) (Sum.inr (z, μ))) = Circle.exp (P.p.eh 0 * labF P n σ x w (Sum.inr (z, μ)))
    rw [zcl_eq hσ x w hc (u := (Sum.inr (z, μ) : A0Var M)) h2]

/-- the real factor of a component. -/
def phR [LamR] (P : RPar g) (n sR : ℕ) (hB : GeomB g sR) (c : (P.cmp n sR hB).C) (z : A0Var M → ℝ) : ℝ :=
  ((∏ u ∈ c.1.fl, (1 - chU P.Pw z u)) * ∏ u ∈ lab (c.1.WW g) \ c.1.fl, chU P.Pw z u) * (∏ q ∈ c.1.RN g.N g.bx g.ρf, (1 + z (Sum.inl q) / P.rho)) *
    (∏ h ∈ range g.N, ∏ q ∈ RR (g := g) {c.1} h, (P.Ch h q)⁻¹) * ∏ q ∈ RR (g := g) {c.1} 0, Real.exp (P.v0 q)

theorem Phi_eq [LamR] (c : (P.cmp n sR hB).C) (wc : (P.cmp n sR hB).Om c) : PhiF P n K P.Pw X c x wc = P.Rgc n c.1 (conf (P.p.eh 0) P.rho (zcl c x wc)) wc.1 K X * ((phR P n sR hB c (zcl c x wc) : ℝ) : ℂ) := rfl

include hσ

/-- the real factors of a family. -/
theorem prod_phR [LamR] (hN : 0 < g.N) (S : Str g.p) (hS : S.fl = σ.biUnion fun c => c.1.fl) :
    (∏ c ∈ σ, phR P n sR hB c (zcl c x (w c))) * ∏ u ∈ univ \ lab ((P.cmp n sR hB).WW σ), chU P.Pw x u =
      cutA P S (labF P n σ x w) * (∏ q ∈ σ.biUnion (fun c => c.1.RN g.N g.bx g.ρf), (1 + labF P n σ x w (Sum.inl q) / P.rho)) * (∏ h ∈ range g.N, ∏ q ∈ RR (famS P n σ) h, (P.Ch h q)⁻¹) * Real.exp (∑ q ∈ RR (famS P n σ) 0, P.v0 q) := by
  have h1 := cut_eq hσ x w P.Pw
  have h2 := den_eq hσ x w P.rho
  have h3 := inv_Ch (P := P) (n := n) (hB := hB) hσ
  have h4 := exp_v0 (P := P) (n := n) (hB := hB) hσ hN
  have h5 : cutA P S (labF P n σ x w) = (∏ u ∈ σ.biUnion (fun c => c.1.fl), (1 - chU P.Pw (labF P n σ x w) u)) * ∏ u ∈ univ \ σ.biUnion (fun c => c.1.fl), chU P.Pw (labF P n σ x w) u := by unfold cutA; rw [hS]
  rw [h5, ← h1, ← h2, ← h3, ← h4]
  unfold phR
  rw [prod_mul_distrib, prod_mul_distrib, prod_mul_distrib]
  ring

/-- the constant of the density of a structure. -/
def c00 (P : RPar g) (n : ℕ) (S : Fam g) : ℝ := Real.exp (-P.μ₀ * P.p.x₀ ^ 2 * Fintype.card (Si (5 * side M n))) * ∏ h ∈ range g.N, (P.p.eh (h + 1) / (2 * Real.pi)) ^ (248 * (univ \ RR S h).card)

theorem famS_fl : (Str.joinF (famS P n σ)).fl = σ.biUnion fun c => c.1.fl := (famUn g (P.omS n) sR hB σ hσ).2.2.2.1

/-- **the integrand of a family** at given labels and held variables. -/
theorem pt [LamR] {κ' Ck γ : ℝ} {L : Local (P.cmp n sR hB)} {E : Expo (P.cmp n sR hB)} (hE : IsExp P n γ K P.Pw κ' Ck X L E) (hN : g.N = n + 1) (he : ∀ i, 0 < P.p.eh i) (hr : 0 < P.rho)
    (hread : ∀ c : Str g.p, IsComp g c → ∀ (y y' : Yy (side M 0)) (w : HV n c), (∀ x, (∃ z ∈ ovR 0 c, dT x z ≤ P.s 0 + 1) → agr y y' x) → P.Rgc n c y w K X = P.Rgc n c y' w K X) (hs : P.s 0 + 1 ≤ g.ρw)
    (hup : ∀ c ∈ σ, ∀ i, i < g.N → ∀ q₁ ∈ HO (g := g) {c.1} i, up M (i + 1) q₁ ∈ RR (g := g) {c.1} 0) (hx : ∀ u ∈ (P.cmp n sR hB).HH σ, x u = 0) (hpos : ∀ q, 0 < 1 + labF P n σ x w (Sum.inl q) / P.rho)
    (hid : (∀ c ∈ σ, P.Rgc n c.1 (cfgF P n σ x w) (w c).1 K X ≠ 0) → cutA P (Str.joinF (famS P n σ)) (labF P n σ x w) ≠ 0 → P.IdC 0 (famS P n σ) (heldF P n σ w) (cfgF P n σ x w)) :
    E.dens σ x w = ((labD (P.p.eh 0) P.rho (labF P n σ x w) * cutA P (Str.joinF (famS P n σ)) (labF P n σ x w) * c00 P n (famS P n σ) : ℝ) : ℂ) *
      ((∏ c ∈ σ, P.Rgc n c.1 (cfgF P n σ x w) (w c).1 K X) * ((P.GG (famS P n σ) (heldF P n σ w) g.N 0 (cfgF P n σ x w) : ℝ) : ℂ)) := by
  have hN0 : 0 < g.N := by omega
  have e1 : ∏ c ∈ σ, E.Phi c x (w c) = (∏ c ∈ σ, P.Rgc n c.1 (cfgF P n σ x w) (w c).1 K X) * ((∏ c ∈ σ, phR P n sR hB c (zcl c x (w c)) : ℝ) : ℂ) := by
    rw [hE.Phi, Complex.ofReal_prod, ← prod_mul_distrib]
    refine prod_congr rfl fun c hc => ?_
    rw [Phi_eq, Rgc_z hσ x w hread hs hc]
  have e2 : ∏ u ∈ univ \ lab ((P.cmp n sR hB).WW σ), E.chi x u = ∏ u ∈ univ \ lab ((P.cmp n sR hB).WW σ), chU P.Pw x u := by
    unfold Expo.chi chU
    rw [hE.Pw_eq]
  have e3 := prod_phR (P := P) (n := n) (hB := hB) hσ x w hN0 (Str.joinF (famS P n σ)) (famS_fl hσ)
  have e4 : E.dens σ x w = (∏ c ∈ σ, P.Rgc n c.1 (cfgF P n σ x w) (w c).1 K X) * (((((∏ c ∈ σ, phR P n sR hB c (zcl c x (w c))) * ∏ u ∈ univ \ lab ((P.cmp n sR hB).WW σ), chU P.Pw x u) * Real.exp (-E.act σ x w) : ℝ)) : ℂ) := by
    unfold Expo.dens
    rw [e1, e2]
    push_cast
    ring
  rw [e4, e3]
  by_cases hR : ∏ c ∈ σ, P.Rgc n c.1 (cfgF P n σ x w) (w c).1 K X = 0
  · rw [hR]; ring
  by_cases hc : cutA P (Str.joinF (famS P n σ)) (labF P n σ x w) = 0
  · rw [hc]; push_cast; ring
  obtain ⟨hG, _⟩ := hid (fun c hc => prod_ne_zero_iff.1 hR c hc) hc
  rw [Nat.sub_zero, ← range_eq_Ico] at hG
  rw [act_eq hσ x w hE hup hx, hG]
  -- names for the numbers
  set A := ∑ q ∈ univ \ RR (famS P n σ) 0, ((P.Fh 0).mS (famS P n σ) (cfgF P n σ x w) (heldF P n σ w) q + (P.Fh 0).WS (famS P n σ) (cfgF P n σ x w) (heldF P n σ w) q) with hA
  set TT := ∑ i ∈ range g.N, ∑ q₁ ∈ HO (famS P n σ) i \ RR (famS P n σ) (i + 1), (P.Fh 0).tS (famS P n σ) (cfgF P n σ x w) (heldF P n σ w) i q₁ with hTT
  set V2 := ∑ q ∈ univ \ RR (famS P n σ) 0, P.v0 q with hV2
  set V1 := ∑ q ∈ RR (famS P n σ) 0, P.v0 q with hV1
  set D1 := ∏ q ∈ σ.biUnion (fun c => c.1.RN g.N g.bx g.ρf), (1 + labF P n σ x w (Sum.inl q) / P.rho) with hD1
  set Lg := ∑ q ∈ univ \ σ.biUnion (fun c => c.1.RN g.N g.bx g.ρf), Real.log (1 + x (Sum.inl q) / P.rho) with hLg
  have k1 : Real.exp Lg = ∏ q ∈ univ \ σ.biUnion (fun c => c.1.RN g.N g.bx g.ρf), (1 + labF P n σ x w (Sum.inl q) / P.rho) := by
    rw [hLg, Real.exp_sum]
    refine prod_congr rfl fun q hq => ?_
    have h1 : labF P n σ x w (Sum.inl q) = x (Sum.inl q) := labF_out x w fun h => (mem_sdiff.1 hq).2 (by
      obtain ⟨c, hc, h2⟩ := (mem_HH _).1 h
      exact mem_biUnion.2 ⟨c, hc, h2⟩)
    rw [← h1, Real.exp_log (hpos q)]
  have k2 : labD (P.p.eh 0) P.rho (labF P n σ x w) = J0 (P.p.eh 0) P.rho ^ Fintype.card (Cube M) * (D1 * Real.exp Lg) := by
    rw [k1, hD1, mul_comm (∏ q ∈ σ.biUnion _, _), prod_sdiff (subset_univ _)]
    unfold labD
    rw [prod_mul_distrib, prod_const, card_univ]
  have k3 : (∏ h ∈ range g.N, ∏ q, P.Ch h q) * (∏ h ∈ range g.N, ∏ q ∈ RR (famS P n σ) h, (P.Ch h q)⁻¹) = ∏ h ∈ range g.N, ∏ q ∈ univ \ RR (famS P n σ) h, P.Ch h q := by
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun h _ => ?_
    rw [← prod_sdiff (subset_univ (RR (famS P n σ) h)), mul_assoc, ← prod_mul_distrib, prod_eq_one (s := RR (famS P n σ) h) fun q _ => mul_inv_cancel₀ (Ch_pos (P := P) he h q).ne', mul_one]
  have k4 : ∑ q, P.v0 q = V2 + V1 := (sum_sdiff (subset_univ (RR (famS P n σ) 0))).symm
  have k5 := q0_exp P he hr
  have k6 := cst_Ch hσ P (famS P n σ)
  have k7 : Real.exp (-(P.q0F + A - V2 - Lg + TT)) = Real.exp (-P.q0F) * Real.exp (-A - TT) * Real.exp V2 * Real.exp Lg := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have k8 : Real.exp (-(V2 + V1)) * Real.exp V2 * Real.exp V1 = 1 := by
    rw [← Real.exp_add, ← Real.exp_add]; rw [show -(V2 + V1) + V2 + V1 = 0 by ring, Real.exp_zero]
  have hcard : Fintype.card (Si (side M g.N)) = Fintype.card (Si (5 * side M n)) := by rw [hN]; rfl
  have key : cutA P (Str.joinF (famS P n σ)) (labF P n σ x w) * D1 * (∏ h ∈ range g.N, ∏ q ∈ RR (famS P n σ) h, (P.Ch h q)⁻¹) * Real.exp V1 * Real.exp (-(P.q0F + A - V2 - Lg + TT)) =
      labD (P.p.eh 0) P.rho (labF P n σ x w) * cutA P (Str.joinF (famS P n σ)) (labF P n σ x w) * c00 P n (famS P n σ) * (P.Cst (famS P n σ) g.N 0 * Real.exp (-A - TT)) := by
    rw [k7, k5, k4, k2, hcard]
    unfold c00
    calc _ = cutA P (Str.joinF (famS P n σ)) (labF P n σ x w) * J0 (P.p.eh 0) P.rho ^ Fintype.card (Cube M) * (D1 * Real.exp Lg) * Real.exp (-P.μ₀ * P.p.x₀ ^ 2 * Fintype.card (Si (5 * side M n))) *
          ((∏ h ∈ range g.N, ∏ q, P.Ch h q) * (∏ h ∈ range g.N, ∏ q ∈ RR (famS P n σ) h, (P.Ch h q)⁻¹)) * (Real.exp (-(V2 + V1)) * Real.exp V2 * Real.exp V1) * Real.exp (-A - TT) := by ring
      _ = _ := by rw [k8, k3, ← k6]; ring
  rw [key]
  push_cast
  ring

end Pt

end IsP

end

end PaperLean
