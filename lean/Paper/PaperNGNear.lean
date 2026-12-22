import PaperNGNears
import PaperLocProof
import PaperLastA

/-!
# The comparison near the plaquette: `nearT : NearT`

`NearT` (PaperNGNears): at a cube `q` farther than `rI` from the sets `𝒲` of a family `σ` the local term of the first kind plus `v0` is the global
function `Vq` at the labels `xo` (removed labels put to 0), up to `exp(-21 l)`, `l = P.LL 0`.

* `f0T` : the facts at the height 0 (`LhP.F0`) hold with `4600 ≤ γ K`, `16 K ≤ l`, `Cp Ce ≤ l`, `Cp CW ≤ l` (the constants of `locHyp`, with `2000/γ` replaced by `4600/γ`).
* `cmp0` : the energy and the interaction of the critical configuration of the labels on the whole torus are near the hole-free functions `eLh`, `wLh`
  (third clause of `Nu.val`, with the rates `gM/2` and `γ/2`; as in the proof of `F0.hf0`, with the bounds kept).
* `near0` : the term with switches `PhA` against `Vq`: `F0.fine` without switches, `cmp0`, `crt_eq`; the second order part and the logarithm agree exactly.
* `nums`, `far0` : numbers: four errors, each at most `exp(-23 l)`; `rh 0 ≤ 4 K l ≤ rI`.
* `nearT` : the assembly.
-/

set_option autoImplicit false

open Finset Metric Matrix
open scoped BigOperators Classical
open NewLeanP5 ShipGas

namespace PaperLean

noncomputable section

namespace NearP

open AdS (Rf)

/-! ## the facts at the height 0 -/

/-- **the facts at the height 0**, with `4600 ≤ γ K` and `l` larger than `16 K`, `Cp Ce`, `Cp CW`. The proof is the one of `locHyp` up to `f0_ex`. -/
theorem f0T [LamR] : TPre fun A K cR Ct _ _ => fun {_ _} _ {g} P => 0 < g.N → ∃ Cd Cp c₁ cb cD Cc Ce cs CT T : ℝ, LhP.F0 P A K cR Cd Cp c₁ cb cD Cc Ce Ct cs CT T ∧
    4600 ≤ A.γ * K ∧ 16 * K ≤ P.LL 0 ∧ Cp * Ce ≤ P.LL 0 ∧ Cp * A.CW ≤ P.LL 0 ∧ 4 ≤ Ct := by
  refine TPre.use (regThm.and C1P.bas) startF fun A hA => ?_
  obtain ⟨B, V, m, τ₁, ρv, hBk, hBg, C⟩ := ShQ.cls A.δ A.Mc A.gM A.k hA.δ_pos hA.Mc_le hA.gM_pos hA.gM_le hA.F1 hA.F3 hA.hol
  obtain ⟨Cp, c₁, hCp, hc1, hc₁, hcm⟩ := C1P.cmpG hA.δ_pos hA.Mc_le hA.gM_pos hA.gM_le hA.F1
  have e3' : A.gM = B.gM := hBg.symm
  have e4' : A.k = B.k := hBk.symm
  obtain ⟨K₄, b4, HF1⟩ := ShQ.fls C A hA rfl rfl e3' e4'
  obtain ⟨cD₀, Cc, Ce, cR₁, η₁, x1, x2, hCe, x4, x5, x6, HX⟩ := LaP.ctx_ex A hA hA.δ_pos hA.Mc_le
  have hγ := hA.γ_pos
  have hCp0 : 0 < Cp := by linarith
  have hCm := A.k.Cm_le
  have hc0 := A.k.c₀_pos
  have hc2 := A.k.c₂_pos
  have hc1' := A.k.c₁_pos
  have hcD0 : 0 < min cD₀ B.cs := lt_min x1 C.cs0
  have hcb0 : 0 < min c₁ (min cD₀ B.cs) / Cp := div_pos (lt_min hc1 hcD0) hCp0
  have hcbC : Cp * (min c₁ (min cD₀ B.cs) / Cp) = min c₁ (min cD₀ B.cs) := by field_simp
  refine ⟨max K₄ (max 100 (4600 / A.γ)), b4.trans (le_max_left _ _), fun K hK => ?_⟩
  have k0 := (le_max_left _ _).trans hK
  have k6 : 100 ≤ K := ((le_max_left _ _).trans (le_max_right _ _)).trans hK
  have k8 : 4600 ≤ A.γ * K := by
    have := ((le_max_right _ _).trans (le_max_right _ _)).trans hK
    rw [div_le_iff₀ hγ] at this; linarith
  have k7 : 2000 ≤ A.γ * K := by linarith
  have hK0 : 0 < K := by linarith
  obtain ⟨r₄, c4, HF2⟩ := HF1 K k0
  clear HF1
  obtain ⟨ζ, z0, z1, hz⟩ := C1P.cr_ex (K := K) (S := 0) C.Cd1 C.Cc1 hCm hcb0 hcD0 (by linarith) le_rfl
  refine ⟨min r₄ (min (cR₁ / K) ζ), lt_min c4 (lt_min (by positivity) z0), fun cR h0 hcR => ?_⟩
  have hq := hz cR h0 ((hcR.trans (min_le_right _ _)).trans (min_le_right _ _))
  have y5 : cR ≤ cR₁ / K := (hcR.trans (min_le_right _ _)).trans (min_le_left _ _)
  obtain ⟨ξ, v0, v1, hv⟩ := C1P.eta_ex (K := K) (c5 := 0) (c6 := 0) (c7 := 0) (c8 := 0) hγ (by linarith) hcb0 hcD0 hCm le_rfl le_rfl le_rfl le_rfl
  -- the numbers
  generalize hcDd : min cD₀ B.cs = cD at hcD0 hcb0 hcbC hz hq hv
  generalize hcbd : min c₁ cD / Cp = cb at hcb0 hcbC hz hq hv
  have hcD1 : cD ≤ cD₀ := by rw [← hcDd]; exact min_le_left _ _
  have ht0 : 0 < min (A.k.c₂ / 2) (cD / (2 * A.k.Cm)) := lt_min (by positivity) (by positivity)
  generalize htd : min (A.k.c₂ / 2) (cD / (2 * A.k.Cm)) = t₀ at ht0
  have ht1 : t₀ ≤ A.k.c₂ / 2 := by rw [← htd]; exact min_le_left _ _
  have ht2 : A.k.Cm * t₀ ≤ cD / 2 := by
    have h3 : t₀ ≤ cD / (2 * A.k.Cm) := by rw [← htd]; exact min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h3; linarith
  obtain ⟨η, d4, d5, HF3⟩ := HF2 cR h0 (hcR.trans (min_le_left _ _)) (min (min η₁ ξ) (min (1 / 4) (min (A.k.c₀ / 5) (min t₀ (cR / (2 * A.k.Cm))))))
    (lt_min (lt_min x5 v0) (lt_min (by norm_num) (lt_min (by positivity) (lt_min ht0 (by positivity)))))
  clear HF2
  have o1 : η ≤ η₁ := d5.trans ((min_le_left _ _).trans (min_le_left _ _))
  have o2 : η ≤ ξ := d5.trans ((min_le_left _ _).trans (min_le_right _ _))
  have o3 := d5.trans (min_le_right _ _)
  have o5 : η ≤ A.k.c₀ / 5 := o3.trans ((min_le_right _ _).trans (min_le_left _ _))
  have o6 : η ≤ t₀ := o3.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have o7 : η ≤ cR / (2 * A.k.Cm) := o3.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨η, d4, fun δ₀ hδ hδ' => ⟨max 4 (2 * K + 32 * Ce * K ^ 6 / t₀ ^ 3 + 5), le_max_of_le_left (by norm_num), fun Ct hCt a b _ _ => ?_⟩⟩
  have hCt4 : 4 ≤ Ct := (le_max_left _ _).trans hCt
  have hCe0 : 0 < Ce := by linarith
  have hCt0 : 0 < Ct := by linarith
  -- one number that is larger than all that is needed
  have p1 : 0 ≤ K ^ 2 := by positivity
  have p3 : 0 ≤ 4 * K ^ 2 / t₀ := by positivity
  have p4 : 0 ≤ 2 * A.k.Cm * K ^ 2 / cR := by positivity
  have p5 : 0 ≤ Ct / A.k.c₁ := by positivity
  have p6 : 0 ≤ 2 * Ct / δ₀ := by positivity
  have p7 : 0 ≤ 2 * K ^ 2 / δ₀ := by positivity
  have p8 : 0 ≤ Cp * Ce := by positivity
  have p9 : 0 ≤ 8 * Ce * K ^ 4 / t₀ ^ 2 := by positivity
  obtain ⟨W, hW0, w1, w2, w3, w4, w5, w6, w7, w8, w9⟩ : ∃ W : ℝ, 0 < W ∧ K ^ 2 ≤ W ∧ Ct ≤ W ∧ 4 * K ^ 2 / t₀ ≤ W ∧ 2 * A.k.Cm * K ^ 2 / cR ≤ W ∧ Ct / A.k.c₁ ≤ W ∧ 2 * Ct / δ₀ ≤ W ∧ 2 * K ^ 2 / δ₀ ≤ W ∧ Cp * Ce ≤ W ∧ 8 * Ce * K ^ 4 / t₀ ^ 2 ≤ W :=
    ⟨K ^ 2 + Ct + 4 * K ^ 2 / t₀ + 2 * A.k.Cm * K ^ 2 / cR + Ct / A.k.c₁ + 2 * Ct / δ₀ + 2 * K ^ 2 / δ₀ + Cp * Ce + 8 * Ce * K ^ 4 / t₀ ^ 2, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  obtain ⟨l₁, hl₁⟩ := GoP.small_of 1 W⁻¹ (1 / 6) 4 (inv_pos.2 hW0) (by norm_num)
  refine ⟨max l₁ (max (16 * K) (max (2 * A.k.Cm * Ct) (max (Cp * Ce) (Cp * A.CW)))), fun M κ _ g P hP hx hl Hr Hs => ?_⟩
  obtain ⟨hreg, hbas⟩ := Hr
  intro hN0
  have l0 := (le_max_right _ _).trans hl
  have l1 : 16 * K ≤ P.LL 0 := (le_max_left _ _).trans l0
  have l0' := (le_max_right _ _).trans l0
  have l2 : 2 * A.k.Cm * Ct ≤ P.LL 0 := (le_max_left _ _).trans l0'
  have l3 : Cp * Ce ≤ P.LL 0 := ((le_max_left _ _).trans (le_max_right _ _)).trans l0'
  have l5 : Cp * A.CW ≤ P.LL 0 := ((le_max_right _ _).trans (le_max_right _ _)).trans l0'
  have l4 := hl₁ (P.LL 0) ((le_max_left _ _).trans hl)
  obtain ⟨ad, rg, sh, kr⟩ := hbas
  have F := HF3 M κ g P hP 0 hN0
  have X := HX K k6 cR h0 y5 η d4 o1 M κ g P hP
  obtain ⟨u1, u2, u3, -⟩ := hv η d4 o2
  obtain ⟨En, -, -⟩ := C1P.env (Cp := Cp) (c₁ := c₁) (cb := cb) (cD := cD) hA C e3' e4' hcm hCp hc₁ d4 (o2.trans v1) hP F X ad sh rg hcD0 hcD1 hcb0 (hcbC.le.trans (min_le_left _ _)) (hcbC.le.trans (min_le_right _ _)) k6 k7 hq.1 hq.2.1 hq.2.2.1 u1 u2 u3
  have hBs : LhP.Bs P A K cR Ct A.k A.gM B.cs := ⟨hN0, by rw [e3', e4']; exact F.al.G, hP.ρw_eq, hP.rh_zero.1.trans hP.rh_zero.2.symm, Hs, by unfold RPar.PL RPar.Pw; positivity⟩
  have hd' : A.k.Cm * δ₀ ≤ cR / 2 := by
    have h3 := hδ'.trans o7
    rw [le_div_iff₀ (by positivity)] at h3; linarith
  have hd'' : A.k.Cm * δ₀ ≤ cD / 2 := (mul_le_mul_of_nonneg_left (hδ'.trans o6) (by linarith)).trans ht2
  obtain ⟨T, H, -⟩ := LhP.f0_ex En hBs (hreg hN0 0 (Nat.zero_le _)) hCp hCe k6 k7 h0 hδ hx ht0 (by linarith [hδ'.trans o6]) (by rw [mul_add]; linarith) (hδ'.trans o5) hd' hCt4 ((le_max_right _ _).trans hCt) (by linarith) (by linarith) l2 hW0
    (le_trans (le_of_eq (by rw [one_mul]; congr 2; ring)) l4) w1 w2 w3 w4 w5 w6 w7 w8 w9
  exact ⟨_, _, _, _, _, _, _, _, _, _, H, k8, l1, l3, l5, hCt4⟩

/-! ## the comparison of the energy and the interaction with the hole-free functions -/

variable [LamR]
variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {A₀ : RBase} {K cR Ct : ℝ} {n sR : ℕ} {hB : GeomB g sR} {Cd Cp c₁ cb cD Cc Ce cs CT T : ℝ}

/-- energy and interaction of the critical configuration of the labels on the whole torus against the hole-free functions: the third clause of `Nu.val`, with its bounds. -/
theorem cmp0 (H : LhP.F0 P A₀ K cR Cd Cp c₁ cb cD Cc Ce Ct cs CT T) {K₁ J : Finset (P.cmp n sR hB).C} {A : Finset (Cube M)} {x : A0Var M → ℝ} {w : ∀ c, (P.cmp n sR hB).Om c}
    (hσ : (P.cmp n sR hB).Sep (K₁ ∪ J)) (hx : ∀ u, |x u| ≤ P.PL Ct) {q : Cube M} (hq : ∀ c ∈ J, q ∉ c.1.WW g) (hfar : ∀ z ∈ LhP.R0 (famS P n K₁), P.rh 0 < dT (q : Si (side M 0)) z)
    (b : ↥A → Bool) (k : ↥(famS P n J) → Bool) :
    |LhP.enR P.p (P.p.eh 0) q (LhP.xS ((P.cmp n sR hB).HH (K₁ ∪ J)) A x b) - P.eLh 0 (LhP.yS P (famS P n J) A (labF P n (K₁ ∪ J) x w) b k) q| ≤
        Cp * (Ce * (1 / 5 : ℝ) ^ (g.N - 0)) * Real.exp (-(A₀.gM / 2) * (P.rh 0 / 8 : ℕ)) / P.p.e₀ ^ 2 ∧
      |(P.p.WW P.μ₀ 0 q (LhP.Fv P.p (P.p.eh 0) fun u => ((LhP.xS ((P.cmp n sR hB).HH (K₁ ∪ J)) A x b u : ℝ) : ℂ))).re - P.wLh 0 (LhP.yS P (famS P n J) A (labF P n (K₁ ∪ J) x w) b k) q| ≤
        Cp * A₀.CW * Real.exp (-(A₀.γ / 2) * (P.rh 0 / 8 : ℕ)) := by
  have hγ := H.γ0
  have hγ1 := H.γ1
  have hR := H.Rf0 (A := A) hx ((P.cmp n sR hB).HH (K₁ ∪ J))
  have hc : ∀ b (r : Pl (side M g.N)), dT (prj g.N 0 r.1) (q : Si (side M 0)) ≤ P.rh 0 / 2 → ‖cur (LhP.F0.FF0 H ((P.cmp n sR hB).HH (K₁ ∪ J)) A x b).α r‖ ≤ P.Omg K 0 * (1 / 25 : ℝ) ^ (g.N - 0) := fun b r _ => H.cur0 hx _ b r
  have hE := (H.E.X.cE 0 (Nat.zero_le _)).loc
  have hW := (H.E.X.cW 0 (Nat.zero_le _)).loc
  have hSγ : SysH g.N 0 A₀.γ (LhP.SA H A).swi := CoP.sys_mono LhP.sA_H (by linarith)
  have v1 := H.E.N.val (Nat.zero_le _) H.E.N.ok.gM_pos le_rfl hE (H.sys A) hR hc (fun b => H.ref0 (w := w) hσ hx hq hfar b k)
  have v2 := H.E.N.val (Nat.zero_le _) hγ (by linarith) hW hSγ hR hc (fun b => H.ref0 (w := w) hσ hx hq hfar b k)
  have hp := MiP.prj_lft H.ba0.hi (q : Si (side M 0))
  constructor
  · have h1 := (v1.2.2 (A₀.gM / 2) (by linarith) (by linarith) (CoP.sys_mono LhP.sA_H (by linarith)) _ hp)
    have h2 := (C1P.nb_div H.E.N.good.e_pos h1).norm_le b
    rw [Complex.norm_real, Real.norm_eq_abs, Complex.sub_re, sub_div] at h2
    exact h2
  · have h1 := (v2.2.2 (A₀.γ / 2) (by linarith) (by linarith) (CoP.sys_mono LhP.sA_H (by linarith)) _ hp).norm_le b
    have h2 := (Complex.abs_re_le_norm _).trans h1
    rw [Complex.sub_re] at h2
    exact h2

/-! ## the term of the first kind far from the regions -/

/-- the term of the first kind plus `v0` minus `Vq` is the sum of four differences: energy and interaction of the model against `eLh`, `wLh` (`F0.fine`), these against the critical configuration (`cmp0`). -/
theorem near0 (H : LhP.F0 P A₀ K cR Cd Cp c₁ cb cD Cc Ce Ct cs CT T) {σ : Finset (P.cmp n sR hB).C} {x : A0Var M → ℝ} {w : ∀ c, (P.cmp n sR hB).Om c}
    (h : admF P n K (P.PL Ct) σ x w) (hx : ∀ u, |x u| ≤ P.PL Ct) {q : Cube M} (hfar : ∀ z ∈ LhP.R0 (famS P n σ), P.rh 0 < dT (q : Si (side M 0)) z) :
    |VaF P n q σ x w + P.v0 q - NGana.Vq P q (NGana.xo P σ x)| ≤ 2 * LhP.RPar.ep0 P A₀ K + Cp * (Ce * (1 / 5 : ℝ) ^ (g.N - 0)) * Real.exp (-(A₀.gM / 2) * (P.rh 0 / 8 : ℕ)) / P.p.e₀ ^ 2 +
      Cp * A₀.CW * Real.exp (-(A₀.γ / 2) * (P.rh 0 / 8 : ℕ)) := by
  have e0 : σ ∪ (∅ : Finset (P.cmp n sR hB).C) = σ := union_empty _
  have h' : admF P n K (P.PL Ct) (σ ∪ ∅) x w := by rw [e0]; exact h
  have hA : Disjoint (∅ : Finset (Cube M)) ((P.cmp n sR hB).WW (σ ∪ ∅)) := disjoint_empty_left _
  have hd : Disjoint σ (∅ : Finset (P.cmp n sR hB).C) := disjoint_empty_right _
  have hq : ∀ c ∈ (∅ : Finset (P.cmp n sR hB).C), q ∉ c.1.WW g := fun c hc => absurd hc (notMem_empty c)
  have hoff : ∀ u, x u = if LhP.offS (∅ : Finset (P.cmp n sR hB).C) ∅ (∅ : Finset (Cube M)) ∅ (own u) then 0 else x u := fun u => (if_neg (by
    rintro (⟨c, h1, -⟩ | ⟨h1, -⟩)
    · exact notMem_empty c h1
    · exact notMem_empty _ h1)).symm
  have e1 := LhP.VaF_sw (P := P) (n := n) (K₁ := σ) (J := ∅) (K' := ∅) (A := ∅) (A' := ∅) h'.1 hd hA (LaP.Fh_rd P (Nat.zero_le _)) (Subset.refl _) (x := x) (x' := x) (w := w) hoff (q := q) hq
  have e2 : NGana.xo P σ x = LhP.xS ((P.cmp n sR hB).HH (σ ∪ ∅)) ∅ x (LhP.bA ∅ ∅) := funext fun u => by
    have := LhP.xS_eq (P := P) (n := n) (K₁ := σ) (J := ∅) (K' := ∅) (A := ∅) (A' := ∅) h'.1 hd hA (Subset.refl _) (x := x) (x' := x) hoff u
    rw [← this, e0]
    rfl
  rw [e0] at e1
  have hp := MiP.prj_lft H.ba0.hi (q : Si (side M 0))
  obtain ⟨f1, f2, f3, f4, -⟩ := H.fine hd hA h' hx hq hfar hp
  obtain ⟨c1, c2⟩ := cmp0 H (w := w) h'.1 hx hq hfar (LhP.bA (∅ : Finset (Cube M)) ∅) (LhP.kJ (∅ : Finset (P.cmp n sR hB).C) ∅)
  let ω₀ : (sysJ 0 (LhP.SA H (∅ : Finset (Cube M))).swi (famS P n (∅ : Finset (P.cmp n sR hB).C)) (A₀.γ / 20) H.γ20).Om :=
    pairO (s := (LhP.SA H (∅ : Finset (Cube M))).swi) (s' := (regW 0 (famS P n (∅ : Finset (P.cmp n sR hB).C)) (A₀.γ / 20) H.γ20).swi) (LhP.bA (∅ : Finset (Cube M)) ∅) (LhP.kJ (∅ : Finset (P.cmp n sR hB).C) ∅)
  have g3 := f3.norm_le ω₀
  have g4 := f4.norm_le ω₀
  rw [Complex.norm_real, Real.norm_eq_abs] at g3 g4
  have g3' : |(P.Fh 0).mS (stK (famS P n σ) (famS P n ∅) (LhP.kJ (∅ : Finset (P.cmp n sR hB).C) ∅)) (LhP.yS P (famS P n ∅) ∅ (labF P n (σ ∪ ∅) x w) (LhP.bA (∅ : Finset (Cube M)) ∅) (LhP.kJ (∅ : Finset (P.cmp n sR hB).C) ∅)) (heldF P n (σ ∪ ∅) w) q -
      P.eLh 0 (LhP.yS P (famS P n ∅) ∅ (labF P n (σ ∪ ∅) x w) (LhP.bA (∅ : Finset (Cube M)) ∅) (LhP.kJ (∅ : Finset (P.cmp n sR hB).C) ∅)) q| ≤ LhP.RPar.ep0 P A₀ K := g3
  have g4' : |(P.Fh 0).WS (stK (famS P n σ) (famS P n ∅) (LhP.kJ (∅ : Finset (P.cmp n sR hB).C) ∅)) (LhP.yS P (famS P n ∅) ∅ (labF P n (σ ∪ ∅) x w) (LhP.bA (∅ : Finset (Cube M)) ∅) (LhP.kJ (∅ : Finset (P.cmp n sR hB).C) ∅)) (heldF P n (σ ∪ ∅) w) q -
      P.wLh 0 (LhP.yS P (famS P n ∅) ∅ (labF P n (σ ∪ ∅) x w) (LhP.bA (∅ : Finset (Cube M)) ∅) (LhP.kJ (∅ : Finset (P.cmp n sR hB).C) ∅)) q| ≤ LhP.RPar.ep0 P A₀ K := g4
  have e3 : P.en0 (LhP.xS ((P.cmp n sR hB).HH (σ ∪ ∅)) ∅ x (LhP.bA ∅ ∅)) q = LhP.enR P.p (P.p.eh 0) q (LhP.xS ((P.cmp n sR hB).HH (σ ∪ ∅)) ∅ x (LhP.bA ∅ ∅)) :=
    congrFun (LhP.en0_eq (P := P) H.e0 q) (LhP.xS ((P.cmp n sR hB).HH (σ ∪ ∅)) ∅ x (LhP.bA ∅ ∅))
  have e4 := LhP.crt_eq (P := P) H.e0 (LhP.xS ((P.cmp n sR hB).HH (σ ∪ ∅)) ∅ x (LhP.bA ∅ ∅))
  rw [e1, e2]
  unfold LhP.PhA NGana.Vq
  rw [if_neg f1, if_neg f2, e4]
  rw [e3]
  rw [abs_le] at g3' g4' c1 c2 ⊢
  constructor <;> linarith [g3'.1, g3'.2, g4'.1, g4'.2, c1.1, c1.2, c2.1, c2.2]

/-! ## the numbers -/

/-- the numbers of the four errors. -/
theorem nums (H : LhP.F0 P A₀ K cR Cd Cp c₁ cb cD Cc Ce Ct cs CT T) (hγK : 4600 ≤ A₀.γ * K) (h1 : Cp * Ce ≤ P.LL 0) (h2 : Cp * A₀.CW ≤ P.LL 0) :
    2 * LhP.RPar.ep0 P A₀ K + Cp * (Ce * (1 / 5 : ℝ) ^ (g.N - 0)) * Real.exp (-(A₀.gM / 2) * (P.rh 0 / 8 : ℕ)) / P.p.e₀ ^ 2 + Cp * A₀.CW * Real.exp (-(A₀.γ / 2) * (P.rh 0 / 8 : ℕ)) ≤ Real.exp (-(21 * P.LL 0)) := by
  have hG := H.E.N.good
  have hγ := H.γ0
  have hγ1 := H.γ1
  have hl := GeP.LL_ge hG (Nat.zero_le g.N)
  have hK0 : 0 ≤ K := by linarith [H.E.N.K1]
  have hr := C1P.rh_lo hG hK0 H.B.N0 (Nat.zero_le g.N)
  have hr1 := H.E.N.rh100 0 (Nat.zero_le _)
  have a1 : (P.rh 0 : ℝ) / 16 ≤ ((P.rh 0 / 8 : ℕ) : ℝ) := by
    have h2 : P.rh 0 ≤ 16 * (P.rh 0 / 8) := by omega
    have h3 : (P.rh 0 : ℝ) ≤ 16 * ((P.rh 0 / 8 : ℕ) : ℝ) := by exact_mod_cast h2
    linarith
  have he := ScP.eh_exp hG 0
  have hq := LhP.e_sq (g := g) hG.e_pos
  have hex := Real.add_one_le_exp (P.LL 0)
  generalize ((P.rh 0 / 8 : ℕ) : ℝ) = r at a1 ⊢
  generalize (P.rh 0 : ℝ) = R at a1 hr
  unfold LhP.RPar.ep0
  generalize P.LL 0 = l at *
  have a2 : 4600 * l ≤ A₀.γ * R := by
    have h3 := mul_le_mul_of_nonneg_right hγK (by linarith : 0 ≤ l)
    have h4 := mul_le_mul_of_nonneg_left hr hγ.le
    linarith
  have a3 : A₀.γ * (R / 16) ≤ A₀.γ * r := mul_le_mul_of_nonneg_left a1 hγ.le
  have hr0 : 0 ≤ r := by
    have h3 : 0 ≤ K * l := mul_nonneg hK0 (by linarith)
    linarith
  have a4 : A₀.γ * r ≤ A₀.gM * r := mul_le_mul_of_nonneg_right (by linarith) hr0
  -- the four errors
  have b1 : Real.exp (-(A₀.γ / 200) * (K * l)) ≤ Real.exp (-(23 * l)) := Real.exp_le_exp.2 (by
    have h3 := mul_le_mul_of_nonneg_right hγK (by linarith : 0 ≤ l)
    linarith)
  have hle : l ≤ Real.exp l := by linarith
  have b2 : Cp * (Ce * (1 / 5 : ℝ) ^ (g.N - 0)) * Real.exp (-(A₀.gM / 2) * r) / P.p.e₀ ^ 2 ≤ Real.exp (-(23 * l)) := by
    rw [show Cp * (Ce * (1 / 5 : ℝ) ^ (g.N - 0)) * Real.exp (-(A₀.gM / 2) * r) / P.p.e₀ ^ 2 = Cp * Ce * (((1 / 5 : ℝ) ^ (g.N - 0) / P.p.e₀ ^ 2) * Real.exp (-(A₀.gM / 2) * r)) by ring, hq, he, ← Real.exp_nat_mul, ← Real.exp_neg, ← Real.exp_add]
    refine (mul_le_mul_of_nonneg_right (h1.trans hle) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by push_cast; linarith)
  have b3 : Cp * A₀.CW * Real.exp (-(A₀.γ / 2) * r) ≤ Real.exp (-(23 * l)) := by
    refine (mul_le_mul_of_nonneg_right (h2.trans hle) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  have b4 : 4 * Real.exp (-(23 * l)) ≤ Real.exp (-(21 * l)) := by
    have h3 : Real.exp (-(21 * l)) = Real.exp l ^ 2 * Real.exp (-(23 * l)) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
    rw [h3]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    nlinarith
  linarith

/-- a cube farther than `rI` from the sets `𝒲` is farther than `rh 0` from the removed cubes. -/
theorem far0 (H : LhP.F0 P A₀ K cR Cd Cp c₁ cb cD Cc Ce Ct cs CT T) (hK : 16 * K ≤ P.LL 0) {σ : Finset (P.cmp n sR hB).C} {q : Cube M} (hq : ∀ y ∈ (P.cmp n sR hB).WW σ, NGloc.rI P < dT q y) :
    ∀ z ∈ LhP.R0 (famS P n σ), P.rh 0 < dT (q : Si (side M 0)) z := fun z hz => by
  obtain ⟨c, hc, h1⟩ := LhP.mem_R0.1 hz
  have h2 := hq z ((IsP.mem_WW _).2 ⟨c, hc, IsP.Rc_sub c h1⟩)
  refine lt_of_le_of_lt ?_ h2
  have hG := H.E.N.good
  have hl := GeP.LL_ge hG (Nat.zero_le g.N)
  have hK0 : 0 ≤ K := by linarith [H.E.N.K1]
  have hr := C1P.rh_hi hG hK0 H.B.N0 (Nat.zero_le g.N)
  unfold NGloc.rI
  refine Nat.le_floor (hr.trans ?_)
  nlinarith

end NearP

/-- **NearT is proved.** -/
theorem NGana.nearT [LamR] : NGana.NearT := by
  refine NGloc.TPre.raise NearP.f0T (fun _ => 0) ?_
  intro A K cR Ct a b M κ _ g P _ hl0 h n hn hB σ _ x w hx ha q hq
  obtain ⟨Cd, Cp, c₁, cb, cD, Cc, Ce, cs, CT, T, H, k1, k2, k3, k4, k5⟩ := h (by omega)
  have hP : P.Pw ≤ P.PL Ct := by
    have h1 : 0 ≤ P.Pw := by unfold RPar.Pw; positivity
    unfold RPar.PL
    nlinarith
  exact (NearP.near0 H ha (fun u => (hx u).trans hP) (NearP.far0 H k2 hq)).trans (NearP.nums H k1 k3 k4)

end

end PaperLean

#print axioms PaperLean.NGana.nearT
