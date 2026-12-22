import PaperNGFiv
import PaperNGVz
import PaperFormProof

/-!
# The three pieces of L5T: `FamT`, `VzT`, `EuT`; and `L5T`

* `loc_fam` : a local function (`Loc`) at a cube, composed with the critical configuration of complex labels, is holomorphic and changes little when the labels of a far cube
  are put to `0` (one switch, as in `FoP.qd_move`).
* `famT`, `vzT` (from `FormH`), `euT` (minimum at the vacuum; charge conjugation), `l5T : L5T`.
-/

set_option autoImplicit false
set_option linter.deprecated false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset Metric Matrix
open scoped BigOperators Classical
open NewLeanP5 ShipGas

namespace PaperLean

noncomputable section

namespace NGana
open NGloc LhP

/-- a statement with a larger constant: `C'` at `Ct` from `C` at a smaller constant `C₁` with `F C₁ ≤ Ct`. -/
theorem TPre.lift [LamR] {C C' : ∀ (_A : RBase) (_K _cR _Ct _a _b : ℝ) {M κ : ℕ} [NeZero M] {g : Geom M κ} (_P : RPar g), Prop} (h : TPre C) (F : ℝ → ℝ)
    (hC : ∀ (A : RBase) (K cR C₁ Ct a b : ℝ) {M κ : ℕ} [NeZero M] {g : Geom M κ} (P : RPar g), 1 ≤ C₁ → C₁ ≤ Ct → F C₁ ≤ Ct → C A K cR C₁ a b P → C' A K cR Ct a b P) : TPre C' := by
  intro δ Mc gM k hδ hMc h0 h1 F1 F3 hol
  obtain ⟨γ₁, a1, H₁⟩ := h δ Mc gM k hδ hMc h0 h1 F1 F3 hol
  refine ⟨γ₁, a1, fun A hA e1 e2 e3 e4 hγ => ?_⟩
  obtain ⟨K₁, a2, H₁⟩ := H₁ A hA e1 e2 e3 e4 hγ
  refine ⟨K₁, a2, fun K hK => ?_⟩
  obtain ⟨c₁, a3, H₁⟩ := H₁ K hK
  refine ⟨c₁, a3, fun cR hc hc' => ?_⟩
  obtain ⟨η₁, a4, H₁⟩ := H₁ cR hc hc'
  refine ⟨η₁, a4, fun δ₀ hd hd' => ?_⟩
  obtain ⟨C₁, a5, H₁⟩ := H₁ δ₀ hd hd'
  refine ⟨max C₁ (F C₁), a5.trans (le_max_left _ _), fun Ct hCt a b ha hb => ?_⟩
  obtain ⟨l₁, H₁⟩ := H₁ C₁ le_rfl a b ha hb
  exact ⟨l₁, fun M κ _ g P hP hx hl => hC A K cR C₁ Ct a b P a5 ((le_max_left _ _).trans hCt) ((le_max_right _ _).trans hCt) (H₁ M κ g P hP hx hl)⟩

/-! ## a local function of the labels -/

section LocF
variable [LamR]
variable {M κ : ℕ} [NeZero M] {g : Geom M κ} {P : RPar g} {k : MinC} {gM gf cf BB R : ℝ} {f : Si (side M 0) → FF M g.N → ℂ}

theorem loc_fam (B : ShQ.Ba P.p k gM 0) (hee : 0 ≤ P.p.eh 0) (hf : Loc P.p gf cf 0 f BB) (hg0 : 0 ≤ gf) (hg1 : gf ≤ gM) (hR : 0 < R)
    (t1 : P.p.x₀ * 5 ^ (g.N - 0) + P.p.eh 0 * R ≤ k.c₂) (t2 : k.Cm * (P.p.x₀ * 5 ^ (g.N - 0) + P.p.eh 0 * R) ≤ cf) :
    (∀ q, DifferentiableOn ℂ (fun v => f q (Fv P.p (P.p.eh 0) v)) (ball 0 R)) ∧
      ∀ q q' : Cube M, ∀ v ∈ ball (0 : A0Var M → ℂ) R, ‖f q (Fv P.p (P.p.eh 0) v) - f q (Fv P.p (P.p.eh 0) (killL own q' v))‖ ≤ 2 * BB * Real.exp (-gf * ((dT q q' : ℝ) - 1)) := by
  refine ⟨fun q => ?_, fun q q' v hv => ?_⟩
  · refine ShQ.hol_D B hf (x0c P.p) (x0c P.p) (0 : Bf M 0) (lz M g.N (P.p.eh 0)) (lz M g.N (P.p.eh 0)) (la M g.N (P.p.eh 0)) (R := R) (τ := P.p.x₀ * 5 ^ (g.N - 0) + P.p.eh 0 * R) (by have := B.hx; positivity) t1 t2 (fun v hv => ?_) q
    have h := lab_NBd (S := SysPt (Si (side M g.N))) (p := P.p) (e := P.p.eh 0) (V := R) hee B.hx (v := fun _ => v) fun u x hx => (Sys.NB.const x (v u)).mono (hv u).le
    let ω₀ : (SysPt (Si (side M g.N))).Om := fun i => i.elim
    refine ⟨fun x => ?_, fun x => ?_, fun b => ?_⟩
    · have h1 := (h.ζ_le (MiP.lft B.hi x)).norm_le ω₀; rwa [MiP.prj_lft] at h1
    · have h1 := (h.ζ_le (MiP.lft B.hi x)).norm_le ω₀; rwa [MiP.prj_lft] at h1
    · have h1 := (h.a_le (MiP.lft B.hi b.1) b.2).norm_le ω₀; rwa [MiP.prj_lft] at h1
  · let A : Finset (Cube M) := {q'}
    let i₀ : ↥A := ⟨q', mem_singleton_self _⟩
    have hun : (univ : Finset ↥A) = {i₀} := by
      ext i; simp only [mem_univ, mem_singleton, true_iff]; exact Subtype.ext (mem_singleton.1 i.2)
    let S : Sys (Si (side M g.N)) := (sA g A 1 gf le_rfl hg0).swi
    have hS : SysH g.N 0 gf S := sA_H
    let w : S.Om → A0Var M → ℂ := fun ω u => if (ω i₀ : Bool) = true then v u else killL own q' v u
    have hvu : ∀ u, ‖v u‖ ≤ R := fun u => (norm_le_pi_norm v u).trans (mem_ball_zero_iff.1 hv).le
    have hw : ∀ (u : A0Var M) (x : Si (side M g.N)), prj g.N 0 x = own u → S.NB x (fun ω => w ω u) R := fun u x hx => by
      have hup : up M g.N x = own u := (ShQ.up_prj (Nat.zero_le _) x).symm.trans hx
      by_cases hu : own u = q'
      · refine (Sys.NB.of_reads (s := S) x {i₀} (M := R) hR.le (fun ω ω' h => ?_) fun ω => ?_).mono ?_
        · show (if (ω i₀ : Bool) = true then v u else killL own q' v u) = if (ω' i₀ : Bool) = true then v u else killL own q' v u
          rw [h i₀ (mem_singleton_self _)]
        · show ‖if (ω i₀ : Bool) = true then v u else killL own q' v u‖ ≤ R
          split_ifs
          · exact hvu u
          · rw [killL_app, if_pos hu, norm_zero]; exact hR.le
        · have h3 : S.wt x {i₀} = 1 := sA_one (g := g) (A := A) (a := 1) (ρ := gf) (ha := le_rfl) (hρ := hg0) (q := i₀) (by rw [hup, hu])
          rw [h3, one_mul]
      · refine ((Sys.NB.const (s := S) x (v u)).congr fun ω => ?_).mono (hvu u)
        show (if (ω i₀ : Bool) = true then v u else killL own q' v u) = v u
        rw [killL_app, if_neg hu, ite_self]
    obtain ⟨x, hx1, hx2⟩ : ∃ x : Si (side M g.N), up M g.N x = q ∧ prj g.N 0 x = (q : Si (side M 0)) := by
      obtain ⟨x, hx⟩ := up_ex (N := g.N) q
      exact ⟨x, hx, (ShQ.up_prj (Nat.zero_le _) x).trans hx⟩
    obtain ⟨b1, -, b3⟩ := Fv_fam B (CoP.sys_mono hS hg1) hee hR.le t1 hw
    have h1 := hf.bd S hS _ b1 (MiP.FBd.mono' b3 t2) x
    rw [hx2] at h1
    have h2 := FoP.one_sw S i₀ hun h1 (fun _ => false) (fun _ => true)
    have g1 : w (fun _ => false) = killL own q' v := funext fun u => if_neg Bool.false_ne_true
    have g2 : w (fun _ => true) = v := funext fun u => if_pos rfl
    rw [g1, g2] at h2
    have h5 : S.wt x univ = Real.exp (gf * XA g A x) := by
      refine (sA_wt (g := g) (A := A) (a := 1) (ρ := gf) (ha := le_rfl) (hρ := hg0) x).trans ?_
      rw [one_pow, one_mul]
    have h6 : (dT q q' : ℝ) - 1 ≤ XA g A x := by
      rcases Nat.eq_zero_or_pos (dT q q') with h | h
      · rw [h]; have := XA_nn (g := g) (A := A) x; push_cast; linarith
      · have h7 := XA_far (g := g) (A := A) (singleton_nonempty _) hx1 (d := dT q q' - 1) fun q'' hq' => by
          rw [mem_singleton.1 hq']; omega
        rwa [Nat.cast_sub h, Nat.cast_one] at h7
    rw [h5] at h2
    have h9 : Real.exp (gf * ((dT q q' : ℝ) - 1)) ≤ Real.exp (gf * XA g A x) := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left h6 hg0)
    have h10 := (mul_le_mul_of_nonneg_left h9 (norm_nonneg _)).trans h2
    rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)]
    exact h10

end LocF

/-! ## the vacuum -/

theorem euT [LamR] : EuT := by
  refine TPre.of_hy (C := fun {M _} _ {_} P => fderiv ℝ (Eu P) 0 = 0 ∧ ∀ z : Si M, iteratedFDeriv ℝ 3 (Eu P) 0 ![vz P z, vz P z, vz P z] = 0) fun {M _} _ {g} P k gM cs Ce C₄ H h16 => ⟨?_, fun z => ?_⟩
  · refine IsLocalMin.fderiv_eq_zero ?_
    have h0 : Eu P 0 = 0 := sum_eq_zero fun q _ => by
      refine (congrFun (en0_eq H.ee q) 0).trans ?_
      unfold enR
      have : (fun u => (((0 : A0Var M → ℝ) u : ℝ) : ℂ)) = (0 : A0Var M → ℂ) := funext fun u => by simp
      rw [this, Fv_zero H.B, mE_vac H.B.hi q]; simp
    filter_upwards [ball_nhds (M := M) H.R0] with x hx
    rw [h0]
    refine sum_nonneg fun q _ => ?_
    rw [show P.en0 x q = enR P.p (P.p.eh 0) q x from congrFun (en0_eq H.ee q) x]
    refine div_nonneg (mE_nn H.B.hi (Fv_pt H.B H.ee.le H.R0.le H.t1 fun u => ?_).1 (Fv_real H.B H.ee.le H.R0.le H.t1 hx) q) (by positivity)
    rw [Complex.norm_real]; exact hx u
  · have h1 := deriv_flp (f := Eu P) (by filter_upwards [ball_nhds (M := M) H.R0] with x hx; exact Eu_flp H hx) 3 ![vz P z, vz P z, vz P z]
    have h2 : (fun j => flp ((![vz P z, vz P z, vz P z] : Fin 3 → A0Var M → ℝ) j)) = fun j => (-1 : ℝ) • (![vz P z, vz P z, vz P z] : Fin 3 → A0Var M → ℝ) j := funext fun j => by
      fin_cases j <;> simpa using vz_flp H z
    rw [h2, ContinuousMultilinearMap.map_smul_univ] at h1
    simp only [prod_const, card_univ, Fintype.card_fin, smul_eq_mul] at h1
    linarith

/-! ## the `ℓ¹` norm of the response -/

theorem sum_own {M : ℕ} [NeZero M] (f : Cube M → ℝ) : ∑ u : A0Var M, f (own u) = 4 * ∑ q, f q := by
  rw [Fintype.sum_sum_type]
  have h1 : ∑ q : Si M, f (own (Sum.inl q : A0Var M)) = ∑ q, f q := rfl
  have h2 : ∑ b : Bo M, f (own (Sum.inr b : A0Var M)) = 3 * ∑ q, f q := by
    rw [Fintype.sum_prod_type]
    have h3 : ∀ q : Si M, ∑ μ : Fin 3, f (own (Sum.inr (q, μ) : A0Var M)) = 3 * f q := fun q => by
      have h4 : ∀ μ : Fin 3, f (own (Sum.inr (q, μ) : A0Var M)) = f q := fun μ => rfl
      rw [sum_congr rfl fun μ _ => h4 μ, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; rfl
    rw [sum_congr rfl fun q _ => h3 q, mul_sum]
  rw [h1, h2]; ring

open RecB.GenPK80.GTiIface (dVar cubeDist1)

def FF1 (C : ℝ) : ℝ := 4 * (C * (4 * RecB.GenPK80.GTiIface.Params.Smu (1 / C)))

theorem vzT [LamR] : VzT := by
  refine TPre.lift (formH.and vzRad) FF1 ?_
  intro A K cR C₁ Ct a b M κ _ g P h1 hle hF hP z
  obtain ⟨⟨-, -, -, hinv⟩, hrad⟩ := hP
  refine ⟨fun s => hrad z s, le_trans ?_ hF⟩
  have hC0 : 0 < C₁ := by linarith
  -- the sum over one column
  have hcol : ∀ v : A0Var M, ∑ u, |P.HsF⁻¹ u v| ≤ C₁ * (4 * RecB.GenPK80.GTiIface.Params.Smu (1 / C₁)) := fun v => by
    refine (sum_le_sum fun u _ => hinv u v).trans ?_
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hC0.le
    have h2 := sum_own (M := M) fun q => Real.exp (-(1 / C₁) * (cubeDist1 q (own v) : ℝ))
    refine (le_of_eq h2).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    have h3 := RecB.GenPK110.GTiT125.sum_exp_cubeDist1_le_smu (by positivity : (0 : ℝ) < 1 / C₁) (own v)
    refine le_trans (le_of_eq (sum_congr rfl fun q _ => ?_)) h3
    rw [RecB.GenPK110.GTiT125.cubeDist1_comm]
  -- the four bonds
  have hs : ∀ (u : A0Var M) (b : Bo M), ∑ v, P.HsF⁻¹ u v * (Pi.single v 1 : A0Var M → ℝ) (Sum.inr b) = P.HsF⁻¹ u (Sum.inr b) := fun u b => by
    simp [Pi.single_apply]
  have hv : ∀ u, |vz P z u| ≤ |P.HsF⁻¹ u (Sum.inr (z, HiggsIF.d01.1.1))| + |P.HsF⁻¹ u (Sum.inr (z + ev M HiggsIF.d01.1.1, HiggsIF.d01.1.2))| +
      |P.HsF⁻¹ u (Sum.inr (z + ev M HiggsIF.d01.1.2, HiggsIF.d01.1.1))| + |P.HsF⁻¹ u (Sum.inr (z, HiggsIF.d01.1.2))| := fun u => by
    have h4 : vz P z u = P.HsF⁻¹ u (Sum.inr (z, HiggsIF.d01.1.1)) + P.HsF⁻¹ u (Sum.inr (z + ev M HiggsIF.d01.1.1, HiggsIF.d01.1.2)) -
        P.HsF⁻¹ u (Sum.inr (z + ev M HiggsIF.d01.1.2, HiggsIF.d01.1.1)) - P.HsF⁻¹ u (Sum.inr (z, HiggsIF.d01.1.2)) := by
      rw [← hs, ← hs, ← hs, ← hs, ← sum_add_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
      show ∑ v, P.HsF⁻¹ u v * cz z v = _
      refine sum_congr rfl fun v _ => ?_
      unfold cz FlP.sum4
      ring
    rw [h4]
    refine (abs_sub _ _).trans ?_
    refine add_le_add ((abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl
  refine (sum_le_sum fun u _ => hv u).trans ?_
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib]
  unfold FF1
  linarith [hcol (Sum.inr (z, HiggsIF.d01.1.1)), hcol (Sum.inr (z + ev M HiggsIF.d01.1.1, HiggsIF.d01.1.2)), hcol (Sum.inr (z + ev M HiggsIF.d01.1.2, HiggsIF.d01.1.1)), hcol (Sum.inr (z, HiggsIF.d01.1.2))]

/-! ## the three families -/

/-- from the bound with `d - 1` to the rate `1/Ct`. -/
theorem to_rate {X B₀ B ρ Ct d : ℝ} (hd : 0 ≤ d) (hC : 0 < Ct) (hρ : 1 / Ct ≤ ρ) (hB0 : 0 ≤ B₀) (hB : B₀ * Real.exp ρ ≤ B) (h : X ≤ B₀ * Real.exp (-ρ * (d - 1))) : X ≤ B * Real.exp (-(1 / Ct * d)) := by
  refine h.trans ?_
  have e : Real.exp (-ρ * (d - 1)) = Real.exp ρ * Real.exp (-(ρ * d)) := by rw [← Real.exp_add]; congr 1; ring
  rw [e, ← mul_assoc]
  exact mul_le_mul hB (Real.exp_le_exp.2 (by have := mul_le_mul_of_nonneg_right hρ hd; linarith)) (Real.exp_pos _).le ((mul_nonneg hB0 (Real.exp_pos _).le).trans hB)

theorem famT [LamR] : FamT := by
  intro δ Mc gM k hδ hMc hg hg1 F1 _ hol
  obtain ⟨w, cs, Ce, C₄, hw, hCe, H⟩ := hyEx hδ hMc hg hg1 F1 hol
  have hCm := k.Cm_le
  have hCm0 : 0 < k.Cm := by linarith
  refine ⟨1, one_pos, fun A hA e1 e2 e3 e4 _ => ⟨1, le_rfl, fun K _ => ⟨1, one_pos, fun cR _ _ => ?_⟩⟩⟩
  have hcD := hA.cD_pos
  refine ⟨min w (3 * A.cD / (4 * k.Cm)), lt_min hw (by positivity), fun δ₀ hd0 hd1 => ?_⟩
  obtain ⟨l₀, H⟩ := H δ₀ hd0 (hd1.trans (min_le_left _ _))
  have hd2 : k.Cm * (δ₀ + δ₀ / 3) ≤ A.cD := by
    have h := hd1.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h; linarith
  have hγ := hA.γ_pos
  refine ⟨max 1 (max (3 / δ₀) (max (2 * Ce * Real.exp gM) (max (1 / gM) (max (2 * A.CW * Real.exp A.γ) (1 / A.γ))))), le_max_left _ _, fun Ct hCt a b _ _ => ⟨l₀, fun M κ _ g P hP hx hl => ?_⟩⟩
  have c0 : 1 ≤ Ct := (le_max_left _ _).trans hCt
  have r1 := (le_max_right _ _).trans hCt
  have c1 : 3 / δ₀ ≤ Ct := (le_max_left _ _).trans r1
  have r2 := (le_max_right _ _).trans r1
  have c2 : 2 * Ce * Real.exp gM ≤ Ct := (le_max_left _ _).trans r2
  have r3 := (le_max_right _ _).trans r2
  have c3 : 1 / gM ≤ Ct := (le_max_left _ _).trans r3
  have r4 := (le_max_right _ _).trans r3
  have c4 : 2 * A.CW * Real.exp A.γ ≤ Ct := (le_max_left _ _).trans r4
  have c5 : 1 / A.γ ≤ Ct := (le_max_right _ _).trans r4
  have hC0 : 0 < Ct := by linarith
  have c3' : 1 / Ct ≤ gM := by rw [div_le_iff₀ hC0]; rw [div_le_iff₀ hg] at c3; linarith
  have c5' : 1 / Ct ≤ A.γ := by rw [div_le_iff₀ hC0]; rw [div_le_iff₀ hγ] at c5; linarith
  have c1' : 1 / Ct ≤ δ₀ / 3 := by rw [div_le_iff₀ hC0]; rw [div_le_iff₀ hd0] at c1; linarith
  obtain ⟨Hy, -⟩ := H A K cR _ e1 e2 e3 e4 M κ g P hP hx hl
  have hee : 0 < P.p.eh 0 := Hy.ee
  set e := P.p.eh 0 with hed
  have hrr : 1 / (Ct * e) ≤ δ₀ / 3 / e := by
    rw [one_div, mul_inv, div_eq_mul_inv (δ₀ / 3)]
    exact mul_le_mul_of_nonneg_right (by rwa [one_div] at c1') (by positivity)
  have hsub : ball (0 : A0Var M → ℂ) (1 / (Ct * e)) ⊆ ball 0 (δ₀ / 3 / e) := ball_subset_ball hrr
  have hxh : P.p.x₀ * 5 ^ (g.N - 0) = δ₀ := hx
  have hRe : e * (δ₀ / 3 / e) = δ₀ / 3 := mul_div_cancel₀ _ hee.ne'
  have hd : ∀ q q' : Cube M, (0 : ℝ) ≤ (dT q q' : ℝ) := fun q q' => Nat.cast_nonneg _
  refine ⟨hee, ?_, ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := loc_fam Hy.B hee.le Hy.hE hg.le le_rfl Hy.R0 Hy.t1 Hy.t2
    refine ⟨fun q => ((h1 q).const_mul _).mono hsub, fun q q' v hv => ?_⟩
    have h3 := h2 q q' v (hsub hv)
    have h4 : ‖GE P q v - GE P q (killL own q' v)‖ ≤ (2 * Ce / e ^ 2) * Real.exp (-gM * ((dT q q' : ℝ) - 1)) := by
      unfold GE
      rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans (le_of_eq ?_)
      have h5 := LhP.e_sq (P := P) Hy.he
      rw [show (P.p.e₀ ^ 2)⁻¹ * (2 * (Ce * (1 / 5 : ℝ) ^ (g.N - 0)) * Real.exp (-gM * ((dT q q' : ℝ) - 1))) = 2 * Ce * ((1 / 5 : ℝ) ^ (g.N - 0) / P.p.e₀ ^ 2) * Real.exp (-gM * ((dT q q' : ℝ) - 1)) by rw [div_eq_mul_inv]; ring, h5, div_eq_mul_inv]
    refine to_rate (hd q q') hC0 c3' (by positivity) ?_ h4
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right c2 (by positivity)
  · have hfl := (hP.flow 0 (Nat.zero_le _)).1
    have hγM : A.γ ≤ gM := by have := hA.γ_le; rw [e3] at this; linarith
    obtain ⟨h1, h2⟩ := loc_fam Hy.B hee.le hfl hγ.le hγM Hy.R0 Hy.t1 (by rw [hxh, hRe]; exact hd2)
    refine ⟨fun q => (h1 q).mono hsub, fun q q' v hv => ?_⟩
    have hCW := hA.CW_le
    exact to_rate (hd q q') hC0 c5' (by positivity) c4 (h2 q q' v (hsub hv))
  · have hρ : 0 < P.rho := by
      unfold RPar.rho; rw [hx]; positivity
    have hsm : ∀ v ∈ ball (0 : A0Var M → ℂ) (1 / (Ct * e)), ∀ q : Cube M, ‖v (Sum.inl q) / (P.rho : ℂ)‖ ≤ 1 / 3 := fun v hv q => by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hρ.le, div_le_iff₀ hρ]
      have h1 := (norm_le_pi_norm v (Sum.inl q)).trans (mem_ball_zero_iff.1 hv).le
      refine h1.trans (hrr.trans (le_of_eq ?_))
      unfold RPar.rho; rw [hx]; ring
    refine ⟨fun q => ?_, fun q q' v hv => ?_⟩
    · unfold Glg
      refine DifferentiableOn.clog ?_ fun v hv => Complex.mem_slitPlane_of_norm_lt_one ((hsm v hv q).trans_lt (by norm_num))
      have h1 : Differentiable ℂ fun v : A0Var M → ℂ => v (Sum.inl q) := differentiable_apply _
      have h2 : Differentiable ℂ fun v : A0Var M → ℂ => v (Sum.inl q) / (P.rho : ℂ) := by simpa only [div_eq_mul_inv] using h1.mul_const ((P.rho : ℂ)⁻¹)
      exact (differentiableOn_const _).add h2.differentiableOn
    · unfold Glg
      rw [killL_app]
      by_cases h : own (Sum.inl q : A0Var M) = q'
      · rw [if_pos h, zero_div, add_zero, Complex.log_one, sub_zero]
        have h1 : q = q' := h
        have h2 := hsm v hv q
        have h3 := Complex.norm_log_one_add_half_le_self (h2.trans (by norm_num : (1 : ℝ) / 3 ≤ 1 / 2))
        unfold dC
        rw [h1, MiP.dT_self, Nat.cast_zero, mul_zero, neg_zero, Real.exp_zero, mul_one, ← h1]
        linarith
      · rw [if_neg h, sub_self, norm_zero]; positivity

/-- **L5T.** -/
theorem l5T [LamR] : L5T := l5T_of famT vzT euT

end NGana

end

end PaperLean

#print axioms PaperLean.NGana.loc_fam
#print axioms PaperLean.NGana.euT
#print axioms PaperLean.NGana.famT
#print axioms PaperLean.NGana.vzT
#print axioms PaperLean.NGana.l5T
