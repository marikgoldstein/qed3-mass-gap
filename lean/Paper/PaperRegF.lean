import PaperCenF
import PaperStrcProof

/-!
# The functions with removed regions

For a finite family `σ` of structures (a set of separated components) the energies `mS`, the interactions `WS` and the terms `tS` that were taken out are defined by recursion from the finest level, as explicit functions of the configuration `y` of the lattice of height `h` and of the held labels `w`. One step: the centre (`Par.cnf`); the shift `shf`, a linear
response near every region, from first and second derivatives of HOLE-FREE local energies `eL` (exactly gauge invariant, so that all functions are exactly covariant); the integrand `wgS` in the live labels (dead labels are dummies with a Gaussian weight); the densities `dnS` of the integrand (mass formula `densF`); the rearranged relevant part with its boundary term. `GG` : the integral
over the live labels of all steps.
-/

set_option autoImplicit false

open Finset MeasureTheory Matrix
open scoped BigOperators Classical

namespace PaperLean

noncomputable section

variable {M κ : ℕ} [NeZero M]

/-- the parameters: the constants of the model and of Lemma 6.3 (`p`), the radii `s h` of the balls of the centres, the sides `rh h` of the large cubes of the lattice of height `h`, the thresholds `P1 h` of the windows of the step from the height `h+1` to `h`, the constant of regularity, the counterterm. -/
structure RPar (g : Geom M κ) where
  p : Par M g.N
  s : ℕ → ℕ
  rh : ℕ → ℕ
  P1 : ℕ → ℝ
  c₇ : ℝ
  μ₀ : ℝ

variable {g : Geom M κ}

/-- families of structures; the removed sites of the height `h`; the held sites of the step from the height `h+1` to `h`. -/
abbrev Fam (g : Geom M κ) := Finset (Str g.p)
def RR (σ : Fam g) (h : ℕ) : Finset (Si (side M h)) := (Str.joinF σ).R g.N g.bx h
def HO (σ : Fam g) (h : ℕ) : Finset (Si (side M (h + 1))) := hold (g.p h) (RR σ (h + 1)) ((Str.joinF σ).t h)

/-- within the distance `r` of a set. -/
def nrS {n : ℕ} (H : Finset (Si n)) (r : ℕ) (x : Si n) : Prop := ∃ z ∈ H, NewLeanP5.dT x z ≤ r

/-- the exponent of the kernel of the step at the coarse site `q`. -/
def kerX {n : ℕ} (y : Yy n) (Y : Yy (5 * n)) (q : Si n) : ℝ := ‖y.1 q - avz (cl Y.2) Y.1 q‖ ^ 2

variable (P : RPar g)

/-- the relevant density `|ζ|² - x₀²` in finest units; the coefficients of the flow without regions as real numbers: `k_q(x)`, `m`, and the vacuum value of the densities of a step. -/
def RPar.gx (h : ℕ) (y : Yy (side M h)) (x : Si (side M h)) : ℝ := (P.p.eps h) ^ 2 * ‖y.1 x‖ ^ 2 - P.p.x₀ ^ 2
def RPar.ff [LamR] (h : ℕ) (q : Si (side M h)) (F : FF M g.N) : ℂ :=
  P.p.SS h (P.p.WW P.μ₀ (h + 1)) q F + P.p.mm P.μ₀ (h + 1) * ∑ t : Offs, F.dat' (h + 1) P.p.x₀ (pt (n := side M h) q t) * F.dat (h + 1) P.p.x₀ (pt (n := side M h) q t)
def RPar.kR [LamR] (h : ℕ) (q x : Si (side M h)) : ℝ := (P.p.kq h (P.ff h) q x).re
def RPar.mR [LamR] (h : ℕ) : ℝ := (P.p.mm P.μ₀ h).re
def RPar.vS [LamR] (h : ℕ) (q : Si (side M h)) : ℝ := (P.p.SS h (P.p.WW P.μ₀ (h + 1)) q P.p.vac).re

/-- the functions of one height: energies and interactions at the cubes of the height `h`, and the terms taken out in the steps `i ≥ h` (from the height `i+1` to `i`) at the cubes of the height `i+1`. -/
structure RF (g : Geom M κ) (h : ℕ) where
  mS : Fam g → Yy (side M h) → Wd M → Si (side M h) → ℝ
  WS : Fam g → Yy (side M h) → Wd M → Si (side M h) → ℝ
  tS : Fam g → Yy (side M h) → Wd M → (i : ℕ) → Si (side M (i + 1)) → ℝ

/-- the finest level: the energy density with the principal curvature, the counterterm. -/
def RPar.topF [LamR] (h : ℕ) : RF g h where
  mS := fun _ y _ q => 1 / 2 * ∑ μ : Fin 3, ‖covD (cl y.2) y.1 (q, μ)‖ ^ 2 + lamR * P.p.e₀ ^ 2 * (‖y.1 q‖ ^ 2 - (P.p.x₀ / P.p.e₀) ^ 2) ^ 2 +
    1 / 2 * ∑ r ∈ univ.filter (fun r : Pl (side M h) => r.1 = q), (Complex.arg (plaqU (cl y.2) r) / P.p.e₀) ^ 2
  WS := fun _ y _ q => P.μ₀ * (P.p.e₀ ^ 2 * ‖y.1 q‖ ^ 2 - P.p.x₀ ^ 2)
  tS := fun _ _ _ _ _ => 0

section Step

variable (h : ℕ) (E : RF g (h + 1)) (σ : Fam g) (y : Yy (side M h)) (w : Wd M)

/-- the configuration of the step over `y` with the live labels `l`, without shift. -/
def RPar.cn [LamR] (l : Lb (side M h) → ℝ) : Yy (side M (h + 1)) := P.p.cnf h (P.s h) P.c₇ (HO σ h) w y l

/-- **the hole-free local energy** at the cube `q` of the lattice of height `h+1`: the energy at `q` of the critical configuration of the folded data around `q` (the centre construction, one height finer). In the same way the hole-free local interaction. -/
def RPar.cL [LamR] (Y : Yy (side M (h + 1))) (q : Si (side M (h + 1))) : FF M g.N := P.p.cF (h + 1) (P.rh (h + 1) / 4) Y q
def RPar.eL [LamR] (Y : Yy (side M (h + 1))) (q : Si (side M (h + 1))) : ℝ := (mE (h + 1) P.p.x₀ (P.cL h Y q) q).re / P.p.e₀ ^ 2
def RPar.wL [LamR] (Y : Yy (side M (h + 1))) (q : Si (side M (h + 1))) : ℝ := (P.p.WW P.μ₀ (h + 1) q (P.cL h Y q)).re

/-- the cubes and the coarse sites near the live set and near the held set of the component `c`. -/
def RPar.nrQ (c : Str g.p) : Finset (Si (side M (h + 1))) :=
  univ.filter fun q => q ∉ RR {c} (h + 1) ∧ nrS (HO {c} h) (P.rh (h + 1)) q ∧ ∃ x, x ∉ HO {c} h ∧ NewLeanP5.dT q x ≤ P.rh (h + 1)
def RPar.nrY (c : Str g.p) : Finset (Si (side M h)) := univ.filter fun y₁ => y₁ ∉ RR {c} h ∧ ∃ t : Offs, nrS (HO {c} h) (P.rh (h + 1)) (pt (n := side M h) y₁ t)

/-- the hole-free energy near the held set of one component `c`, for the structure `{c}`. -/
def RPar.E0 [LamR] (c : Str g.p) (l : Lb (side M h) → ℝ) : ℝ := ∑ q ∈ P.nrQ h c, P.eL h (P.cn h {c} y w l) q + ∑ y₁ ∈ P.nrY h c, kerX y (P.cn h {c} y w l) y₁

/-- the data are regular on all balls that are used in `E0`: then `E0` is analytic near `l = 0`. A measurable condition, invariant under gauge functions. -/
def RPar.okS [LamR] (c : Str g.p) : Prop :=
  (∀ q ∈ P.nrQ h c, P.p.Rgl (h + 1) (P.rh (h + 1) / 4) P.c₇ (P.cn h {c} y w 0) q) ∧ ∀ x, nrS (P.nrQ h c) (P.rh (h + 1) / 4 + 1) x → P.p.Rgl h (P.s h) P.c₇ y (bl (n := side M h) x) ∨ x ∈ HO {c} h

/-- first and second derivative at `0`. -/
def dv1 {L : Type} [Fintype L] (f : (L → ℝ) → ℝ) (u : L) : ℝ := fderiv ℝ f 0 (Pi.single u 1)
def dv2 {L : Type} [Fintype L] (f : (L → ℝ) → ℝ) (u u' : L) : ℝ := fderiv ℝ (fderiv ℝ f) 0 (Pi.single u 1) (Pi.single u' 1)

/-- the live labels near the held set of `c` (within half the distance up to which the energies are summed); the linear response; its restriction to a smaller neighbourhood is the shift of `c`; the shift of the family. -/
def LivN (c : Str g.p) (r : ℕ) (u : Lb (side M h)) : Prop := cbL u ∉ HO {c} h ∧ nrS (HO {c} h) r (cbL u)
def RPar.sh1 [LamR] (c : Str g.p) (u : Lb (side M h)) : ℝ :=
  if hu : LivN h c (P.rh (h + 1) / 2) u ∧ P.okS h y w c then
    if nrS (HO {c} h) (P.rh (h + 1) / 3) (cbL u) then
      -((Matrix.of fun a b : {u // LivN h c (P.rh (h + 1) / 2) u} => dv2 (P.E0 h y w c) a.1 b.1)⁻¹ *ᵥ fun a => dv1 (P.E0 h y w c) a.1) ⟨u, hu.1⟩
    else 0
  else 0
def RPar.shf [LamR] (u : Lb (side M h)) : ℝ := ∑ c ∈ σ, P.sh1 h y w c u

/-- the configuration with the shift and the fluctuation `η`. -/
def RPar.cS [LamR] (η : Lb (side M h) → ℝ) : Yy (side M (h + 1)) := P.cn h σ y w fun u => P.shf h σ y w u + η u

/-- the exponent under the integral: energies and interactions outside the removed set, the kernels at the coarse sites that are not removed, the terms taken out before. -/
def RPar.EK [LamR] (η : Lb (side M h) → ℝ) : ℝ :=
  ∑ q ∈ univ \ RR σ (h + 1), (E.mS σ (P.cS h σ y w η) w q + E.WS σ (P.cS h σ y w η) w q) + ∑ y₁ ∈ univ \ RR σ h, kerX y (P.cS h σ y w η) y₁ +
    ∑ i ∈ Ioo h g.N, ∑ q ∈ HO σ i \ RR σ (i + 1), E.tS σ (P.cS h σ y w η) w i q

/-- the window of a site for the labels `l`: sharp, on the modulus of the scalar label and on every free bond that starts there. -/
def RPar.wn (x : Si (side M (h + 1))) (l : Lb (side M h) → ℝ) : ℝ :=
  if Real.sqrt (l (Sum.inl (x, 0)) ^ 2 + l (Sum.inl (x, 1)) ^ 2) ≤ P.P1 h ∧ ∀ b : frB (side M h), b.1.1 = x → |l (Sum.inr b)| ≤ P.P1 h then 1 else 0

/-- the integrand, normalised at `η = 0`: windows of the live sites at the shifted labels, dummies at the dead sites. It is 0 if `y` is not regular at a live block. -/
def RPar.wgS [LamR] (η : Lb (side M h) → ℝ) : ℝ :=
  (∏ x : Si (side M (h + 1)), if x ∈ HO σ h then P.wn h x η else if P.p.Rgl h (P.s h) P.c₇ y (bl (n := side M h) x) then P.wn h x fun u => P.shf h σ y w u + η u else 0) *
    Real.exp (-(P.EK h E σ y w η - P.EK h E σ y w 0) - 1 / 2 * ∑ u ∈ univ.filter (fun u => cbL u ∈ HO σ h), η u ^ 2)

/-- the density of the step at a cube of the height `h+1`. -/
def RPar.dnS [LamR] (x : Si (side M (h + 1))) : ℝ := (densF (cbL (n := side M h)) (fun η => ((P.wgS h E σ y w η : ℝ) : ℂ)) x).re

end Step

/-- **the functions of the height `h`** from those of the height `h+1`. -/
def RPar.stepF [LamR] (h : ℕ) (E : RF g (h + 1)) : RF g h where
  mS := fun σ y w q => ∑ t : Offs, E.mS σ (P.cS h σ y w 0) w (pt (n := side M h) q t) + kerX y (P.cS h σ y w 0) q
  WS := fun σ y w q => ∑ t : Offs, (E.WS σ (P.cS h σ y w 0) w (pt (n := side M h) q t) + P.dnS h E σ y w (pt (n := side M h) q t)) - P.vS h q -
    ∑ x ∈ univ \ RR σ h, P.kR h q x * P.gx h y x + (P.mR h - ∑ r ∈ RR σ h, P.kR h r q) * P.gx h y q
  tS := fun σ y w i q => if e : i = h then E.mS σ (P.cS h σ y w 0) w (e ▸ q) + E.WS σ (P.cS h σ y w 0) w (e ▸ q) else E.tS σ (P.cS h σ y w 0) w i q

/-- the functions of all heights. -/
def RPar.fun_ [LamR] : (n : ℕ) → (h : ℕ) → RF g h
  | 0, h => P.topF h
  | n + 1, h => P.stepF h (RPar.fun_ n (h + 1))
def RPar.Fh [LamR] (h : ℕ) : RF g h := P.fun_ (g.N - h) h

/-- **the integral over the live labels of the steps above the height `h`**: windows at the live sites (0 if `y` is not regular there), the kernels at the coarse sites that are not removed (`a/2π = 1/π`), and on the finest level the exponential of minus energy and counterterm at the sites that are not removed. The measure of a live label is Lebesgue measure. -/
def RPar.GG [LamR] (σ : Fam g) (w : Wd M) : (n : ℕ) → (h : ℕ) → Yy (side M h) → ℝ
  | 0, h, y => Real.exp (-∑ q ∈ univ \ RR σ h, ((P.topF h).mS σ y w q + (P.topF h).WS σ y w q))
  | n + 1, h, y => ∫ v : ({u : Lb (side M h) // cbL u ∉ HO σ h} → ℝ),
      let l : Lb (side M h) → ℝ := fun u => if hu : cbL u ∉ HO σ h then v ⟨u, hu⟩ else 0
      (∏ x ∈ univ \ HO σ h, if P.p.Rgl h (P.s h) P.c₇ y (bl (n := side M h) x) then P.wn h x l else 0) * (∏ y₁ ∈ univ \ RR σ h, (Real.pi⁻¹ * Real.exp (-kerX y (P.cn h σ y w l) y₁))) * RPar.GG σ w n (h + 1) (P.cn h σ y w l)

end

end PaperLean
