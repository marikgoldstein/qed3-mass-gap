# The mass gap of the three-dimensional abelian Higgs model

12/21

> Template: the two paragraphs below are a draft for your own wording. The licence (Apache 2.0) is a draft too.

In three Euclidean dimensions the abelian Higgs model (scalar QED in its Higgs phase) is expected to have a mass gap: the gauge field absorbs the massless mode of the scalar field and becomes massive. In the 1980s Bałaban proved the ultraviolet stability of the lattice models, King constructed the continuum and the infinite volume limits, and Bałaban, Imbrie and Jaffe built the renormalisation group meant to give the mass gap; its last steps were announced but never published.

This repository contains a proof that the model has a mass gap when the coupling is small: for a suitable mass counterterm, every continuum limit of the lattice models is reflection positive, its Hamiltonian has a gap above the vacuum, its Hilbert space contains more than the vacuum, and it is not a free field (a truncated four-point function of the curvature at different times is positive). The proof is written as a paper and checked in Lean 4. The only hypotheses of the formal theorem are two printed estimates on propagators of free fields (Bałaban 1982; Bałaban, Imbrie, Jaffe 1985).

It continues our earlier work on the existence of scalar QED in three dimensions: https://github.com/marikgoldstein/scalar-qed-existence

M. Goldstein and A. Guevara

## Contents

- `mass_gap_abelian_higgs_3d_readable.pdf`: the paper (64 pages). Section 1.5 says what is machine-checked; Section 13 gives the names of the formal statements.
- The Lean 4 proof: the folder `Paper/` follows the paper; `ShipMain.lean` and the folders `ShipBase/`, `GGAP/`, `NewLean/`, `RecB/`, `PJ323E/` are the library (the cluster expansion and the passage to the continuum limit).
- `LICENSE`: Apache 2.0.

## The formal proof

Lean 4 (v4.35.0-rc2) with Mathlib, pinned in `lean-toolchain`, `lakefile.toml` and `lake-manifest.json`. No other dependency.
341 files, about 180,200 lines. No `sorry`; the theorems below use the axioms `propext`, `Classical.choice`, `Quot.sound` only.

### Build
    lake exe cache get
    lake build
The build prints the axioms of the main theorems.

### The main theorem (`Paper/PaperMainSep.lean`)

```lean
theorem PaperLean.mainThmSep (hS : LitScalar) (hG : LitGauge) : R6.GoalInt
```

`R6.GoalInt` (`Paper/PaperRsix.lean`; the objects in it have one definition per file in `GGAP/Goal/`): for all small `delta0` and all large `l` there is a counterterm of the size `C / 5^N` such that
1. the infinite volume limits of the lattice model exist for every number `N >= N0` of steps,
2. a continuum limit exists,
3. every continuum limit is reflection positive,
4. every continuum limit has a mass gap,
5. every continuum limit is not empty: for some finite sum `a` of exponentials of the smeared field strength at positive times `S(Theta a . a)` is different from `S(Theta a) S(a)`. So the mass is finite and the Hilbert space is not one-dimensional,
6. for every continuum limit the fourth cumulant is positive for some test source `g`: `<Phi(g)^4> > 3 <Phi(g)^2>^2` (`R6.Kur`, in plain words `R6.kur_iff`),
7. for every continuum limit there are four test sources in four disjoint, consecutive time slabs with a positive truncated four-point function: `<x0 x1 x2 x3> - <x0 x1><x2 x3> - <x0 x2><x1 x3> - <x0 x3><x1 x2> > 0` (`R6.SepKur`). So the limit is not a free field, also not at separated points.

The statement in Lean (`Paper/PaperRsix.lean`, namespace `R6`; `Source`, `IsTest`, `IsLevelLimit`, `IsContinuumLimit`, `ReflectionPositive` and `Gap` are defined in `GGAP/Goal/`, `NonTriv` in `Paper/PaperNTs.lean`, `tay4` and `cum4` in `Paper/PaperNGs.lean`):

```lean
def GoalInt : Prop := GoalWith fun _ Z => Kur Z ∧ SepKur Z

def GoalWith (Q : ℝ → (Source → ℂ) → Prop) : Prop :=
    ∃ δbar : ℝ, 0 < δbar ∧ δbar ≤ (10 : ℝ) ^ (-399 : ℤ) ∧ ∀ δ₀ : ℝ, 0 < δ₀ → δ₀ ≤ δbar →
    ∃ ℓmin : ℝ, ∀ ℓ : ℝ, ℓmin ≤ ℓ →
    ∃ (N₀ j : ℕ) (C m : ℝ) (δm : ℕ → ℕ → ℝ),
      0 < j ∧ Even j ∧ 0 < m ∧ (∀ N n, |δm N n| ≤ C / 5 ^ N) ∧
      ∃ Zlev : ℕ → Source → ℂ,
        (∀ N, N₀ ≤ N → IsLevelLimit δ₀ ℓ δm j N (Zlev N)) ∧
        (∃ Z : Source → ℂ, IsContinuumLimit Zlev Z) ∧
        (∀ Z : Source → ℂ, IsContinuumLimit Zlev Z →
            ReflectionPositive Z ∧ Gap (m / δ₀) Z ∧ NonTriv Z ∧ Q δ₀ Z)

def Kur (Z : Source → ℂ) : Prop :=
  ∃ (g : Source) (μ : Fin 5 → ℝ) (C : ℝ), IsTest g ∧ (∀ s : ℝ, ‖Z (s • g) - tay4 μ s‖ ≤ C * |s| ^ 5) ∧ 0 < cum4 μ

def SepKur (Z : Source → ℂ) : Prop :=
  ∃ (f : Fin 4 → Source) (P : Measure (Fin 4 → ℝ)), (∀ i, IsTest (f i)) ∧ (∀ i k, i < k → ∀ x ∈ tsupport (f i), ∀ y ∈ tsupport (f k), x 2 < y 2) ∧
    IsProbabilityMeasure P ∧ (∀ s : Fin 4 → ℝ, Z (∑ i, s i • f i) = ∫ x, Complex.exp (Complex.I * ((∑ i, s i * x i : ℝ) : ℂ)) ∂P) ∧
    (∀ i, Integrable (fun x : Fin 4 → ℝ => x i ^ 8) P) ∧ (∀ i, ∫ x : Fin 4 → ℝ, x i ∂P = 0) ∧
    0 < ∫ x : Fin 4 → ℝ, x 0 * x 1 * x 2 * x 3 ∂P - (∫ x : Fin 4 → ℝ, x 0 * x 1 ∂P) * (∫ x : Fin 4 → ℝ, x 2 * x 3 ∂P)
      - (∫ x : Fin 4 → ℝ, x 0 * x 2 ∂P) * (∫ x : Fin 4 → ℝ, x 1 * x 3 ∂P) - (∫ x : Fin 4 → ℝ, x 0 * x 3 ∂P) * (∫ x : Fin 4 → ℝ, x 1 * x 2 ∂P)

-- Paper/PaperNGs.lean
def tay4 (μ : Fin 5 → ℝ) (s : ℝ) : ℂ :=
  ∑ k : Fin 5, (Complex.I * (s : ℂ)) ^ (k : ℕ) * (μ k : ℂ) / ((Nat.factorial (k : ℕ) : ℕ) : ℂ)

def cum4 (μ : Fin 5 → ℝ) : ℝ := μ 4 - 4 * μ 3 * μ 1 - 3 * μ 2 ^ 2 + 12 * μ 2 * μ 1 ^ 2 - 6 * μ 1 ^ 4

-- Paper/PaperNTs.lean
def NonTriv (Z : Source → ℂ) : Prop := ∃ a : Elt, a.IsPos ∧ Sform Z a a ≠ Sbar Z a * Sval Z a
```

Clause 7 matters. Without it a free field plus an independent noise at coinciding points would satisfy all the others; this is proved (`R6.contact_ok`, `R6.contact_free`, `R6.contact_not_sep`). Clause 7 fails for every functional that is free at different times (`R6.not_sep_of_free`).

`PaperLean.mainThmNG : LitScalar -> LitGauge -> GoalNG` (`Paper/PaperMainNG.lean`, `Paper/PaperNGs.lean`) is the weaker form with «for some source the smeared field does not have a normal law» in place of clauses 6 and 7; it is contained in the new one (`goalNG_of_goalInt`). The theorem without clauses 6 and 7 is `PaperLean.mainThmNT : LitScalar -> LitGauge -> GoalNT` (`Paper/PaperMainNT.lean`); it is contained in both (`mainThmNT_of_NG`).

Clause 5 matters. Without it the statement would also hold for a badly chosen counterterm that gives an empty limit with infinite mass; this is proved in `Paper/PaperRtwo.lean` (`main_infinite_mass`, `goal_from_infinite_mass`). The first version of the theorem, without clause 5, is `PaperLean.mainThm : LitScalar -> LitGauge -> Higgs3dCurv.GoalStatement` (`Paper/PaperMain.lean`); it is contained in the new one (`goal_of_goalNT`).

`PaperLean.mainThmSharp : LitScalar -> LitGauge -> R3.GoalSharp` (`Paper/PaperSharp.lean`, `Paper/PaperRthree.lean`) is a sharper form: the numbers `j`, `m`, `C1` depend on `delta0` only, the counterterm is at most `C1 exp(-2 l) / 5^N`, and for EVERY family of infinite volume limits every subsequence has a convergent subsequence, and every limit is invariant under all translations and has the properties 3 to 5. It implies `GoalNT`.

`PaperLean.theoremA : LitScalar -> LitGauge -> TheoremA` (`Paper/PaperNtThmA.lean`) is Theorem A of the paper, the gas expansion of the lattice model, as a theorem of its own. As a statement it is equivalent to a decay of the covariances that is uniform in the lattice spacing (`R3.theoremA_iff_rate`, `Paper/PaperRgas.lean`); the exact formula behind it is `theoremB` with `intThm`.

### The two inputs
The two hypotheses are printed theorems on LINEAR operators on finite tori (`Paper/PaperFine.lean`, lines 82 to 118). Nothing about the interacting model is assumed.

```lean
def LitScalar : Prop := ∃ (M₁ : ℕ) (δ₀ c₀ : ℝ), 0 < M₁ ∧ 0 < δ₀ ∧ 0 < c₀ ∧ ∀ (M N h : ℕ) [NeZero M], 2 * M₁ ∣ M → h < N → ∀ (μ : ℝ), 0 < μ → ∀ φ f : Si (side M N) → ℝ,
  (∀ x, (25 : ℝ) ^ (N - h) * ∑ ν : Fin 3, (2 * φ x - φ (x + ev _ ν) - φ (x - ev _ ν)) + μ * φ x +
      pin (N - h) * ((1 / 125 : ℝ) ^ (N - h) * ∑ x' ∈ univ.filter (fun x' : Si (side M N) => prj N h x' = prj N h x), φ x') = f x) →
    ∀ (x : Si (side M N)) (D : ℕ) (B : ℝ), (∀ x', |f x'| ≤ B) → (∀ x', f x' ≠ 0 → D ≤ NewLeanP5.dT (prj N h x) (prj N h x')) →
      |φ x| ≤ c₀ * Real.exp (-δ₀ * (D : ℝ)) * B ∧ ∀ ν, (5 : ℝ) ^ (N - h) * |φ (x + ev _ ν) - φ x| ≤ c₀ * Real.exp (-δ₀ * (D : ℝ)) * B

def LitGauge : Prop := ∃ (M₁ : ℕ) (δ Mc : ℝ), 0 < M₁ ∧ 0 < δ ∧ 1 ≤ Mc ∧ ∀ (M N : ℕ) [NeZero M], 2 * M₁ ∣ M → Nonempty (GKer M N δ Mc)
```

`GKer` (the kernels of the minimiser of the curvature energy and of the propagator of one step, with their bounds), `pin`, `prj` and `side` are in the same file.

| Name | Source | Says |
|---|---|---|
| `LitScalar` | Balaban, CMP 85 (1982), Proposition 2.1, (2.25), p. 610, without gauge field (operator (2.22), average (2.11), constants (2.15)); proof in CMP 89 (1983) | the inverse of the lattice Laplacian plus block average term, and its first differences, decay exponentially, uniformly in the lattice spacing and the volume |
| `LitGauge` | Balaban, Imbrie, Jaffe, CMP 97 (1985), (4.3.1), (4.3.3), (4.4.1), (4.4.2), (7.2.2), (7.2.3); proofs in Balaban, CMP 95 (1984) and 96 (1984) | the same for the minimiser of the curvature energy with given block averages and for the propagator of one step |

In `LitScalar` distances are measured between blocks, in print between points; this changes the constant only.

### What is not claimed
- That the limit is unique. For the form without clauses 6 and 7 one counterterm can have two different limits (proved: `R3.goalNT_two_limits`).
- Which counterterm it is, and how big the mass is. For the form without clauses 6 and 7 there are, for the same `delta0` and `l`, witnesses with a gap as large as one likes (proved: `R3.goalNT_any_mass`). In the proof the counterterm is the one for which the coefficient of the mass term at unit scale is 0; the statement does not say so.
- That the theory is interacting in the sense of scattering, and how far it is from a free one. (A Wick square of a free field would satisfy clause 7 too. Clauses 3 to 5 alone do not exclude a free field: `R3.gaussian_ok`.)
- Anything about general rotations, about other observables than exponentials of the smeared field strength, or about a Wightman theory.
- Anything for strong coupling: the theorem is for `delta0 <= 10^(-399)` and `l` large.

The two printed inputs are hypotheses; they are not proved here.

### Where the steps of the paper are
| Step | Theorem | File in `Paper/` |
|---|---|---|
| the model as an integral over a complex field and compact links | `start` | PaperStartProof |
| the averaging step | `sideEq`, `fibProp` and others | PaperAvProof |
| Lemma 5.1, choices and components | `structBij`, `famUn` | PaperStrcProof, PaperStrSumProof |
| Lemma 6.3, the critical configuration | `minAllHol`, `minF4All` | PaperMinProof, PaperMinfProof |
| Lemma 6.4, irrelevant terms | `irrDecay` | PaperIrrProof |
| Proposition 6.2, the flow without regions, counterterm | `flowHF` | PaperFlowProof |
| Lemmas 6.5 and 6.6, the induction with regions | `regThm` | PaperRegSum |
| Theorem B, the gas formula | `theoremB` | PaperTheoremB |
| Lemmas 8.1, 8.2, residues and ties | `section6E` | PaperSixE |
| Lemma 8.3, determinants (proved; the formal main theorem does not use it) | `lemma63` | PaperLemma63 |
| Lemmas 9.1, 9.2, the energy of the origins and of the labels | `energyOrigins`, `energyFloor` | PaperEnerProof |
| Lemma 9.6 | `lemma76` | PaperLemma76 |
| Theorem C, the price of a removed region | `ptThm`, `kepInt`, `thmCThm`, `priceC` | PaperMain, PaperKepIntProof, PaperPriceProof |
| Lemma 10.1, the conditions of the gas | `goodOfBounds` | PaperGoodOfBounds |
| Theorem A and the mass gap | `theoremA`, `gap_of_theoremA`, `mainThm` | PaperNtThmA, PaperAsm, PaperMain |
| the limit is not empty (Section 11): statements | `GoalNT`, `NonTriv` and the pieces A to E | PaperNTs |
| a function of the averaged links in the exact formula | `intSumU` | PaperNtA, PaperNtB, PaperNtC |
| partition functions up to exp(small volume), one free link, the tilt | `gasBulk`, `unitBulk`, `freeLabel`, `unitTilt` | PaperNtGas, PaperNtUnit, PaperNtFree, PaperNtT |
| the averaged links and the averaged curvature | `avgLow`, `avgForm`, `avgShift` | PaperNtAvg, PaperNtForm, PaperNtMdl |
| the fluctuation of one smeared curvature, uniformly in the lattice spacing | `uniformNT` | PaperNtF, PaperNtG, PaperNtU |
| from the lattice to the limit | `srcCont`, `srcDeriv`, `srcLow`, `limNT` | PaperNtCont, PaperNtDer, PaperNtLow, PaperNtLim |
| what the statements say and do not say | `R2.main_infinite_mass`, `R3.finite_mass`, `R3.old_witness_excluded`, `R3.goalNT_any_mass`, `R3.goalNT_two_limits`, `R3.gaussian_ok`, `R3.theoremA_iff_rate` | PaperRtwo, PaperRthree, PaperRgas |
| the limit is not Gaussian (Section 12): statements and the reduction to one lattice bound | `GoalNG`, `NonGauss`, `KapX0V`, `goalNG_of_kapV` | PaperNGs, PaperNGm, PaperNGv |
| the fourth cumulant passes to the limit; the smooth source | `limNG`, `srcNG` | PaperNGLim, PaperNGSrc |
| from the fourth cumulant to four separated time slabs | `R6.goalSep_of_kapV`, `kapX0V`, `mainThmSep` | PaperRsix, PaperMainSep |
| the twelve pieces of the lattice bound, and their assembly | `kapX0V_of`, `goalNG_skel` | PaperNGlow, PaperNGSkel |
| the positive comparison measure; components are rare | `bulkW`, `cmpOf` | PaperNGBulk, PaperNGCmp |
| the exponent near a plaquette is one smooth function | `nearT`, `l3T` | PaperNGNear, PaperNGTri, PaperNGLthree |
| its derivatives up to order 4 | `l5T` | PaperNGAna, PaperNGRem, PaperNGFiv, PaperNGLfive |
| integration by parts in the unit labels: the core inequality | `boxTail`, `boxIBP`, `coreOf` | PaperNGBox, PaperNGCore |
| the classical fourth order coefficient has a sign, uniformly in the lattice spacing | `l7T` | PaperNGSev |
| from the averaged plaquette angle to the averaged curvature | `coupleT` | PaperNGCpl |

Some module and theorem names keep older numbers (`PaperLemma76`/`lemma76` is Lemma 9.6, `PaperLemma63`/`lemma63` is Lemma 8.3, `PaperS5` is Sections 7 and 10, `PaperSix`/`section6E` is Section 8); the comments use the numbering of the paper in this repository.

The folder `Paper/` belongs to the paper; the other folders are the library (the cluster expansion and the passage to the continuum limit; see the three theorems in `ShipMain.lean`).

## License

Apache 2.0, see `LICENSE`.
