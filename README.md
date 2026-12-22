# The mass gap of the three-dimensional abelian Higgs model

12/21

> Template: the two paragraphs below are a draft for your own wording.

In three Euclidean dimensions the abelian Higgs model (scalar QED in its Higgs phase) is expected to have a mass gap: the gauge field absorbs the massless mode of the scalar field and becomes massive. In the 1980s Bałaban proved the ultraviolet stability of the lattice models, King constructed the continuum and the infinite volume limits, and Bałaban, Imbrie and Jaffe built the renormalisation group meant to give the mass gap; its last steps were announced but never published.

This repository contains a proof that the model has a mass gap when the coupling is small: for a suitable mass counterterm, every continuum limit of the lattice models is reflection positive, its Hamiltonian has a gap above the vacuum, its Hilbert space contains more than the vacuum, and it is not a free field (a truncated four-point function of the curvature at different times is positive). The proof is written as a paper and checked in Lean 4, without hypotheses: the formal proof contains proofs of the two estimates on linear operators that it uses, due to Bałaban (1982) and to Bałaban, Imbrie and Jaffe (1985).

It continues our earlier work on the existence of scalar QED in three dimensions: https://github.com/marikgoldstein/scalar-qed-existence

M. Goldstein and A. Guevara

## Contents

- `mass_gap_abelian_higgs_3d_readable.pdf`: the paper (68 pages). Section 1.5 says what is machine-checked; Section 13 gives the names of the formal statements; Appendix C proves the two linear estimates.
- The Lean 4 proof: the folder `Paper/` follows the paper; `ShipMain.lean` and the folders `ShipBase/`, `GGAP/`, `NewLean/`, `RecB/`, `PJ323E/` are the library (the cluster expansion and the passage to the continuum limit); `Balaban/` holds 28 files of Scott Armstrong's [balaban-lean](https://github.com/scottnarmstrong/balaban-lean), unchanged.
- `LICENSE`: Apache 2.0.

## The formal proof

Lean 4 (v4.35.0-rc2) with Mathlib, pinned in `lean-toolchain`, `lakefile.toml` and `lake-manifest.json`. No other dependency: the 28 files of Scott Armstrong's balaban-lean that are used are included without change (`Balaban/`, Apache License 2.0).
393 files, about 193,600 lines. No `sorry`; the theorems below use the axioms `propext`, `Classical.choice`, `Quot.sound` only.

### Build
    lake exe cache get
    lake build
The build prints the axioms of the main theorems. The warnings of the linter (old names, unused variables) are harmless; no declaration uses `sorry`.

### The model (`GGAP/Goal/`)
A periodic box with `n^3` sites, lattice spacing `delta0 / 5^N`, `n` a multiple of `j 5^N` for an even number `j`. The fields are a modulus `rho >= 0` on the sites, a link field `B` in `(-pi/e, pi/e]`, and integers `m` on the plaquettes whose signed sum over the faces of every cube is 0. The field strength is `F = dB + 2 pi m/e`. The weight is the product over the sites of `rho exp(-(e^2/8) (rho^2 - rho0^2)^2 - (1/2) deltam rho^2)`, over the links of `exp(-(1/2) |exp(i e B) rho' - rho|^2)`, over the plaquettes of `exp(-F^2/2)`, with `e = exp(-l) 5^(-N/2)`, `rho0 = delta0 exp(l) 5^(-N/2)` and the counterterm `deltam`. So the quartic coupling is tied to the charge, and both bare masses are 1 in the length unit of the sources (`R10.lam_tied`, `R10.photon`, `R10.higgs`, `Paper/PaperRten.lean`). Large `l` means weak coupling.

### The main theorem (`Paper/PaperUncond.lean`)

```lean
-- R6.GoalInt unfolded; `Gap (m / δ₀) Z` is the mass gap
theorem PaperLean.mainThmU :
    ∃ δbar : ℝ, 0 < δbar ∧ δbar ≤ (10 : ℝ) ^ (-399 : ℤ) ∧ ∀ δ₀ : ℝ, 0 < δ₀ → δ₀ ≤ δbar →
    ∃ ℓmin : ℝ, ∀ ℓ : ℝ, ℓmin ≤ ℓ →
    ∃ (N₀ j : ℕ) (C m : ℝ) (δm : ℕ → ℕ → ℝ),
      0 < j ∧ Even j ∧ 0 < m ∧ (∀ N n, |δm N n| ≤ C / 5 ^ N) ∧
      ∃ Zlev : ℕ → Source → ℂ,
        (∀ N, N₀ ≤ N → IsLevelLimit δ₀ ℓ δm j N (Zlev N)) ∧
        (∃ Z : Source → ℂ, IsContinuumLimit Zlev Z) ∧
        (∀ Z : Source → ℂ, IsContinuumLimit Zlev Z →
            ReflectionPositive Z ∧ Gap (m / δ₀) Z ∧ NonTriv Z ∧ R6.Kur Z ∧ R6.SepKur Z)
```

It has no hypotheses.

`R6.GoalInt` (`Paper/PaperRsix.lean`): for all small `delta0` and all large `l` there is a counterterm of the size `C / 5^N` (it may depend on the size of the box; `C`, `N0`, `j` and the gap depend on `delta0` and `l`) such that
1. for every number `N >= N0` of steps the lattice model has an infinite volume limit along some sequence of tori,
2. along some subsequence of the `N` these limits converge to a continuum limit, that is, to a functional that is invariant and continuous in time,
3. every continuum limit (every limit of the family of 1 along a subsequence of the `N`) is reflection positive,
4. every continuum limit has a mass gap,
5. every continuum limit is not empty: for some finite sum `a` of exponentials of the smeared field strength at positive times `S(Theta a . a)` is different from `S(Theta a) S(a)`. So the mass is finite and the Hilbert space is not one-dimensional,
6. for every continuum limit the fourth cumulant is positive for some test source `g`: `<Phi(g)^4> > 3 <Phi(g)^2>^2` (`R6.Kur`, in plain words `R6.kur_iff`),
7. for every continuum limit there are four test sources in four disjoint, consecutive time slabs with a positive truncated four-point function: `<x0 x1 x2 x3> - <x0 x1><x2 x3> - <x0 x2><x1 x3> - <x0 x3><x1 x2> > 0` (`R6.SepKur`). So the limit is not a free field, also not at separated points.

Clauses 1 to 3 hold for every counterterm (`R2.free_part`); the content is in clauses 4 to 7. `R10.plain` (`Paper/PaperRten.lean`) is the theorem as one sentence of existence, with the definitions of the limits written out.

To read the statement one needs: the 47 short files of `GGAP/Goal/` (the model and clauses 1 to 4, one definition per file); `NonTriv` in `Paper/PaperNTs.lean` (clause 5); `tay4` and `cum4` in `Paper/PaperNGs.lean`; `GoalWith`, `Kur`, `SepKur` in `Paper/PaperRsix.lean` (clauses 6 and 7).

Clause 7 matters. A free field plus a certain noise that is independent at different points (of Poisson type) satisfies clauses 3 to 6; this is proved (`R6.contact_ok`, `R6.contact_free`, `R6.contact_not_sep`). Clause 7 fails for every functional that is free at different times (`R6.not_sep_of_free`).

The proof has two halves. `PaperLean.mainThmSep (hS : LitScalar) (hG : LitGauge) : R6.GoalInt` (`Paper/PaperMainSep.lean`) derives the theorem from two estimates of Balaban and of Balaban, Imbrie and Jaffe on linear operators; `Unc.litScalar : LitScalar` (`Paper/PaperUnA.lean`) and `LitG.litGauge : LitGauge` (`Paper/PaperUncond.lean`) prove these two estimates, see below. The other forms of the theorem below were first proved with the two estimates as hypotheses, and are quoted in this form; `Paper/PaperUncond.lean` and `Paper/PaperUncondAll.lean` give all of them without hypotheses: `mainThmU_NG : GoalNG`, `mainThmU_NT : GoalNT`, `mainThmU_goal : Higgs3dCurv.GoalStatement`, `mainThmU_sharp : R3.GoalSharp`, `theoremAU : TheoremA`.

`PaperLean.mainThmNG : LitScalar -> LitGauge -> GoalNG` (`Paper/PaperMainNG.lean`, `Paper/PaperNGs.lean`) is the weaker form with «for some source the smeared field does not have a normal law» in place of clauses 6 and 7; it is contained in the new one (`goalNG_of_goalInt`). The theorem without clauses 6 and 7 is `PaperLean.mainThmNT : LitScalar -> LitGauge -> GoalNT` (`Paper/PaperMainNT.lean`); it is contained in both (`goalNT_of_goalNG`, `Paper/PaperNGs.lean`).

Clauses 1 to 4 alone (`Higgs3dCurv.GoalStatement`, the first version of the theorem, `PaperLean.mainThm : LitScalar -> LitGauge -> Higgs3dCurv.GoalStatement`, `Paper/PaperMain.lean`) do not say that the limit is of any interest: they also hold for a badly chosen counterterm that gives an empty limit with infinite mass; this is proved in `Paper/PaperRtwo.lean` (`main_infinite_mass`, `goal_from_infinite_mass`). Clause 5 excludes this. It also follows from clause 7 (`R10.goalInt_iff`, `Paper/PaperRten.lean`), and it is kept because it is easier to read. `GoalNT` contains the first version (`goal_of_goalNT`).

`PaperLean.mainThmSharp : LitScalar -> LitGauge -> R3.GoalSharp` (`Paper/PaperSharp.lean`, `Paper/PaperRthree.lean`) is a sharper form: the numbers `j`, `m`, `C1` depend on `delta0` only, the counterterm is at most `C1 exp(-2 l) / 5^N`, and for EVERY family of infinite volume limits every subsequence has a convergent subsequence, and every limit is invariant under all translations and has the properties 3 to 5. It implies `GoalNT`.

`PaperLean.theoremA : LitScalar -> LitGauge -> TheoremA` (`Paper/PaperNtThmA.lean`) is Theorem A of the paper, the gas expansion of the lattice model, as a theorem of its own. As a statement it is equivalent to a decay of the covariances that is uniform in the lattice spacing (`R3.theoremA_iff_rate`, `Paper/PaperRgas.lean`); the exact formula behind it is `theoremB` with `intThm`.

### The two estimates on linear operators, proved here
They are statements on LINEAR operators on finite tori (`Paper/PaperFine.lean`, lines 82 to 118), uniform in the lattice spacing and in the volume.
| Name | Source | Says | Proved in |
|---|---|---|---|
| `LitScalar` | Balaban, CMP 85 (1982), Proposition 2.1, (2.25), p. 610, without gauge field (operator (2.22), average (2.11), constants (2.15)); proof in CMP 89 (1983) | the inverse of the lattice Laplacian plus a mass term plus a block average term, and its first differences, decay exponentially, with constants that do not depend on the mass | `Unc.litScalar`: the L2 decay `Unc.scL2` from `Balaban.Green.oneScale_blockDecay` (Armstrong), the pointwise bounds from `Unc.scTool` (maximum principle) |
| `LitGauge` | Balaban, Imbrie, Jaffe, CMP 97 (1985), (4.3.1), (4.3.3), (4.4.1), (4.4.2), (7.2.2), (7.2.3); proofs in Balaban, CMP 95 (1984) and 96 (1984) | the same for the minimiser of the curvature energy with given block averages and for the propagator of one step | `LitG.litGauge`: a proof of its own, not the one of the papers. All decay comes from two scalar operators and from three matrices on the unit lattice; no weight meets the non-local gauge condition. The block Poincare inequality is `Balaban.blockPoincare_latticeEnergy` (Armstrong) |
In `LitScalar` distances are measured between blocks, in print between points; this changes the constant only.

### What is not claimed
- That the limits exist without passing to subsequences, or that the continuum limit is unique. For the form without clauses 6 and 7 one counterterm can have two different limits (proved: `R3.goalNT_two_limits`).
- Which counterterm it is, and how big the mass is. For the form without clauses 6 and 7 there are, for the same `delta0` and `l`, witnesses with a gap as large as one likes (proved: `R3.goalNT_any_mass`). In the proof the counterterm is the one for which the coefficient of the mass term at unit scale is 0; the statement does not say so.
- That the theory is interacting in the sense of scattering, and how far it is from a free one. (A Wick square of a free field would satisfy clause 7 too. Clauses 3 to 5 alone do not exclude a free field: `R3.gaussian_ok`.)
- Anything about rotations, also not by 90 degrees, about other observables than exponentials of the smeared field strength, or about a Wightman theory. (Translations: invariance in time is part of the definition of a continuum limit; invariance under all translations is in `R3.GoalSharp`.)
- Other ratios of the two couplings: the quartic coupling is `e^2/8` throughout, so the two bare masses are equal.
- Anything for strong coupling: the theorem is for `delta0 <= deltabar` and `l >= lmin(delta0)`. `deltabar` is at most 10^(-399); neither number is computed.
- The two estimates are proved for the case that is used: no background gauge field, finite tori whose number of unit blocks per side is a multiple of a fixed number, dimension three, block side 5. Not in the generality of the papers.

### Where the steps of the paper are
| Step | Theorem | File in `Paper/` |
|---|---|---|
| the model as an integral over a complex field and compact links | `start` | PaperStartProof |
| the averaging step | `fibProp`, `oneStep` and others | PaperAvProof, PaperOneProof |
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
| the first estimate (Appendix C): reduction to two statements, their proofs | `litScalar_of`, `scL2`, `scTool`, `Unc.litScalar` | PaperUnS, PaperUnL2, PaperUnSc, PaperUnA |
| the second estimate: statements and reduction to pieces | `litGauge_of`, `litGauge_pieces` | PaperUnTop, PaperUnG |
| the average as a mean over lines, Poincare inequalities, two trial fields | `qbF`, `poiM`, `poiT`, `bub0`, `bub1` | PaperUnE |
| weighted energy estimate for all local averages, decay of the two scalar operators | `wEn`, `yDecOf`, `tentDOf` | PaperUnW, PaperUnD |
| coercivity of the gauge fixed form | `coerOf` | PaperUnCo |
| the minimisers: algebra, floors, decay | `ident`, `sol_ex`, `mT_floor`, `Km_floor`, `l2D`, `hExOf_of` | HxA to HxG, HxS |
| the minimisers: pointwise bounds, the clauses of `IsLan` | `ptw`, `lan` | HxP, HxL |
| the propagators of one step | `LitG.floor`, `cExOf` | PaperUnA, PaperUnCx |
| the main theorem and Theorem A without hypotheses | `mainThmU`, `theoremAU`, `mainThmU_sharp` | PaperUncond, PaperUncondAll |
| what the main theorem says, in one sentence; clause 7 contains clause 5; the parameters of the model | `R10.plain`, `R10.goalInt_iff`, `R10.lam_tied` | PaperRten |
| what the statements say and do not say | `R2.main_infinite_mass`, `R3.finite_mass`, `R3.old_witness_excluded`, `R3.goalNT_any_mass`, `R3.goalNT_two_limits`, `R3.gaussian_ok`, `R3.theoremA_iff_rate` | PaperRtwo, PaperRthree, PaperRgas |

Some module and theorem names keep older numbers (`PaperLemma76`/`lemma76` is Lemma 9.6, `PaperLemma63`/`lemma63` is Lemma 8.3, `PaperS5` is Sections 7 and 10, `PaperSix`/`section6E` is Section 8); the comments use the numbering of the paper in this repository.

The folder `Paper/` belongs to the paper; the folder `Balaban/` holds the files of balaban-lean (see `Balaban/README.md`); the other folders are the library (the cluster expansion and the passage to the continuum limit; see the three theorems in `ShipMain.lean`).

Some comments call statements open that are proved in a later file. No statement is open.

## Licence

The whole package is under the Apache License 2.0. `LICENSE` is for the files of this project, copyright 2026 the authors of the package. `Balaban/` contains 28 files of balaban-lean, copyright 2026 Scott Armstrong, without change, under his copy of the same licence (`Balaban/LICENSE`).
