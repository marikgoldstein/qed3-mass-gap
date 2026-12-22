# The Lean proof

Lean 4 (v4.35.0-rc2) with Mathlib, pinned in `lean-toolchain`, `lakefile.toml` and `lake-manifest.json`. No other dependency: the 28 files of Scott Armstrong's [balaban-lean](https://github.com/scottnarmstrong/balaban-lean) that are used are included without change (`Balaban/`, Apache License 2.0).
396 files, about 194,300 lines. No `sorry`; the theorems below use the axioms `propext`, `Classical.choice`, `Quot.sound` only.

## Build
    lake exe cache get
    lake build
The build prints the axioms of the main theorems. The warnings of the linter (old names, unused variables) are harmless; no declaration uses `sorry`.

## The model (`GGAP/Goal/`)
A periodic box with `n^3` sites, lattice spacing `delta0 / 5^N`, `n` a multiple of `j 5^N` for an even number `j`. The fields are a modulus `rho >= 0` on the sites, a link field `B` in `(-pi/e, pi/e]`, and integers `m` on the plaquettes whose signed sum over the faces of every cube is 0. The field strength is `F = dB + 2 pi m/e`. The weight is the product over the sites of `rho exp(-lambda (rho^2 - rho0^2)^2 - (1/2) deltam rho^2)`, over the links of `exp(-(1/2) |exp(i e B) rho' - rho|^2)`, over the plaquettes of `exp(-F^2/2)`, with the charge `e = exp(-l) 5^(-N/2)`, the quartic coupling `lambda = kappa e^2`, `rho0 = delta0 exp(l) 5^(-N/2)` and the counterterm `deltam`. **The ratio `kappa` is an arbitrary fixed positive number.** In the length unit of the sources the bare mass of the vector field is 1 and the square of the bare mass of the scalar field is `8 kappa` (`RK.masses`), so every ratio of the two bare masses occurs. Large `l` means weak coupling: in the length unit of the sources the square of the charge is `e^2/(delta0 5^(-N)) = exp(-2l)/delta0`, and the quartic coupling is `kappa` times this number. `RK.mainThmK_couplings` is the theorem in these terms: for every `kappa` and every small `delta0` there is a number `E > 0` such that all charges up to `E`, in this unit, are covered. It says the same as the main theorem (`RK.goalK_couplings`).

In the files the ratio is the number `lamR` of the class `LamR` (`GGAP/Goal/LamR.lean`). A definition or a theorem with `[LamR]` in its head, or below a line `variable [LamR]`, may depend on the ratio, and such a theorem holds for every ratio. `Paper/PaperKappa.lean` writes the ratio out. (In the comments of the other files the letter `κ` often stands for a height, a number of steps.)

## The main theorem (`Paper/PaperKappa.lean`)

```lean
theorem RK.mainThmK : ∀ κ : ℝ, 0 < κ → RK.GoalK κ
```

It has no hypotheses.

`RK.GoalK κ`, for the model with `lambda = kappa e^2`: for all small `delta0` and all large `l` there is a counterterm of the size `C / 5^N` (it may depend on the size of the box; `C`, `N0`, `j` and the gap depend on `delta0` and `l`) such that
1. for every number `N >= N0` of steps the lattice model has an infinite volume limit along some sequence of tori,
2. along some subsequence of the `N` these limits converge to a continuum limit, that is, to a functional that is invariant and continuous in time,
3. every continuum limit (every limit of the family of 1 along a subsequence of the `N`) is reflection positive,
4. every continuum limit has a mass gap,
5. every continuum limit is not empty: for some finite sum `a` of exponentials of the smeared field strength at positive times `S(Theta a . a)` is different from `S(Theta a) S(a)`. So the mass is finite and the Hilbert space is not one-dimensional,
6. for every continuum limit the fourth cumulant is positive for some test source `g`: `<Phi(g)^4> > 3 <Phi(g)^2>^2` (`R6.Kur`, in plain words `R6.kur_iff`),
7. for every continuum limit there are four test sources in four disjoint, consecutive time slabs with a positive truncated four-point function: `<x0 x1 x2 x3> - <x0 x1><x2 x3> - <x0 x2><x1 x3> - <x0 x3><x1 x2> > 0` (`R6.SepKur`). So the limit is not a free field, also not at separated points.

The number `kappa` is fixed before everything else: how small `delta0` and how large `l` must be, the counterterm and the gap may depend on it.

Clauses 1 to 3 hold for every counterterm (`R2.free_part`); the content is in clauses 4 to 7. `RK.plainK` is what the theorem says about one continuum limit, as one sentence of existence, with the definitions of the limits written out.

`RK.GoalK κ` is the statement `R6.GoalInt` (`Paper/PaperRsix.lean`) with the ratio written out (`RK.goalK_iff`), and `PaperLean.mainThmU : R6.GoalInt` (`Paper/PaperUncond.lean`) is its proof. An earlier version of this repository had the fixed ratio `lambda = e^2/8`, for which the two bare masses are equal. Its statement is `RK.GoalOld`; for `kappa = 1/8` the new statement is the old one (`RK.goalK_eighth`, `RK.mainThmOld`).

To read the statement one needs: the first part of `Paper/PaperKappa.lean`, up to `mainThmK`; 42 of the 48 short files of `GGAP/Goal/` (the model and clauses 1 to 4, one definition per file; `PaperKappa` takes the place of `Lamf`, `LamR`, `ZboxNZ`, `Zbox`, `IsLevelLimit`, `GoalStatement`); `NonTriv` in `Paper/PaperNTs.lean` (clause 5); `tay4` and `cum4` in `Paper/PaperNGs.lean`; `Kur`, `SepKur` in `Paper/PaperRsix.lean` (clauses 6 and 7).

Clause 7 matters. A free field plus a certain noise that is independent at different points (of Poisson type) satisfies clauses 3 to 6; this is proved (`R6.contact_ok`, `R6.contact_free`, `R6.contact_not_sep`). Clause 7 fails for every functional that is free at different times (`R6.not_sep_of_free`).

The proof has two halves. `PaperLean.mainThmSep (hS : LitScalar) (hG : LitGauge) : R6.GoalInt` (`Paper/PaperMainSep.lean`) derives the theorem from two estimates of Balaban and of Balaban, Imbrie and Jaffe on linear operators; `Unc.litScalar : LitScalar` (`Paper/PaperUnA.lean`) and `LitG.litGauge : LitGauge` (`Paper/PaperUncond.lean`) prove these two estimates. The other forms of the theorem below were first proved with the two estimates as hypotheses, and are quoted in this form; `Paper/PaperUncond.lean` and `Paper/PaperUncondAll.lean` give all of them without hypotheses: `mainThmU_NG : GoalNG`, `mainThmU_NT : GoalNT`, `mainThmU_goal : Higgs3dCurv.GoalStatement`, `mainThmU_sharp : R3.GoalSharp`, `theoremAU : TheoremA`. All of them hold for every ratio; `RK.mainThmK_NT`, `RK.mainThmK_sharp` and `RK.theoremAK` give three of them for a given number `κ`.

Where the ratio enters: in the potential and its derivatives, and then through two numbers (`Paper/PaperLam.lean`). The lower bounds of the energy have the factor `lamLo = min 1 (8 kappa)`; the constants of the critical configuration are chosen so small that `lamHi = max 1 (8 kappa)` times the size of the fields is small (`MinC`, field `c₀_lam`). They are chosen after the ratio, and `deltabar` after them. The two linear estimates do not contain the ratio. The fourth order coefficient has its sign for every ratio (`l7T`). `PaperLam` also teaches the tactic `positivity` that the three numbers are positive; the kernel checks the proofs that it makes like all others.

`PaperLean.mainThmNG : LitScalar -> LitGauge -> GoalNG` (`Paper/PaperMainNG.lean`, `Paper/PaperNGs.lean`) is the weaker form with «for some source the smeared field does not have a normal law» in place of clauses 6 and 7; it is contained in the new one (`goalNG_of_goalInt`). The theorem without clauses 6 and 7 is `PaperLean.mainThmNT : LitScalar -> LitGauge -> GoalNT` (`Paper/PaperMainNT.lean`); it is contained in both (`goalNT_of_goalNG`, `Paper/PaperNGs.lean`).

Clauses 1 to 4 alone (`Higgs3dCurv.GoalStatement`, the first version of the theorem, `PaperLean.mainThm : LitScalar -> LitGauge -> Higgs3dCurv.GoalStatement`, `Paper/PaperMain.lean`) do not say that the limit is of any interest: they also hold for a badly chosen counterterm that gives an empty limit with infinite mass; this is proved in `Paper/PaperRtwo.lean` (`main_infinite_mass`, `goal_from_infinite_mass`). Clause 5 excludes this. It also follows from clause 7 (`R10.goalInt_iff`, `Paper/PaperRten.lean`), and it is kept because it is easier to read. `GoalNT` contains the first version (`goal_of_goalNT`).

`PaperLean.mainThmSharp : LitScalar -> LitGauge -> R3.GoalSharp` (`Paper/PaperSharp.lean`, `Paper/PaperRthree.lean`) is a sharper form: the numbers `j`, `m`, `C1` depend on `delta0` and `kappa` only, the counterterm is at most `C1 exp(-2 l) / 5^N`, and for EVERY family of infinite volume limits every subsequence has a convergent subsequence, and every limit is invariant under all translations and has the properties 3 to 5. It implies `GoalNT`.

`PaperLean.theoremA : LitScalar -> LitGauge -> TheoremA` (`Paper/PaperNtThmA.lean`) is Theorem A of the paper, the gas expansion of the lattice model, as a theorem of its own. As a statement it is equivalent to a decay of the covariances that is uniform in the lattice spacing (`R3.theoremA_iff_rate`, `Paper/PaperRgas.lean`); the exact formula behind it is `theoremB` with `intThm`.

## What is not claimed
- That the limits exist without passing to subsequences, or that the continuum limit is unique. For the form without clauses 6 and 7 one counterterm can have two different limits (proved: `R3.goalNT_two_limits`).
- Which counterterm it is, and how big the mass is. For the form without clauses 6 and 7 there are, for the same `delta0` and `l`, witnesses with a gap as large as one likes (proved: `R3.goalNT_any_mass`). In the proof the counterterm is the one for which the coefficient of the mass term at unit scale is 0; the statement does not say so.
- Anything about the ratio of the physical masses. `8 kappa` is the ratio of the squares of the BARE masses.
- That the theory is interacting in the sense of scattering, and how far it is from a free one. (A Wick square of a free field would satisfy clause 7 too. Clauses 3 to 5 alone do not exclude a free field: `R3.gaussian_ok`.)
- Anything about rotations, also not by 90 degrees, about other observables than exponentials of the smeared field strength, or about a Wightman theory. (Translations: invariance in time is part of the definition of a continuum limit; invariance under all translations is in `R3.GoalSharp`.)
- Uniformity in the ratio: `deltabar`, `lmin`, the counterterm and the gap may depend on `kappa`. Nothing is said about `kappa -> 0` or `kappa -> infinity`, or about a ratio that varies with the charge or with `N`.
- Anything for strong coupling: the theorem is for `delta0 <= deltabar(kappa)` and `l >= lmin(kappa, delta0)`. `deltabar(kappa)` is at most 10^(-399) for every `kappa`; neither number is computed.
- The two estimates are proved for the case that is used: no background gauge field, finite tori whose number of unit blocks per side is a multiple of a fixed number, dimension three, block side 5. Not in the generality of the papers.

## Where the steps of the paper are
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
| Lemmas 9.1, 9.2, the energy of the origins and of the labels: for the potential with the coefficient `e^2/8`; for the ratio `kappa`, with the factor `lamLo` | `energyOrigins`, `energyFloor`; `EwP.En_le`, `EwP.orig`, `EwP.flr` | PaperEnerProof; PaperEnlProof |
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
| the ratio of the couplings in the lower bounds and in the conditions of smallness | `lamLo`, `lamHi`, `MinC.lam_le` | PaperLam, PaperMini |
| the main theorem and Theorem A with the ratio written out; the ratio 1/8; the two bare masses | `RK.mainThmK`, `RK.mainThmK_couplings`, `RK.theoremAK`, `RK.goalK_eighth`, `RK.masses` | PaperKappa |
| what the main theorem says, in one sentence; clause 7 contains clause 5; the parameters of the model | `R10.plain`, `R10.goalInt_iff`, `R10.lam_ratio` | PaperRten |
| what the statements say and do not say | `R2.main_infinite_mass`, `R3.finite_mass`, `R3.old_witness_excluded`, `R3.goalNT_any_mass`, `R3.goalNT_two_limits`, `R3.gaussian_ok`, `R3.theoremA_iff_rate` | PaperRtwo, PaperRthree, PaperRgas |

Some module and theorem names keep older numbers (`PaperLemma76`/`lemma76` is Lemma 9.6, `PaperLemma63`/`lemma63` is Lemma 8.3, `PaperS5` is Sections 7 and 10, `PaperSix`/`section6E` is Section 8); the comments use the numbering of the paper in this repository.

The folder `Paper/` belongs to the paper; the folder `Balaban/` holds the files of balaban-lean (see `Balaban/README.md`); the other folders are the library (the cluster expansion and the passage to the continuum limit; see the three theorems in `ShipMain.lean`).

Some comments call statements open that are proved in a later file. No statement is open.
