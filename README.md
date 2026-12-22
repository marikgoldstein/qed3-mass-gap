# The mass gap of the three-dimensional abelian Higgs model

This repository provides a proof of the mass gap in scalar QED3,

```math
S(A,\phi)=\int_{\mathbb R^3}\Big[\tfrac14F_{\mu\nu}F_{\mu\nu}+\tfrac12\big\lvert(\partial_\mu+ieA_\mu)\phi\big\rvert^2+\tfrac12m^2\lvert\phi\rvert^2+\lambda\lvert\phi\rvert^4\Big]\,dx,
```

through the Higgs mechanism. It complements our previous proof of existence of the theory in both the Higgs (m² < 0) and Coulomb (m² > 0) phases, see https://github.com/marikgoldstein/scalar-qed-existence

More precisely, for a family of Villain lattice models, we demonstrate and unconditionally formalize the following: 

- they have infinite volume limits, and these have a continuum limit along a subsequence;
- every continuum limit has a mass gap `m/δ₀ > 0`;
- every continuum limit is reflection positive;
- every continuum limit is non-trivial: its Hilbert space contains more than the vacuum;
- no continuum limit is a free field: a truncated four-point function of the field strength at four different times is positive, and so is the fourth cumulant of a smeared field strength.

The precise statements of the theorems are found in `lean/README.md` (the main theorem is `PaperLean.mainThmU`, in `lean/Paper/PaperUncond.lean`) and in Theorem 1.1 of the paper. For instance, the mass gap reads (`lean/GGAP/Goal/Gap.lean`):

```lean
/-- Mass gap μ: |S(Θa · τ_t b) - S(Θa) S(b)|² ≤ exp(-2 μ t) · S(Θa · a) · S(Θb · b). -/
def Gap (μ : ℝ) (Z : Source → ℂ) : Prop :=
  ∀ a b : Elt, a.IsPos → b.IsPos → ∀ t : ℝ, 0 ≤ t →
    ‖SformShift Z t a b - Sbar Z a * Sval Z b‖ ^ 2
      ≤ Real.exp (-2 * μ * t) * (Sform Z a a).re * (Sform Z b b).re
```
In particular we study the window

```math
0 \lt \delta_0 \le \bar\delta,\qquad 0 \lt e \le e_*(\delta_0),\qquad \lambda = e^2/8
```

where `δ₀` is the unit of length, `e` the charge and `λ` the quartic coupling: weak coupling, and the photon and the Higgs particle have the same bare mass. The thresholds `δ̄ ≤ 10⁻³⁹⁹` and `e*(δ₀)` are not computed.

The proof is written as a paper and checked in Lean 4, without hypotheses: the formal proof contains proofs of the two estimates on linear operators that it uses, due to Bałaban (1982) and to Bałaban, Imbrie and Jaffe (1985). Bałaban, Brydges, Imbrie and Jaffe had proven a mass gap on the lattice of spacing one (Ann. Phys. 158, 1984).

M. Goldstein and A. Guevara

## Contents

- `paper/`: the paper, `mass_gap_abelian_higgs_3d.pdf`.
- `lean/`: the proof in Lean 4 (v4.35.0-rc2, with Mathlib): 393 files, about 193,600 lines, no `sorry`, only the axioms `propext`, `Classical.choice` and `Quot.sound`. Build with `cd lean && lake exe cache get && lake build`. `lean/README.md` states the theorem in Lean and maps the paper to the files.

## Libraries

This repository borrows from two libraries:

- our [scalar-qed-existence](https://github.com/marikgoldstein/scalar-qed-existence): formalized the relevant properties of the Higgs existence paper;
- Scott Armstrong's [balaban-lean](https://github.com/scottnarmstrong/balaban-lean)

*Note: In contrast, the proof manuscript on the existence of the Coulomb phase has NOT been formalized. Please get in touch if you'd like to help!*

## What is not claimed

- That the continuum limit is unique, or that the limits exist without passing to subsequences (we think this is not hard to prove)
- how large the mass gap is (we don't know how to address this)
- That the theory is interacting in the sense of scattering (haven't tried)
- Other ratios of the couplings or strong coupling, in particular what happens at phase transition. 

Is the theory actually scalar QED3? It is not shown that the limit is actually the standard abelian Higgs action. One can convince oneself this is the case by running lattice simulations at e.g. couplings e² = 0.25, 0.5 , 1 with unit mass ratio, with finer and finer spacing, and comparing with the expected 1-loop perturbation theory. 4pt function matches up to a remainder of -0.069(10) × e⁴ (the expected size of the next correction). However, we note this is outside the window defined above.

`lean/README.md` says each point precisely, with the Lean statements that show it.

## License

The whole package is under the Apache License 2.0. `LICENSE` is for the files of this project, copyright 2026 the authors of the package. `lean/Balaban/` contains 28 files of balaban-lean, copyright 2026 Scott Armstrong, without change, under his copy of the same license (`lean/Balaban/LICENSE`).

## Acknowledgements

We thank the Flatiron Institute, the Anthropic AI for Science program and Gemini Academic program for various computing resources. We additionally thank Huehue for initiating the collaboration.
