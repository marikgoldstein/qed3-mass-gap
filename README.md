# The mass gap of the three-dimensional abelian Higgs model

This repository provides a proof of the mass gap in scalar QED3 (abelian Higgs model),

```math
S(A,\phi)=\int_{\mathbb R^3}\Big[\tfrac14F_{\mu\nu}F_{\mu\nu}+\tfrac12\big\lvert(\partial_\mu+ieA_\mu)\phi\big\rvert^2+\tfrac12m^2\lvert\phi\rvert^2+\lambda\lvert\phi\rvert^4\Big]\,dx,
```

through the Higgs mechanism. It complements our previous proof of existence of the theory in both the Higgs (m² < 0) and Coulomb (m² > 0) phases, see https://github.com/marikgoldstein/scalar-qed-existence

More precisely, for a family of Villain lattice models, we demonstrate and unconditionally formalize the following: 

- they have infinite volume limits, and these have a continuum limit along a subsequence;
- every continuum limit has a mass gap `μ > 0`;
- every continuum limit is reflection positive;
- every continuum limit is non-trivial: its Hilbert space contains more than the vacuum;
- no continuum limit is a free field: a truncated four-point function of the field strength at four different times is positive, and so is the fourth cumulant of a smeared field strength.

Statements 1 and 3 are borrowed from the existence proof but formalized here. The proof holds in a window deep in the Higgs phase, where `e⁴` is small compared with `−m²`, for any fixed ratio `λ/e²`.

The precise statements of the theorems are found in `lean/README.md` (`RK.mainThmK`) and in Theorem 1.1 of the paper. For instance, the mass gap statement is:

```lean
/-- Mass gap μ: |S(Θa · τ_t b) - S(Θa) S(b)|² ≤ exp(-2 μ t) · S(Θa · a) · S(Θb · b). -/
def Gap (μ : ℝ) (Z : Source → ℂ) : Prop :=
  ∀ a b : Elt, a.IsPos → b.IsPos → ∀ t : ℝ, 0 ≤ t →
    ‖SformShift Z t a b - Sbar Z a * Sval Z b‖ ^ 2
      ≤ Real.exp (-2 * μ * t) * (Sform Z a a).re * (Sform Z b b).re
```

The proof is written as a paper and checked in [Lean 4](https://lean-lang.org/), without hypotheses: the formal proof contains proofs of the two estimates on linear operators that it uses, due to Bałaban (1982) and to Bałaban, Imbrie and Jaffe (1985). Bałaban, Brydges, Imbrie and Jaffe had proven a mass gap on the lattice of spacing one (Ann. Phys. 158, 1984).

M. Goldstein and A. Guevara

## Contents

- `paper/`: the paper, `mass_gap_abelian_higgs_3d.pdf`.
- `lean/`: the proof in Lean 4 (v4.35.0-rc2, with [Mathlib](https://mathlib.org/)): 396 files, about 194,300 lines, no `sorry`, only the axioms `propext`, `Classical.choice` and `Quot.sound`. To build
  
    `cd lean && lake exe cache get && lake build`. 

## Libraries

This repository borrows from two libraries:

- our [scalar-qed-existence](https://github.com/marikgoldstein/scalar-qed-existence): formalized the relevant properties of the Higgs existence paper;
- Scott Armstrong's [balaban-lean](https://github.com/scottnarmstrong/balaban-lean)

*Note: In contrast, the proof manuscript on the existence of the Coulomb phase has NOT been formalized. Please get in touch if you'd like to help!*

## What is not claimed

- That the continuum limit is unique, or that the limits exist without passing to subsequences (we think this is not hard to prove)
- how large the mass gap is (we don't know how to address this)
- That the theory is interacting in the sense of scattering (haven't tried)
- Strong coupling, in particular what happens at phase transition, or a ratio `λ/e²` that goes to 0 or infinity. 

Is the theory actually scalar QED3? It is not shown that the limit is actually the standard abelian Higgs action. One can convince oneself this is the case by running lattice simulations at e.g. couplings e² = 0.25, 0.5 , 1 with unit mass ratio, with finer and finer spacing, and comparing with the expected 1-loop perturbation theory. 4pt function matches up to a remainder of -0.069(10) × e⁴ (the expected size of the next correction). However, we note this is outside the window defined above.

`lean/README.md` says each point precisely, with the Lean statements that show it.

## License

The whole package is under the Apache License 2.0. `LICENSE` is for the files of this project, copyright 2026 the authors of the package. `lean/Balaban/` contains 28 files of balaban-lean, copyright 2026 Scott Armstrong, without change, under his copy of the same license (`lean/Balaban/LICENSE`).

## Models 

The main arguments were devised through various workflows orchestrating Opus 5.5 and Fable 5.2 agents. The formalization and coding more generally was carried out with the help of Claude (Opus 5.5) , Gemini (Neon, Carbon), Astra (6.2-6.3) and Sol models.

## Acknowledgements

We thank Ed Witten for insightful comments on the physics of scalar QED and its existence. We acknowledge the support of the Flatiron Institute, the Anthropic AI for Science program and Gemini Academic program through computing resources. We additionally thank Huehue for initiating the collaboration.
