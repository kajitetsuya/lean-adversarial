# Adversarial

A Lean 4 library that formalizes the statistical theory of the adversarial estimator, built on [Mathlib](https://github.com/leanprover-community/mathlib4) and [lean-empirical-process](https://github.com/kajitetsuya/lean-empirical-process).
It formalizes results of Tetsuya Kaji, Elena Manresa, and Guillaume Pouliot, "An Adversarial Approach to Structural Estimation", *Econometrica* 91(6), 2023, 2041–2063, <https://doi.org/10.3982/ECTA18707>.
The statements follow the arXiv version, [arXiv:2007.06169v2](https://arxiv.org/abs/2007.06169v2) (16 February 2022), chosen as the basis because it contains the most general versions of the results; the Econometrica article itself refers the reader to that version for more general results (p. 2056).
Locators in this repository give the Econometrica numbering first and the arXiv v2 numbering second; the module documentation uses arXiv v2 numbering, and "the paper" and "the printed statement" refer to the arXiv v2 text.
In Econometrica numbering, the formalized results correspond to Section 4 except Section 4.4, the proofs in the Appendix, and Sections S.2 and S.3 of the Supplement. They are proved in their arXiv v2 form. The Econometrica statements are mostly the case n/m → 0 under stronger smoothness conditions, and the library does not derive the arXiv v2 hypotheses from the Econometrica ones.
It also covers Theorem 2′ and Proposition S.4 of arXiv v2, which have no numbered counterpart in the Econometrica version; Section S.1 of the Econometrica Supplement discusses the subject of Proposition S.4 informally, under different conditions.
In arXiv v2 numbering, the coverage is Section 4 except Sections 4.2.2 and 4.4, Appendix A, and Sections S.1, S.2, and S.4 of the Online Appendix.

The library covers consistency of the generator, rates of convergence for the generator and the discriminator, the asymptotic distribution and efficiency of the generator, the logistic discriminator, neural network discriminators, and the approximation theorem of Bauer and Kohler (2019) for neural networks, in the form that the paper uses.
Examples in a Gaussian location model show that the hypotheses of the main results can hold together.
It has 61 modules.
Every proof is checked by the Lean kernel, and every declaration depends only on the axioms `propext`, `Classical.choice`, and `Quot.sound`.

## Three places to start

Each entry point has a worked example under [`Adversarial/Examples/`](Adversarial/Examples) that applies it to the Gaussian location model.

| Result | Declaration | Example |
| --- | --- | --- |
| Consistency of the generator (Theorem 1, p. 2057; arXiv v2 p. 24) | `Adversarial.Setting.consistency` | [`GaussianConsistency.lean`](Adversarial/Examples/GaussianConsistency.lean): the generator is consistent when the discriminator is the oracle |
| Asymptotic distribution of the generator (Theorem 3, p. 2060; arXiv v2 p. 31) | `Adversarial.Setting.normality` | [`GaussianNormality.lean`](Adversarial/Examples/GaussianNormality.lean): the limit law N(0, 2) of the generator, attaining the bound (1 + κ)I⁻¹ of Corollary 4 in its arXiv v2 form, with n/m → κ = 1 |
| Rate of convergence of the discriminator (Theorem S.1, Supplement Section S.2.1; arXiv v2 p. 51) | `Adversarial.Setting.discriminator_rate` | [`GaussianSieve.lean`](Adversarial/Examples/GaussianSieve.lean): the rate of a logistic sieve discriminator |

The [result map](docs/Results.md) lists the principal results with their Lean names, their relationship to the source statements, and their hypotheses.
[Deviations, corrections, and open hypotheses](docs/Deviations.md) records where the Lean statements differ from the printed paper and why.
Upgrading from an earlier version? The [migration guide](docs/Changes.md) lists the new pins and the removed, renamed, and changed declarations.

## Build and verify

Install [Lean through elan](https://github.com/leanprover/elan), then clone the repository and run these commands:

```sh
git clone https://github.com/kajitetsuya/lean-adversarial.git
cd lean-adversarial
lake exe cache get
lake build
lake env lean scripts/AxiomAudit.lean
```

`lake exe cache get` downloads compiled Mathlib files.
lean-empirical-process publishes no compiled files, so `lake build` also compiles from source the 247 modules of that library that `Adversarial` imports.
Lake also downloads lean-stochastic-limit, which lean-empirical-process requires, but `Adversarial` does not use it and `lake build` does not compile it.
The last command visits every declaration of the library, private and generated ones included, and fails unless the axioms they depend on are among the three above.

The toolchain is Lean `4.37.1`, Mathlib is pinned to commit `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`, and lean-empirical-process to its release `v0.3.0` (commit `aa2dc05f7c4aa2c8715e90c4b5a2fc324dcfa845`), in `lake-manifest.json`.
A project that depends on this package must use the same Mathlib commit.
To depend on it, add this to the project's `lakefile.toml`:

```toml
[[require]]
name = "adversarial"
git = "https://github.com/kajitetsuya/lean-adversarial.git"
rev = "v0.3.0"
```

To use the library, import the root module:

```lean
import Adversarial

open Adversarial

#check @Setting.consistency
#check @Setting.normality
#check @Setting.discriminator_rate
```

## Scope and status

Statements follow arXiv:2007.06169v2, and locators give the Econometrica numbering first, as stated at the top of this file.
Some printed statements needed a qualification or a repair, and some hypotheses are stated in a different form; [Deviations, corrections, and open hypotheses](docs/Deviations.md) lists each of them, with notes on each principal result, the inputs that remain explicit hypotheses, the deferred items, and the conventions used throughout.

Not formalized (Econometrica numbering, which here agrees with arXiv v2 except where marked): Section 4.4; the limit law of Theorem 3 when τ depends on n; an example of Theorem S.2 or of Proposition S.3 with a sieve shown to satisfy their hypotheses in a concrete model; in Proposition S.4 (arXiv v2 only), the derivation of the linearization from the paper's conditions and the limit theorem for simulated method of moments, which is cited; in Section 4.2.1, the derivation of the two equicontinuity conditions; the simulations of Section 3; and the empirical application of Section 5 of arXiv v2 (arXiv v2 only).

A result that the library uses but does not prove is never an axiom.
The results of lean-empirical-process that the proofs need are imported and applied as theorems, and the form of Theorem 3 of Bauer and Kohler (2019) that the paper uses (without its bound c₃₀) is proved in the library.
Every input that a theorem does not prove appears as a named hypothesis, so the type of a theorem shows everything it assumes.

## How the library was produced

I directed the formalization, selected the results, and set the proof standard.
AI coding agents from Anthropic and OpenAI wrote the Lean code.
The development process included separate agent reviews comparing formal statements with their sources.
The release audit checks the axioms used by the library and its examples, including private and generated declarations.

Lean checks proofs against their formal statements.
The accuracy of the translation from each mathematical source is a separate judgment.
The result map and accompanying notes document the scope of the formalizations and their departures from the source statements.

## Citation and license

Citation metadata is in [CITATION.cff](CITATION.cff).
Version `0.3.0` is released under [Apache-2.0](LICENSE); see also [CREDITS.md](CREDITS.md).
