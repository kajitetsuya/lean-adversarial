# Credits

Copyright 2026 Tetsuya Kaji. The source headers identify this copyright and the Apache-2.0 license.

The library builds on [Lean 4](https://github.com/leanprover/lean4) and [Mathlib](https://github.com/leanprover-community/mathlib4). The package manifest pins the Mathlib revision and the other packages that Lake fetches.

It imports the library [`lean-empirical-process`](https://github.com/kajitetsuya/lean-empirical-process) (`EmpiricalProcess`), version 0.1.0, for the empirical process theory it uses: outer integrals and outer probability, weak convergence of nonmeasurable maps, bracketing numbers and the bracketing maximal inequality in the Bernstein "norm", consistency and rates of convergence of M-estimators and sieved M-estimators, a Hellinger bound for mixtures, and the central limit theorem in ℝᵏ.

The pointwise Bernstein inequalities of `Adversarial/BernsteinScalar.lean` are carried over from the author's library [`lean-hellinger`](https://github.com/kajitetsuya/lean-hellinger), version 0.2.0; the docstrings name the source file of each. The tail-power condition (T) and the method of the two-sided Bernstein bounds built on these inequalities (item 6 of [`docs/Deviations.md`](docs/Deviations.md)) come from Tetsuya Kaji (2026), "The Hellinger bounds on the Kullback–Leibler divergence and the Bernstein norm," *The Japanese Economic Review* 77(2), 333–354, <https://doi.org/10.1007/s42973-026-00243-x>, which that library formalizes.

The formalized results are those of Tetsuya Kaji, Elena Manresa and Guillaume Pouliot, "An Adversarial Approach to Structural Estimation", *Econometrica* 91(6) (2023), 2041–2063, <https://doi.org/10.3982/ECTA18707>. The statements follow the arXiv version, arXiv:2007.06169v2 (2022), <https://arxiv.org/abs/2007.06169v2>, chosen as the basis because it contains the most general versions of the results. The documentation gives locators in the Econometrica version first and in arXiv v2 second; Lean names and the module docstrings follow arXiv v2 numbering. The paper is not redistributed here. The module docstrings give result-level attributions for the paper and for the results taken from other publications.

The approximation of smooth functions by neural networks, called L1 in the module docstrings, follows Benedikt Bauer and Michael Kohler, "On deep learning as a remedy for the curse of dimensionality in nonparametric regression", *Annals of Statistics* 47 (2019), 2261–2285, and its Supplement A.
