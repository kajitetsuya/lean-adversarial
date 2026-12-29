/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/

import Adversarial.NeuralApproximation.Defs
import Adversarial.NeuralApproximation.Taylor
import Adversarial.NeuralApproximation.RidgePowers
import Adversarial.NeuralApproximation.PolynomialNetwork
import Adversarial.NeuralApproximation.CubeNetwork
import Adversarial.NeuralApproximation.SmoothFunction
import Adversarial.Discriminator
import Adversarial.Distance
import Adversarial.Criterion
import Adversarial.LogRatio
import Adversarial.Setting
import Adversarial.TailCondition
import Adversarial.TailBernstein
import Adversarial.HellingerMetric
import Adversarial.Consistency
import Adversarial.PseudoCriterion
import Adversarial.OuterProbability
import Adversarial.DiscBracketing
import Adversarial.DiscriminatorRate
import Adversarial.CriterionRate
import Adversarial.InvertedHellinger
import Adversarial.GeneratorModulus
import Adversarial.GeneratorRate
import Adversarial.LocalAsymptotics
import Adversarial.TwoSampleCLT
import Adversarial.Normality
import Adversarial.Efficiency
import Adversarial.NormalitySubset
import Adversarial.LocalExpansion
import Adversarial.IntegralTaylor
import Adversarial.SmoothExpansion
import Adversarial.SqrtTaylor
import Adversarial.DQMExpansion
import Adversarial.ParamBracketing
import Adversarial.SparseNetwork
import Adversarial.HierNet
import Adversarial.NeuralRate
import Adversarial.RemEntropy
import Adversarial.UniformRemainder
import Adversarial.NeuralApproximation.Discriminator
import Adversarial.NeuralApproximation.HierarchicalModel
import Adversarial.NeuralApproximation.Sigmoid
import Adversarial.CorrectSpecification
import Adversarial.GlivenkoCantelli
import Adversarial.MixtureDQM
import Adversarial.LogisticSMM
import Adversarial.LogisticOrth
import Adversarial.LogisticSieve
import Adversarial.Examples.GaussianLocation
import Adversarial.Examples.GaussianConsistency
import Adversarial.Examples.GaussianRate
import Adversarial.Examples.GaussianEuclid
import Adversarial.Examples.GaussianDQM
import Adversarial.Examples.GaussianExpansion
import Adversarial.Examples.GaussianDQMExpansion
import Adversarial.Examples.GaussianLocalExpansion
import Adversarial.Examples.GaussianNormality
import Adversarial.Examples.GaussianMixture
import Adversarial.Examples.GaussianLogistic
import Adversarial.Examples.GaussianSieve

/-!
# Adversarial estimation

Root module of the formalization of results of Kaji, Manresa, and Pouliot, "An Adversarial
Approach to Structural Estimation", Econometrica 91(6) (2023), 2041–2063. The basis is the arXiv
version, arXiv:2007.06169v2, because it contains the most general versions of the results. Lean
names and the locators in the module documentation follow its numbering. It imports every module
of the library.
-/
