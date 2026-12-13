/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/

import Adversarial.External.BauerKohler
import Adversarial.BauerKohler.Taylor
import Adversarial.BauerKohler.Ridge
import Adversarial.BauerKohler.PowerNet
import Adversarial.BauerKohler.CubeNet
import Adversarial.BauerKohler.Theorem2
import Adversarial.Discriminator
import Adversarial.Distance
import Adversarial.Criterion
import Adversarial.LogRatio
import Adversarial.BernsteinScalar
import Adversarial.Setting
import Adversarial.TailCondition
import Adversarial.TailBernstein
import Adversarial.HellingerMetric
import Adversarial.Consistency
import Adversarial.PseudoCriterion
import Adversarial.OuterFacts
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
import Adversarial.LemmaS1
import Adversarial.IntegralTaylor
import Adversarial.SmoothExpansion
import Adversarial.SqrtTaylor
import Adversarial.DQMExpansion
import Adversarial.ParamBracketing
import Adversarial.NeuralNet
import Adversarial.HierNet
import Adversarial.NeuralRate
import Adversarial.RemEntropy
import Adversarial.UniformRemainder
import Adversarial.NeuralApprox
import Adversarial.BauerKohler.Theorem3
import Adversarial.BauerKohler.SigmoidAdmissible
import Adversarial.Specified
import Adversarial.GlivenkoCantelli
import Adversarial.MixtureDQM
import Adversarial.LogisticSMM
import Adversarial.LogisticOrth
import Adversarial.LogisticSieve
import Adversarial.Examples.GaussLocation
import Adversarial.Examples.GaussConsistency
import Adversarial.Examples.GaussRate
import Adversarial.Examples.GaussEuclid
import Adversarial.Examples.GaussDQM
import Adversarial.Examples.GaussExpansion
import Adversarial.Examples.GaussDQMExpansion
import Adversarial.Examples.GaussLemmaS1
import Adversarial.Examples.GaussNormality
import Adversarial.Examples.GaussLemmaS4
import Adversarial.Examples.GaussLogistic
import Adversarial.Examples.GaussSieve

/-!
# Adversarial estimation

Root module of the formalization of results of Kaji, Manresa and Pouliot, "An Adversarial
Approach to Structural Estimation", Econometrica 91(6) (2023), 2041–2063. The basis is the arXiv
version, arXiv:2007.06169v2, because it contains the most general versions of the results. Lean
names and the locators in the module documentation follow its numbering. It imports every module
of the library.
-/
