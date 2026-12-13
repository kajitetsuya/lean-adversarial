/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/

import Adversarial.Examples.GaussExpansion
import Adversarial.MixtureDQM

/-!
# Lemma S.4, corrected, for the Gaussian location model

For the extension `GaussLoc.ext` at `θ₀ = 0`, with `ν = volume` and score `ℓ̇(x) = x`:

* `GaussLoc.lemmaS4`: `h(P₀ + P_{θ₀+g}, P₀ + P_{θ₀})² = ∫ p_{θ₀}/(p₀ + p_{θ₀})
  (√p_{θ₀+g} − √p_{θ₀})² dν + o(‖g‖²)`, by `Setting.lemmaS4`. Here `P₀ = N(0, 1)` is absolutely
  continuous with respect to Lebesgue measure, Assumption 5 gives `P_θ ≪ ν` and
  `ℓ̇ ∈ L²(P_{θ₀})`, and its locally uniform DQM gives DQM at `θ₀`.

The Gaussian model has full support, so the instance shows that the hypotheses hold together but
does not exercise the support-free (counterexample) region.
-/

namespace Adversarial.GaussLoc

open MeasureTheory ProbabilityTheory Adversarial.Setting

local notation "E1" => EuclideanSpace ℝ (Fin 1)

/-- **Lemma S.4, corrected**, for the Gaussian location model: the Hellinger distance between the
mixtures `P₀ + P_{θ₀+g}` and `P₀ + P_{θ₀}` is the weighted `L²(ν)` distance of the root
densities, up to `o(‖g‖²)`. -/
theorem lemmaS4 :
    ∀ ε > 0, ∃ δ > 0, ∀ g : E1, ‖g‖ < δ →
      |(hellSq (GaussLoc.ext.P₀ + GaussLoc.ext.model ((θ₀E : E1) + g))
          (GaussLoc.ext.P₀ + GaussLoc.ext.model (θ₀E : E1))).toReal -
        ∫ x, ((GaussLoc.ext.model (θ₀E : E1)).rnDeriv volume x).toReal /
            ((GaussLoc.ext.P₀ + GaussLoc.ext.model (θ₀E : E1)).rnDeriv volume x).toReal *
          (GaussLoc.ext.rootDens volume ((θ₀E : E1) + g) x -
            GaussLoc.ext.rootDens volume (θ₀E : E1) x) ^ 2 ∂volume| ≤
        ε * ‖g‖ ^ 2 :=
  GaussLoc.ext.lemmaS4 (by rw [ext_P₀]; exact gaussianReal_absolutelyContinuous 0 one_ne_zero)
    assumption5.ac assumption5.memLp_score assumption5.uniformDQM.dqm

end Adversarial.GaussLoc
