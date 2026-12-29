/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/

import Adversarial.Examples.GaussianExpansion
import Adversarial.MixtureDQM

/-!
# Lemma S.4, corrected, for the Gaussian location model

For the extension `GaussianLocation.extSetting` at `θ₀ = 0`, with `ν = volume` and score
`ℓ̇(x) = x`:

* `GaussianLocation.abs_hellSq_mixture_sub_integral_le`:
  `h(P₀ + P_{θ₀+g}, P₀ + P_{θ₀})² = ∫ p_{θ₀}/(p₀ + p_{θ₀}) (√p_{θ₀+g} − √p_{θ₀})² dν + o(‖g‖²)`, by
  `Setting.abs_hellSq_mixture_sub_integral_le`. Here `P₀ = N(0, 1)` is absolutely continuous with
  respect to Lebesgue measure, Assumption 5 gives `P_θ ≪ ν` and `ℓ̇ ∈ L²(P_{θ₀})`, and its locally
  uniform DQM gives DQM at `θ₀`.

The Gaussian model has full support, so the instance shows that the hypotheses hold together but
does not exercise the support-free (counterexample) region.
-/

namespace Adversarial.GaussianLocation

open MeasureTheory ProbabilityTheory Adversarial.Setting

local notation "E1" => EuclideanSpace ℝ (Fin 1)

/-- **Lemma S.4, corrected**, for the Gaussian location model: the Hellinger distance between the
mixtures `P₀ + P_{θ₀+g}` and `P₀ + P_{θ₀}` is the weighted `L²(ν)` distance of the root
densities, up to `o(‖g‖²)`. -/
theorem abs_hellSq_mixture_sub_integral_le :
    ∀ ε > 0, ∃ δ > 0, ∀ g : E1, ‖g‖ < δ →
      |(hellSq (GaussianLocation.extSetting.P₀ + GaussianLocation.extSetting.model ((θ₀E : E1) + g))
          (GaussianLocation.extSetting.P₀ + GaussianLocation.extSetting.model (θ₀E : E1))).toReal -
        ∫ x, ((GaussianLocation.extSetting.model (θ₀E : E1)).rnDeriv volume x).toReal /
            ((GaussianLocation.extSetting.P₀ + GaussianLocation.extSetting.model (θ₀E : E1)).rnDeriv
            volume x).toReal *
          (GaussianLocation.extSetting.rootDens volume ((θ₀E : E1) + g) x -
            GaussianLocation.extSetting.rootDens volume (θ₀E : E1) x) ^ 2 ∂volume| ≤
        ε * ‖g‖ ^ 2 :=
  GaussianLocation.extSetting.abs_hellSq_mixture_sub_integral_le
    (by rw [extSetting_P₀]; exact gaussianReal_absolutelyContinuous 0 one_ne_zero)
    localRegularity.ac localRegularity.memLp_score localRegularity.uniformDQM.dqm

end Adversarial.GaussianLocation
