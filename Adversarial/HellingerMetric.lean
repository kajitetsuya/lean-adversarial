/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/

import Adversarial.Setting

/-!
# The Hellinger pseudo-metric

`hellDist μ ν = √(hellSq μ ν)`, the Hellinger distance with no factor `1/2`, and the
pseudo-metric `h(θ, θ') = h(P_θ, P_θ')` it induces on the parameter space of a `Setting`.

The triangle inequality is Minkowski's inequality in `L²(lam)` for `√p`, `√q`, `√r`, where
`p, q, r` are densities against `lam = μ + ν + ρ`.
-/

namespace Adversarial

open MeasureTheory
open scoped ENNReal

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- The Hellinger distance `h(μ, ν)`, with no factor `1/2`. -/
noncomputable def hellDist (μ ν : Measure 𝒳) : ℝ := Real.sqrt (hellSq μ ν).toReal

theorem hellDist_nonneg (μ ν : Measure 𝒳) : 0 ≤ hellDist μ ν :=
  Real.sqrt_nonneg _

theorem hellDist_self (μ : Measure 𝒳) : hellDist μ μ = 0 := by
  simp [hellDist, hellSq_self]

theorem hellDist_comm (μ ν : Measure 𝒳) : hellDist μ ν = hellDist ν μ := by
  rw [hellDist, hellDist, hellSq_comm]

theorem hellDist_sq (μ ν : Measure 𝒳) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    hellDist μ ν ^ 2 = (hellSq μ ν).toReal :=
  Real.sq_sqrt ENNReal.toReal_nonneg

/-- `h(μ, ν) = (h(μ, ν)²)^{1/2}`, with the power taken in `ℝ≥0∞`. -/
private theorem hellDist_eq_toReal_rpow (μ ν : Measure 𝒳) :
    hellDist μ ν = (hellSq μ ν ^ (1 / 2 : ℝ)).toReal := by
  rw [hellDist, Real.sqrt_eq_rpow, ENNReal.toReal_rpow]

/-- `|√p − √q|` in `ℝ≥0∞`, for densities `p` and `q`. -/
private noncomputable def sqrtDiff (p q : 𝒳 → ℝ≥0∞) (x : 𝒳) : ℝ≥0∞ :=
  ENNReal.ofReal |Real.sqrt (p x).toReal - Real.sqrt (q x).toReal|

private theorem measurable_sqrtDiff {p q : 𝒳 → ℝ≥0∞} (hp : Measurable p) (hq : Measurable q) :
    Measurable (sqrtDiff p q) :=
  (continuous_abs.measurable.comp (hp.ennreal_toReal.sqrt.sub hq.ennreal_toReal.sqrt))
    |>.ennreal_ofReal

/-- `hellSq μ ν = ∫ |√p − √q|²` for densities `p, q` of `μ, ν` against `lam`. -/
private theorem hellSq_eq_lintegral_sqrtDiff {μ ν lam : Measure 𝒳} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] [SigmaFinite lam] {p q : 𝒳 → ℝ≥0∞} (hp : Measurable p)
    (hq : Measurable q) (hμ : μ = lam.withDensity p) (hν : ν = lam.withDensity q) :
    hellSq μ ν = ∫⁻ x, sqrtDiff p q x ^ (2 : ℝ) ∂lam := by
  rw [hellSq_eq_lintegral_of_withDensity hp hq hμ hν]
  refine lintegral_congr fun x => ?_
  rw [sqrtDiff, ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

/-- The triangle inequality for the Hellinger distance. -/
theorem hellDist_triangle (μ ν ρ : Measure 𝒳) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure ρ] : hellDist μ ρ ≤ hellDist μ ν + hellDist ν ρ := by
  set lam := μ + ν + ρ
  have acμ : μ ≪ lam := Measure.absolutelyContinuous_of_le
    ((Measure.le_add_right le_rfl).trans (Measure.le_add_right le_rfl))
  have acν : ν ≪ lam := Measure.absolutelyContinuous_of_le
    ((Measure.le_add_left le_rfl).trans (Measure.le_add_right le_rfl))
  have acρ : ρ ≪ lam := Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)
  have hp := Measure.measurable_rnDeriv μ lam
  have hq := Measure.measurable_rnDeriv ν lam
  have hr := Measure.measurable_rnDeriv ρ lam
  have ep := (Measure.withDensity_rnDeriv_eq μ lam acμ).symm
  have eq := (Measure.withDensity_rnDeriv_eq ν lam acν).symm
  have er := (Measure.withDensity_rnDeriv_eq ρ lam acρ).symm
  -- Minkowski in `L²(lam)`, after `|√p − √r| ≤ |√p − √q| + |√q − √r|` pointwise.
  have key : hellSq μ ρ ^ (1 / 2 : ℝ) ≤ hellSq μ ν ^ (1 / 2 : ℝ) + hellSq ν ρ ^ (1 / 2 : ℝ) := by
    rw [hellSq_eq_lintegral_sqrtDiff hp hr ep er, hellSq_eq_lintegral_sqrtDiff hp hq ep eq,
      hellSq_eq_lintegral_sqrtDiff hq hr eq er]
    calc (∫⁻ x, sqrtDiff (μ.rnDeriv lam) (ρ.rnDeriv lam) x ^ (2 : ℝ) ∂lam) ^ (1 / 2 : ℝ)
        ≤ (∫⁻ x, (sqrtDiff (μ.rnDeriv lam) (ν.rnDeriv lam)
            + sqrtDiff (ν.rnDeriv lam) (ρ.rnDeriv lam)) x ^ (2 : ℝ) ∂lam) ^ (1 / 2 : ℝ) := by
          refine ENNReal.rpow_le_rpow (lintegral_mono fun x => ?_) (by norm_num)
          refine ENNReal.rpow_le_rpow ?_ (by norm_num)
          rw [Pi.add_apply, sqrtDiff, sqrtDiff, sqrtDiff,
            ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (abs_sub_le _ _ _)
      _ ≤ _ := ENNReal.lintegral_Lp_add_le (measurable_sqrtDiff hp hq).aemeasurable
          (measurable_sqrtDiff hq hr).aemeasurable one_le_two
  -- Every `hellSq` is at most `2`, so the passage to `ℝ` is exact.
  have hfin : ∀ (α β : Measure 𝒳) [IsProbabilityMeasure α] [IsProbabilityMeasure β],
      hellSq α β ^ (1 / 2 : ℝ) ≠ ∞ := fun α β _ _ =>
    ENNReal.rpow_ne_top_of_nonneg (by norm_num)
      (ne_top_of_le_ne_top ENNReal.ofNat_ne_top (hellSq_le_two α β))
  rw [hellDist_eq_toReal_rpow, hellDist_eq_toReal_rpow, hellDist_eq_toReal_rpow,
    ← ENNReal.toReal_add (hfin μ ν) (hfin ν ρ)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin μ ν, hfin ν ρ⟩) key

namespace Setting

variable {Ω 𝒵 Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒵] (S : Setting Ω 𝒳 𝒵 Θ)

/-- `Θ` with the Hellinger pseudo-metric `h(θ, θ') = h(P_θ, P_θ')`. A `def`, not an instance:
it is brought into scope with a local `let` inside proofs. -/
@[instance_reducible]
noncomputable def hellPseudoMetric : PseudoMetricSpace Θ where
  dist θ θ' := hellDist (S.model θ) (S.model θ')
  dist_self θ := hellDist_self _
  dist_comm θ θ' := hellDist_comm _ _
  dist_triangle θ θ' θ'' := hellDist_triangle _ _ _

theorem dist_hellPseudoMetric (θ θ' : Θ) :
    @dist Θ S.hellPseudoMetric.toDist θ θ' = hellDist (S.model θ) (S.model θ') :=
  rfl

end Setting

end Adversarial
