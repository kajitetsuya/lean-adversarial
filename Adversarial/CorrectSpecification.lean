/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/

import Adversarial.Distance
import Adversarial.Setting
import Adversarial.HellingerMetric

/-!
# Curvature and identification under correct specification

When the model is correctly specified at `θ₀` (`P_{θ₀} = P₀`), the oracle criterion dominates
half the squared Hellinger distance:
`½ h(P_θ, P₀)² ≤ M_θ(D_θ) − M_{θ₀}(D_{θ₀})`, where `M_{θ₀}(D_{θ₀}) = −2 log 2`. Since
`M_θ(D_θ) + 2 log 2` is twice the Jensen–Shannon divergence and `h` carries no factor `½`, this is
`JS ≥ ½ H²` for the normalized Hellinger distance `H² = h² / 2`.

* `half_hellSq_le_popCrit_add`: `½ h(P₀, P)² ≤ M(D) + 2 log 2` at the oracle `D = D_θ`;
* `Setting.half_mul_hellDist_sq_le_popCrit_sub`: the curvature hypothesis `hcurv` of
  `Setting.generator_rate` with `c = 1/2`;
* `Setting.exists_popCrit_add_le_of_specified`: the identification hypothesis `hident` of
  `Setting.consistency`.

The pointwise inequality is `½ (√d − √(1 − d))² ≤ d log d + (1 − d) log (1 − d) + log 2` on
`[0, 1]`: two-point Jensen for the concave `log` (as a tangent-line bound at
`w = √d + √(1 − d)`) gives `d log d + (1 − d) log (1 − d) ≥ −2 log w`, then
`−log (w² / 2) ≥ 1 − w² / 2 = ½ (√d − √(1 − d))²`.
-/

namespace Adversarial

open MeasureTheory
open scoped ENNReal

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- `½ (√d − √(1 − d))² ≤ d log d + (1 − d) log (1 − d) + log 2` for `d ∈ [0, 1]`. -/
private theorem half_sq_sqrt_sub_le {d : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) 1) :
    (1 / 2 : ℝ) * (Real.sqrt d - Real.sqrt (1 - d)) ^ 2 ≤
      d * Real.log d + (1 - d) * Real.log (1 - d) + Real.log 2 := by
  obtain ⟨h0, h1⟩ := hd
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have := Real.one_sub_inv_le_log_of_pos (zero_lt_two : (0 : ℝ) < 2)
    norm_num at this ⊢
    linarith
  rcases h0.eq_or_lt with rfl | h0'
  · norm_num
    linarith
  rcases h1.eq_or_lt with rfl | h1'
  · norm_num
    linarith
  -- `d = a²`, `1 − d = b²` with `a, b > 0` and `a² + b² = 1`.
  obtain ⟨a, ha, rfl⟩ : ∃ a, 0 < a ∧ a ^ 2 = d := ⟨_, Real.sqrt_pos.2 h0', Real.sq_sqrt h0⟩
  obtain ⟨b, hb, hb2⟩ : ∃ b, 0 < b ∧ b ^ 2 = 1 - a ^ 2 :=
    ⟨_, Real.sqrt_pos.2 (by linarith), Real.sq_sqrt (by linarith)⟩
  have hab : a ^ 2 + b ^ 2 = 1 := by linarith
  rw [← hb2, Real.sqrt_sq ha.le, Real.sqrt_sq hb.le, Real.log_pow, Real.log_pow]
  have hw : 0 < a + b := add_pos ha hb
  -- Two-point Jensen, as the tangent-line bound `log (x w) ≥ 1 − 1 / (x w)` at `x = a, b`:
  -- `a² log a + b² log b + log w ≥ 0`.
  have tangent : ∀ x : ℝ, 0 < x →
      x ^ 2 - x / (a + b) ≤ x ^ 2 * (Real.log x + Real.log (a + b)) := by
    intro x hx
    have h := mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos (mul_pos hx hw))
      (sq_nonneg x)
    rw [Real.log_mul hx.ne' hw.ne'] at h
    calc x ^ 2 - x / (a + b) = x ^ 2 * (1 - (x * (a + b))⁻¹) := by field_simp
      _ ≤ _ := h
  have ka := tangent a ha
  have kb := tangent b hb
  have hsum : a / (a + b) + b / (a + b) = 1 := by rw [← add_div, div_self hw.ne']
  have e : a ^ 2 * (Real.log a + Real.log (a + b)) + b ^ 2 * (Real.log b + Real.log (a + b)) =
      a ^ 2 * Real.log a + b ^ 2 * Real.log b + Real.log (a + b) := by
    calc _ = a ^ 2 * Real.log a + b ^ 2 * Real.log b + (a ^ 2 + b ^ 2) * Real.log (a + b) := by
          ring
      _ = _ := by rw [hab, one_mul]
  -- `−log (w² / 2) ≥ 1 − w² / 2`.
  have kw := Real.log_le_sub_one_of_pos (show 0 < (a + b) ^ 2 / 2 by positivity)
  rw [Real.log_div (by positivity) two_ne_zero, Real.log_pow] at kw
  have hsq : (1 / 2 : ℝ) * (a - b) ^ 2 = 1 - (a + b) ^ 2 / 2 := by linear_combination hab
  rw [hsq]
  push_cast at kw ⊢
  linarith

/-- At the oracle, `M(D_θ) + 2 log 2 = 2·JS ≥ ½ h(P₀, P)²`, i.e. `JS ≥ ½ H²` with
`H² = h²/2`. -/
theorem half_hellSq_le_popCrit_add {P₀ P : Measure 𝒳} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P] :
    (1 / 2 : ℝ) * (hellSq P₀ P).toReal ≤ popCrit P₀ P (oracleDisc P₀ P) + 2 * Real.log 2 := by
  -- Integrals against `P₀` and `P` become integrals against `P₀ + P` with densities `D_θ` and
  -- `oracleDisc P P₀ = 1 − D_θ`.
  have hP₀ : ∀ f : 𝒳 → ℝ≥0∞, Measurable f →
      lintegral P₀ f = ∫⁻ x, ENNReal.ofReal (oracleDisc P₀ P x) * f x ∂(P₀ + P) := by
    intro f hf
    calc lintegral P₀ f
        = ∫⁻ x, f x ∂((P₀ + P).withDensity fun x => ENNReal.ofReal (oracleDisc P₀ P x)) := by
          rw [withDensity_oracleDisc]
      _ = _ := lintegral_withDensity_eq_lintegral_mul _ measurable_oracleDisc.ennreal_ofReal hf
  have hP : ∀ f : 𝒳 → ℝ≥0∞, Measurable f →
      lintegral P f = ∫⁻ x, ENNReal.ofReal (oracleDisc P P₀ x) * f x ∂(P₀ + P) := by
    intro f hf
    calc lintegral P f
        = ∫⁻ x, f x ∂((P₀ + P).withDensity fun x => ENNReal.ofReal (oracleDisc P P₀ x)) := by
          rw [add_comm P₀ P, withDensity_oracleDisc]
      _ = _ := lintegral_withDensity_eq_lintegral_mul _ measurable_oracleDisc.ennreal_ofReal hf
  have mθ : Measurable (oracleDisc P₀ P) := measurable_oracleDisc
  have mη : Measurable (oracleDisc P P₀) := measurable_oracleDisc
  have m₁ : Measurable fun x => ENNReal.ofReal (-Real.log (oracleDisc P₀ P x)) :=
    mθ.log.neg.ennreal_ofReal
  have m₂ : Measurable fun x => ENNReal.ofReal (-Real.log (1 - oracleDisc P₀ P x)) :=
    (measurable_const.sub mθ).log.neg.ennreal_ofReal
  have mA : Measurable fun x =>
      ENNReal.ofReal (oracleDisc P₀ P x) * ENNReal.ofReal (-Real.log (oracleDisc P₀ P x)) :=
    mθ.ennreal_ofReal.mul m₁
  have mAB : Measurable fun x =>
      ENNReal.ofReal (oracleDisc P₀ P x) * ENNReal.ofReal (-Real.log (oracleDisc P₀ P x))
        + ENNReal.ofReal (oracleDisc P P₀ x) * ENNReal.ofReal (-Real.log (1 - oracleDisc P₀ P x)) :=
    mA.add (mη.ennreal_ofReal.mul m₂)
  have mG : Measurable fun x =>
      ENNReal.ofReal ((Real.sqrt (oracleDisc P₀ P x) - Real.sqrt (oracleDisc P P₀ x)) ^ 2) :=
    ((mθ.sqrt.sub mη.sqrt).pow_const 2).ennreal_ofReal
  have hmass : (P₀ + P) Set.univ = 2 := by
    rw [add_apply, measure_univ, measure_univ, one_add_one_eq_two]
  have hlog2 : 0 ≤ 2 * Real.log 2 := mul_nonneg zero_le_two (Real.log_nonneg one_le_two)
  -- In loss form: `popLoss(D_θ) + ½ h² ≤ 2 log 2`, from the pointwise inequality.
  have key : popLoss P₀ P (oracleDisc P₀ P) + ENNReal.ofReal (1 / 2) * hellSq P₀ P ≤
      ENNReal.ofReal (2 * Real.log 2) := by
    calc popLoss P₀ P (oracleDisc P₀ P) + ENNReal.ofReal (1 / 2) * hellSq P₀ P
        = ∫⁻ x, (ENNReal.ofReal (oracleDisc P₀ P x) * ENNReal.ofReal (-Real.log (oracleDisc P₀ P x))
            + ENNReal.ofReal (oracleDisc P P₀ x)
              * ENNReal.ofReal (-Real.log (1 - oracleDisc P₀ P x)))
            + ENNReal.ofReal (1 / 2) * ENNReal.ofReal
              ((Real.sqrt (oracleDisc P₀ P x) - Real.sqrt (oracleDisc P P₀ x)) ^ 2) ∂(P₀ + P) := by
          rw [lintegral_add_left mAB, lintegral_const_mul _ mG, lintegral_add_left mA, popLoss,
            hellSq, discHellSq, hP₀ _ m₁, hP _ m₂]
      _ ≤ ∫⁻ _, ENNReal.ofReal (Real.log 2) ∂(P₀ + P) := by
          refine lintegral_mono_ae ?_
          filter_upwards [oracleDisc_add_swap_ae (P₀ := P₀) (P := P),
            oracleDisc_le_one_ae (P₀ := P₀) (P := P)] with x hsum hle
          set t := oracleDisc P₀ P x
          have ht : 0 ≤ t := oracleDisc_nonneg x
          have ht' : 0 ≤ 1 - t := sub_nonneg.2 hle
          have hη : oracleDisc P P₀ x = 1 - t := by linarith
          have n₁ : 0 ≤ t * -Real.log t := mul_nonneg ht (neg_nonneg.2 (Real.log_nonpos ht hle))
          have n₂ : 0 ≤ (1 - t) * -Real.log (1 - t) :=
            mul_nonneg ht' (neg_nonneg.2 (Real.log_nonpos ht' (by linarith)))
          have n₃ : 0 ≤ (1 / 2 : ℝ) * (Real.sqrt t - Real.sqrt (1 - t)) ^ 2 := by positivity
          rw [hη, ← ENNReal.ofReal_mul ht, ← ENNReal.ofReal_mul ht',
            ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2), ← ENNReal.ofReal_add n₁ n₂,
            ← ENNReal.ofReal_add (add_nonneg n₁ n₂) n₃]
          refine ENNReal.ofReal_le_ofReal ?_
          have := half_sq_sqrt_sub_le ⟨ht, hle⟩
          linarith
      _ = ENNReal.ofReal (2 * Real.log 2) := by
          rw [lintegral_const, hmass, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat,
            mul_comm]
  have hL : popLoss P₀ P (oracleDisc P₀ P) ≠ ∞ := popLoss_oracleDisc_ne_top
  have hH : hellSq P₀ P ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofNat_ne_top (hellSq_le_two P₀ P)
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top key
  rw [ENNReal.toReal_add hL (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hH), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal hlog2] at h
  rw [popCrit_oracleDisc_eq_neg_toReal_popLoss]
  linarith

namespace Setting

variable {Ω 𝒵 Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒵] (S : Setting Ω 𝒳 𝒵 Θ)

/-- Under correct specification at `θ₀`, the curvature hypothesis `hcurv` of
`Setting.generator_rate` holds with `c = 1/2`. -/
theorem half_mul_hellDist_sq_le_popCrit_sub (θ₀ : Θ) (h₀ : S.model θ₀ = S.P₀) :
    ∀ θ, (1 / 2 : ℝ) * hellDist (S.model θ) (S.model θ₀) ^ 2 ≤
      popCrit S.P₀ (S.model θ) (S.oracle θ) - popCrit S.P₀ (S.model θ₀) (S.oracle θ₀) := by
  intro θ
  have h := half_hellSq_le_popCrit_add (P₀ := S.P₀) (P := S.model θ)
  rw [Setting.oracle, Setting.oracle, h₀, popCrit_oracleDisc_self, hellDist_sq, hellSq_comm]
  linarith

/-- Under correct specification at `θ₀`, the identification hypothesis `hident` of
`Setting.consistency` holds, with `δ = ε² / 2`. -/
theorem exists_popCrit_add_le_of_specified (θ₀ : Θ) (h₀ : S.model θ₀ = S.P₀) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ θ, ε ≤ hellDist (S.model θ) (S.model θ₀) →
      popCrit S.P₀ (S.model θ₀) (S.oracle θ₀) + δ ≤ popCrit S.P₀ (S.model θ) (S.oracle θ) := by
  intro ε hε
  refine ⟨ε ^ 2 / 2, by positivity, fun θ hθ => ?_⟩
  have h := S.half_mul_hellDist_sq_le_popCrit_sub θ₀ h₀ θ
  have h2 : ε ^ 2 ≤ hellDist (S.model θ) (S.model θ₀) ^ 2 := pow_le_pow_left₀ hε.le hθ 2
  linarith

end Setting

end Adversarial
