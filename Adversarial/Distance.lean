/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/

import Adversarial.Discriminator
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# Hellinger and discriminator distances

The paper's distances, all squared and valued in `ℝ≥0∞`:

* `discHellSq Q D₁ D₂ = Q (√D₁ − √D₂)²`, the discriminator Hellinger distance `h_θ(D₁, D₂)²`
  when `Q = P₀ + P_θ`;
* `discDistSq Q D₁ D₂ = h_θ(D₁, D₂)² + h_θ(1 − D₁, 1 − D₂)²`, the distance `d_θ(D₁, D₂)²`;
* `hellSq μ ν = ∫ (√p − √q)²`, the squared Hellinger distance with no factor `1/2`. It is
  defined through the oracle discriminators against `μ + ν`, and
  `hellSq_eq_lintegral_of_withDensity` shows that any other dominating measure gives the same
  value.
-/

namespace Adversarial

open MeasureTheory
open scoped ENNReal

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- `h_θ(D₁, D₂)² = Q (√D₁ − √D₂)²`, used with `Q = P₀ + P_θ`. -/
noncomputable def discHellSq (Q : Measure 𝒳) (D₁ D₂ : 𝒳 → ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal ((Real.sqrt (D₁ x) - Real.sqrt (D₂ x)) ^ 2) ∂Q

/-- `d_θ(D₁, D₂)²`. -/
noncomputable def discDistSq (Q : Measure 𝒳) (D₁ D₂ : 𝒳 → ℝ) : ℝ≥0∞ :=
  discHellSq Q D₁ D₂ + discHellSq Q (fun x => 1 - D₁ x) (fun x => 1 - D₂ x)

/-- Squared Hellinger distance `h(μ, ν)²`, with no factor `1/2`. -/
noncomputable def hellSq (μ ν : Measure 𝒳) : ℝ≥0∞ :=
  discHellSq (μ + ν) (oracleDisc μ ν) (oracleDisc ν μ)

/-- `h_θ` is symmetric. -/
theorem discHellSq_comm (Q : Measure 𝒳) (D₁ D₂ : 𝒳 → ℝ) :
    discHellSq Q D₁ D₂ = discHellSq Q D₂ D₁ := by
  unfold discHellSq
  congr 1
  funext x
  rw [sub_sq_comm]

/-- `h_θ(D, D) = 0`. -/
theorem discHellSq_self (Q : Measure 𝒳) (D : 𝒳 → ℝ) : discHellSq Q D D = 0 := by
  simp [discHellSq]

/-- `d_θ` is symmetric. -/
theorem discDistSq_comm (Q : Measure 𝒳) (D₁ D₂ : 𝒳 → ℝ) :
    discDistSq Q D₁ D₂ = discDistSq Q D₂ D₁ := by
  rw [discDistSq, discDistSq, discHellSq_comm Q D₁, discHellSq_comm Q (fun x => 1 - D₁ x)]

/-- The Hellinger distance is symmetric. -/
theorem hellSq_comm (μ ν : Measure 𝒳) : hellSq μ ν = hellSq ν μ := by
  rw [hellSq, hellSq, add_comm μ ν, discHellSq_comm]

/-- `h(μ, μ) = 0`. -/
theorem hellSq_self (μ : Measure 𝒳) : hellSq μ μ = 0 :=
  discHellSq_self _ _

/-- Without the factor `1/2`, the squared Hellinger distance between probability measures is at
most `2`. -/
theorem hellSq_le_two (μ ν : Measure 𝒳) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    hellSq μ ν ≤ 2 := by
  have hD₁ : Measurable fun x => ENNReal.ofReal (oracleDisc μ ν x) :=
    ENNReal.measurable_ofReal.comp measurable_oracleDisc
  have h₁ : ∫⁻ x, ENNReal.ofReal (oracleDisc μ ν x) ∂(μ + ν) = 1 := by
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, withDensity_oracleDisc,
      measure_univ]
  have h₂ : ∫⁻ x, ENNReal.ofReal (oracleDisc ν μ x) ∂(μ + ν) = 1 := by
    rw [add_comm μ ν, ← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ,
      withDensity_oracleDisc, measure_univ]
  calc hellSq μ ν
      ≤ ∫⁻ x, ENNReal.ofReal (oracleDisc μ ν x) + ENNReal.ofReal (oracleDisc ν μ x) ∂(μ + ν) := by
        refine lintegral_mono fun x => ?_
        have ha := oracleDisc_nonneg (P₀ := μ) (P := ν) x
        have hb := oracleDisc_nonneg (P₀ := ν) (P := μ) x
        rw [← ENNReal.ofReal_add ha hb]
        refine ENNReal.ofReal_le_ofReal ?_
        nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb,
          mul_nonneg (Real.sqrt_nonneg (oracleDisc μ ν x)) (Real.sqrt_nonneg (oracleDisc ν μ x))]
    _ = 2 := by rw [lintegral_add_left hD₁, h₁, h₂, one_add_one_eq_two]

/-- The Hellinger distance does not depend on the dominating measure. -/
theorem hellSq_eq_lintegral_of_withDensity {μ ν lam : Measure 𝒳} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] [SigmaFinite lam] {f g : 𝒳 → ℝ≥0∞} (hf : Measurable f)
    (hg : Measurable g) (hμ : μ = lam.withDensity f) (hν : ν = lam.withDensity g) :
    hellSq μ ν = ∫⁻ x, ENNReal.ofReal
      ((Real.sqrt (f x).toReal - Real.sqrt (g x).toReal) ^ 2) ∂lam := by
  have hs : Measurable (f + g) := hf.add hg
  have hsum : μ + ν = lam.withDensity (f + g) := by rw [hμ, hν, withDensity_add_left hf]
  -- `(f + g) · D` is a density of `ρ` against `lam` whenever `D` is one against `μ + ν`.
  have hdens : ∀ {ρ : Measure 𝒳} {D : 𝒳 → ℝ} {h : 𝒳 → ℝ≥0∞}, Measurable D → Measurable h →
      (μ + ν).withDensity (fun x => ENNReal.ofReal (D x)) = ρ → ρ = lam.withDensity h →
      ∀ᵐ x ∂lam, (f + g) x * ENNReal.ofReal (D x) = h x := by
    intro ρ D h hD hh h₁ h₂
    have hD' : Measurable fun x => ENNReal.ofReal (D x) := ENNReal.measurable_ofReal.comp hD
    have := (withDensity_eq_iff_of_sigmaFinite (hs.mul hD').aemeasurable hh.aemeasurable).1
      (by rw [withDensity_mul lam hs hD', ← hsum, h₁, h₂])
    filter_upwards [this] with x hx
    simpa using hx
  have h₁ := hdens measurable_oracleDisc hf withDensity_oracleDisc hμ
  have h₂ := hdens measurable_oracleDisc hg (by rw [add_comm μ ν]; exact withDensity_oracleDisc) hν
  -- `f + g` is finite `lam`-a.e., since `μ + ν` is a finite measure.
  have hfin : ∀ᵐ x ∂lam, (f + g) x < ∞ := by
    refine ae_lt_top hs ?_
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← hsum]
    exact measure_ne_top _ _
  have hint : Measurable fun x =>
      ENNReal.ofReal ((Real.sqrt (oracleDisc μ ν x) - Real.sqrt (oracleDisc ν μ x)) ^ 2) :=
    ENNReal.measurable_ofReal.comp
      ((measurable_oracleDisc.sqrt.sub measurable_oracleDisc.sqrt).pow_const 2)
  rw [hellSq, discHellSq, hsum, lintegral_withDensity_eq_lintegral_mul _ hs hint]
  refine lintegral_congr_ae ?_
  filter_upwards [h₁, h₂, hfin] with x hx₁ hx₂ hx
  rw [Pi.mul_apply, ← hx₁, ← hx₂, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (oracleDisc_nonneg x), ENNReal.toReal_ofReal (oracleDisc_nonneg x),
    Real.sqrt_mul ENNReal.toReal_nonneg, Real.sqrt_mul ENNReal.toReal_nonneg, ← mul_sub, mul_pow,
    Real.sq_sqrt ENNReal.toReal_nonneg, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hx.ne]

end Adversarial
