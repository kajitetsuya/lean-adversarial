/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/

import Adversarial.Distance
import EmpiricalProcess.Bracketing.Defs
import EmpiricalProcess.Statistics.MaximumLikelihood.LogBracketing
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The Bernstein "norm" of the log oracle-discriminator ratio

Lemma S.3 of the paper (Online Appendix), first display: for the oracle discriminators
`D_{θ₁}`, `D_{θ₂}` of two models against the same actual law `P₀`,
`‖log(D_{θ₁}/D_{θ₂})‖²_{P₀,B} ≤ 4 h(θ₁, θ₂)²`.

The proof works with densities `p₀, p₁, p₂` against `P₀ + P₁ + P₂`, where
`D_{θᵢ} = p₀ / (p₀ + pᵢ)`. The pointwise bound `mul_bernsteinKernel_log_le` is the library's
`EmpiricalProcess.MaximumLikelihood.mul_bernsteinKernel_log_ratio_le`, which has coefficient `2`;
the statement keeps the paper's `4`. The elementary bound
`2 (e^{|l|} − 1 − |l|) ≤ 4 (e^{|l|/2} − 1)²` (`bernsteinKernel_one_le`) is used elsewhere.
-/

namespace Adversarial

open MeasureTheory
open scoped ENNReal
open EmpiricalProcess (bernsteinKernel bernsteinFunSq)
open EmpiricalProcess.MaximumLikelihood (mul_bernsteinKernel_log_ratio_le)

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- The Bernstein kernel at scale `1` is at most `4 (e^{|l|/2} − 1)²`. -/
theorem bernsteinKernel_one_le (l : ℝ) :
    bernsteinKernel 1 l ≤ 4 * (Real.exp (|l| / 2) - 1) ^ 2 := by
  -- `f t = 4 (e^t − 1)² − 2 (e^{2t} − 1 − 2t)` has derivative `4 (e^t − 1)² ≥ 0` and `f 0 = 0`.
  set f : ℝ → ℝ := fun t => 4 * (Real.exp t - 1) ^ 2 - 2 * (Real.exp t ^ 2 - 1 - 2 * t) with hf
  have hderiv : ∀ t, HasDerivAt f (4 * (Real.exp t - 1) ^ 2) t := by
    intro t
    have h := ((((Real.hasDerivAt_exp t).sub_const 1).pow 2).const_mul 4).sub
      (((((Real.hasDerivAt_exp t).pow 2).sub_const 1).sub
        ((hasDerivAt_id' t).const_mul 2)).const_mul 2)
    convert h using 1
    push_cast
    ring
  have hmono : Monotone f := monotone_of_deriv_nonneg
    (fun t => (hderiv t).differentiableAt) (fun t => by rw [(hderiv t).deriv]; positivity)
  have key := hmono (show (0 : ℝ) ≤ |l| / 2 by positivity)
  have hexp : Real.exp |l| = Real.exp (|l| / 2) ^ 2 := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  simp only [hf, Real.exp_zero] at key
  simp only [bernsteinKernel, one_mul, hexp]
  linarith

/-- The pointwise bound behind Lemma S.3: with `D₁ = a/(a + b)` and `D₂ = a/(a + c)`,
`a · 2 (e^{|log(D₁/D₂)|} − 1 − |log(D₁/D₂)|) ≤ 4 (√b − √c)²`. -/
theorem mul_bernsteinKernel_log_le {a b c : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    a * bernsteinKernel 1 (Real.log (a / (a + b) / (a / (a + c))))
      ≤ 4 * (Real.sqrt b - Real.sqrt c) ^ 2 := by
  have hab : 0 < a + b := by linarith
  have hac : 0 < a + c := by linarith
  -- `log(D₁/D₂) = log((a + c)/(2a)) − log((a + b)/(2a))`; the library bound has coefficient `2`.
  have e : Real.log (a / (a + b) / (a / (a + c))) =
      Real.log ((a + c) / (2 * a)) - Real.log ((a + b) / (2 * a)) := by
    rw [← Real.log_div (by positivity) (by positivity)]
    congr 1
    field_simp
  rw [e]
  exact (mul_bernsteinKernel_log_ratio_le ha hb hc).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _))

/-- If `p₀` and `p` are densities of `P₀` and `P` against `lam`, then `(p₀ + p) D_θ = p₀`,
`lam`-a.e. -/
private theorem density_mul_oracleDisc_ae {P₀ P lam : Measure 𝒳} [IsFiniteMeasure P₀]
    [IsFiniteMeasure P] [SigmaFinite lam] {p₀ p : 𝒳 → ℝ≥0∞} (hp₀ : Measurable p₀)
    (hp : Measurable p) (e₀ : lam.withDensity p₀ = P₀) (e : lam.withDensity p = P) :
    ∀ᵐ x ∂lam, (p₀ x + p x) * ENNReal.ofReal (oracleDisc P₀ P x) = p₀ x := by
  have hD : Measurable fun x => ENNReal.ofReal (oracleDisc P₀ P x) :=
    measurable_oracleDisc.ennreal_ofReal
  have hsum : P₀ + P = lam.withDensity (p₀ + p) := by rw [withDensity_add_left hp₀, e₀, e]
  have h : lam.withDensity ((p₀ + p) * fun x => ENNReal.ofReal (oracleDisc P₀ P x)) =
      lam.withDensity p₀ := by
    rw [withDensity_mul lam (hp₀.add hp) hD, ← hsum, withDensity_oracleDisc, e₀]
  filter_upwards [(withDensity_eq_iff_of_sigmaFinite ((hp₀.add hp).mul hD).aemeasurable
    hp₀.aemeasurable).1 h] with x hx
  simpa using hx

/-- **Lemma S.3**, first display: `‖log(D_{θ₁}/D_{θ₂})‖²_{P₀,B} ≤ 4 h(θ₁, θ₂)²`. -/
theorem bernsteinFunSq_log_oracleDisc_ratio_le (P₀ P₁ P₂ : Measure 𝒳)
    [IsProbabilityMeasure P₀] [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂] :
    bernsteinFunSq P₀
        (fun x => Real.log (oracleDisc P₀ P₁ x / oracleDisc P₀ P₂ x)) ≤ 4 * hellSq P₁ P₂ := by
  set lam := P₀ + P₁ + P₂
  have ac₀ : P₀ ≪ lam := Measure.absolutelyContinuous_of_le
    ((Measure.le_add_right le_rfl).trans (Measure.le_add_right le_rfl))
  have ac₁ : P₁ ≪ lam := Measure.absolutelyContinuous_of_le
    ((Measure.le_add_left le_rfl).trans (Measure.le_add_right le_rfl))
  have ac₂ : P₂ ≪ lam := Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)
  have hp₀ := Measure.measurable_rnDeriv P₀ lam
  have hp₁ := Measure.measurable_rnDeriv P₁ lam
  have hp₂ := Measure.measurable_rnDeriv P₂ lam
  have e₀ := Measure.withDensity_rnDeriv_eq P₀ lam ac₀
  have e₁ := Measure.withDensity_rnDeriv_eq P₁ lam ac₁
  have e₂ := Measure.withDensity_rnDeriv_eq P₂ lam ac₂
  have hK : Continuous (bernsteinKernel 1) := by
    unfold bernsteinKernel
    fun_prop
  have hF : Measurable fun x => ENNReal.ofReal
      (bernsteinKernel 1 (Real.log (oracleDisc P₀ P₁ x / oracleDisc P₀ P₂ x))) :=
    (hK.measurable.comp (measurable_oracleDisc.div measurable_oracleDisc).log).ennreal_ofReal
  calc bernsteinFunSq P₀
        (fun x => Real.log (oracleDisc P₀ P₁ x / oracleDisc P₀ P₂ x))
      = ∫⁻ x, P₀.rnDeriv lam x * ENNReal.ofReal
          (bernsteinKernel 1 (Real.log (oracleDisc P₀ P₁ x / oracleDisc P₀ P₂ x)))
          ∂lam := by
        have h := lintegral_withDensity_eq_lintegral_mul lam hp₀ hF
        rw [e₀] at h
        exact h
    _ ≤ ∫⁻ x, 4 * ENNReal.ofReal
          ((Real.sqrt (P₁.rnDeriv lam x).toReal - Real.sqrt (P₂.rnDeriv lam x).toReal) ^ 2)
          ∂lam := by
        refine lintegral_mono_ae ?_
        filter_upwards [density_mul_oracleDisc_ae hp₀ hp₁ e₀ e₁,
          density_mul_oracleDisc_ae hp₀ hp₂ e₀ e₂, Measure.rnDeriv_ne_top P₀ lam,
          Measure.rnDeriv_ne_top P₁ lam, Measure.rnDeriv_ne_top P₂ lam]
          with x h₁ h₂ hf₀ hf₁ hf₂
        rcases eq_or_ne (P₀.rnDeriv lam x) 0 with h0 | h0
        · rw [h0, zero_mul]
          exact zero_le
        have ha : 0 < (P₀.rnDeriv lam x).toReal := ENNReal.toReal_pos h0 hf₀
        -- `D_{θᵢ} = a / (a + bᵢ)` at `x`, with `a = p₀ x` and `bᵢ = pᵢ x`.
        have hDi : ∀ {P : Measure 𝒳} {p : 𝒳 → ℝ≥0∞}, p x ≠ ∞ →
            (P₀.rnDeriv lam x + p x) * ENNReal.ofReal (oracleDisc P₀ P x) = P₀.rnDeriv lam x →
            oracleDisc P₀ P x =
              (P₀.rnDeriv lam x).toReal / ((P₀.rnDeriv lam x).toReal + (p x).toReal) := by
          intro P p hf h
          have h' := congrArg ENNReal.toReal h
          rw [ENNReal.toReal_mul, ENNReal.toReal_add hf₀ hf,
            ENNReal.toReal_ofReal (oracleDisc_nonneg x)] at h'
          rw [eq_div_iff (by positivity), mul_comm, h']
        rw [hDi hf₁ h₁, hDi hf₂ h₂]
        calc P₀.rnDeriv lam x * ENNReal.ofReal (bernsteinKernel 1 (Real.log
              ((P₀.rnDeriv lam x).toReal / ((P₀.rnDeriv lam x).toReal + (P₁.rnDeriv lam x).toReal)
              / ((P₀.rnDeriv lam x).toReal
                / ((P₀.rnDeriv lam x).toReal + (P₂.rnDeriv lam x).toReal)))))
            = ENNReal.ofReal ((P₀.rnDeriv lam x).toReal * bernsteinKernel 1 (Real.log
              ((P₀.rnDeriv lam x).toReal / ((P₀.rnDeriv lam x).toReal + (P₁.rnDeriv lam x).toReal)
              / ((P₀.rnDeriv lam x).toReal
                / ((P₀.rnDeriv lam x).toReal + (P₂.rnDeriv lam x).toReal))))) := by
              rw [ENNReal.ofReal_mul ha.le, ENNReal.ofReal_toReal hf₀]
          _ ≤ ENNReal.ofReal (4 * (Real.sqrt (P₁.rnDeriv lam x).toReal
              - Real.sqrt (P₂.rnDeriv lam x).toReal) ^ 2) :=
              ENNReal.ofReal_le_ofReal
                (mul_bernsteinKernel_log_le ha ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
          _ = 4 * ENNReal.ofReal ((Real.sqrt (P₁.rnDeriv lam x).toReal
              - Real.sqrt (P₂.rnDeriv lam x).toReal) ^ 2) := by
              rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    _ = 4 * hellSq P₁ P₂ := by
        rw [lintegral_const_mul _ (Measurable.ennreal_ofReal (by fun_prop)),
          hellSq_eq_lintegral_of_withDensity hp₁ hp₂ e₁.symm e₂.symm]

end Adversarial
