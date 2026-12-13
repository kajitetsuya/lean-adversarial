/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/

import Adversarial.Distance
import EmpiricalProcess.Bracketing.Defs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The Bernstein "norm" of the log oracle-discriminator ratio

Lemma S.3 of the paper (Online Appendix), first display: for the oracle discriminators
`D_{θ₁}`, `D_{θ₂}` of two models against the same actual law `P₀`,
`‖log(D_{θ₁}/D_{θ₂})‖²_{P₀,B} ≤ 4 h(θ₁, θ₂)²`.

The proof works with densities `p₀, p₁, p₂` against `P₀ + P₁ + P₂`, where
`D_{θᵢ} = p₀ / (p₀ + pᵢ)`, and uses the elementary bound
`2 (e^{|l|} − 1 − |l|) ≤ 4 (e^{|l|/2} − 1)²` (`bernsteinKernel_one_le`).
-/

namespace Adversarial

open MeasureTheory
open scoped ENNReal
open EmpiricalProcess (bernsteinKernel bernsteinFunSq)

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

/-- `|√(a + c) − √(a + b)| ≤ |√c − √b|`, in squared form. -/
private theorem sq_sqrt_add_sub_le {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (Real.sqrt (a + c) - Real.sqrt (a + b)) ^ 2 ≤ (Real.sqrt c - Real.sqrt b) ^ 2 := by
  have hx := Real.sq_sqrt (show 0 ≤ a + b by linarith)
  have hy := Real.sq_sqrt (show 0 ≤ a + c by linarith)
  have hs := Real.sq_sqrt hc
  have ht := Real.sq_sqrt hb
  set x := Real.sqrt (a + b)
  set y := Real.sqrt (a + c)
  set s := Real.sqrt c
  set t := Real.sqrt b
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have hy0 : 0 ≤ y := Real.sqrt_nonneg _
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have hprod : (y * x) ^ 2 = (a + s ^ 2) * (a + t ^ 2) := by rw [mul_pow, hy, hx, hs, ht]
  have hsq : (a + s * t) ^ 2 ≤ (y * x) ^ 2 := by
    rw [hprod]
    nlinarith [mul_nonneg ha (sq_nonneg (s - t))]
  have hxy : a + s * t ≤ y * x :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 hsq
  nlinarith

/-- `a (√(a + c)/√(a + b) − 1)² ≤ (√c − √b)²`, since `a ≤ a + b`. The pointwise bound uses it
when `b ≤ c`, and with `b` and `c` swapped otherwise. -/
private theorem mul_sq_sqrt_div_sub_one_le {a b c : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    a * (Real.sqrt (a + c) / Real.sqrt (a + b) - 1) ^ 2 ≤ (Real.sqrt c - Real.sqrt b) ^ 2 := by
  have hab : 0 < a + b := by linarith
  have hx := Real.sq_sqrt hab.le
  have hx0 : 0 < Real.sqrt (a + b) := Real.sqrt_pos.2 hab
  calc a * (Real.sqrt (a + c) / Real.sqrt (a + b) - 1) ^ 2
      = a / (a + b) * (Real.sqrt (a + c) - Real.sqrt (a + b)) ^ 2 := by
        rw [div_sub_one hx0.ne', div_pow, hx]
        ring
    _ ≤ 1 * (Real.sqrt (a + c) - Real.sqrt (a + b)) ^ 2 := by
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        rw [div_le_one hab]
        linarith
    _ ≤ (Real.sqrt c - Real.sqrt b) ^ 2 := by
        rw [one_mul]
        exact sq_sqrt_add_sub_le ha.le hb hc

/-- The pointwise bound behind Lemma S.3: with `D₁ = a/(a + b)` and `D₂ = a/(a + c)`,
`a · 2 (e^{|log(D₁/D₂)|} − 1 − |log(D₁/D₂)|) ≤ 4 (√b − √c)²`. -/
theorem mul_bernsteinKernel_log_le {a b c : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    a * bernsteinKernel 1 (Real.log (a / (a + b) / (a / (a + c))))
      ≤ 4 * (Real.sqrt b - Real.sqrt c) ^ 2 := by
  have hab : 0 < a + b := by linarith
  have hac : 0 < a + c := by linarith
  have hq : a / (a + b) / (a / (a + c)) = (a + c) / (a + b) := by
    field_simp
  -- `|log(D₁/D₂)| / 2 = |log r|` with `r = √(a + c)/√(a + b)`.
  have hhalf : |Real.log (a / (a + b) / (a / (a + c)))| / 2
      = |Real.log (Real.sqrt (a + c) / Real.sqrt (a + b))| := by
    rw [hq, ← Real.sqrt_div' _ hab.le, Real.log_sqrt (div_pos hac hab).le, abs_div,
      abs_two]
  have hr : 0 < Real.sqrt (a + c) / Real.sqrt (a + b) :=
    div_pos (Real.sqrt_pos.2 hac) (Real.sqrt_pos.2 hab)
  have hmain : a * (Real.exp |Real.log (Real.sqrt (a + c) / Real.sqrt (a + b))| - 1) ^ 2
      ≤ (Real.sqrt b - Real.sqrt c) ^ 2 := by
    rcases le_total b c with hbc | hcb
    · have h1 : 1 ≤ Real.sqrt (a + c) / Real.sqrt (a + b) :=
        (one_le_div (Real.sqrt_pos.2 hab)).2 (Real.sqrt_le_sqrt (by linarith))
      rw [abs_of_nonneg (Real.log_nonneg h1), Real.exp_log hr, sub_sq_comm (Real.sqrt b)]
      exact mul_sq_sqrt_div_sub_one_le ha hb hc
    · have h1 : Real.sqrt (a + c) / Real.sqrt (a + b) ≤ 1 :=
        (div_le_one (Real.sqrt_pos.2 hab)).2 (Real.sqrt_le_sqrt (by linarith))
      rw [abs_of_nonpos (Real.log_nonpos hr.le h1), Real.exp_neg, Real.exp_log hr, inv_div]
      exact mul_sq_sqrt_div_sub_one_le ha hc hb
  calc a * bernsteinKernel 1 (Real.log (a / (a + b) / (a / (a + c))))
      ≤ a * (4 * (Real.exp (|Real.log (a / (a + b) / (a / (a + c)))| / 2) - 1) ^ 2) :=
        mul_le_mul_of_nonneg_left (bernsteinKernel_one_le _) ha.le
    _ = 4 * (a * (Real.exp |Real.log (Real.sqrt (a + c) / Real.sqrt (a + b))| - 1) ^ 2) := by
        rw [hhalf]
        ring
    _ ≤ 4 * (Real.sqrt b - Real.sqrt c) ^ 2 := by linarith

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
