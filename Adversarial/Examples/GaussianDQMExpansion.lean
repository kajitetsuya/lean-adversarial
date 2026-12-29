/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/

import Adversarial.Examples.GaussianExpansion
import Adversarial.Examples.GaussianConsistency
import Adversarial.DQMExpansion

/-!
# The population expansion from Assumption 5 for the Gaussian location model

For the extension `GaussianLocation.extSetting` at `θ₀ = 0` with `p_θ = φ_{θ 0}` (the `N(θ 0, 1)`
density):

* `GaussianLocation.logLRMoments`: the log-likelihood-ratio moment conditions, by
  `Setting.logLRMoments_of_lipschitz` with `H(x) = |x| + 1`, `c = η = 1`;
* `GaussianLocation.popExpansion_dqm`: `M(θ₀ + g) − M(θ₀) = g'Ĩg/4 + o(‖g‖²)`, by
  `Setting.popExpansion_of_dqm`. This is `GaussianLocation.popExpansion` again, now without
  derivatives of `p_θ` in `θ`; it shows that the hypotheses of `popExpansion_of_dqm` hold jointly.

The oracle at `θ₀` is `1/2`, so `L₀ = log(1/2)` is constant. The log-likelihood ratio is
`s_θ(x) = θ 0 · x − (θ 0)²/2`, so `|s_θ(x)| ≤ ‖θ‖(|x| + 1)` for `‖θ‖ < 1`.
-/

namespace Adversarial.GaussianLocation

open MeasureTheory ProbabilityTheory Filter Adversarial.Setting
open scoped Topology

local notation "E1" => EuclideanSpace ℝ (Fin 1)

/-- `s_θ(x) = θ 0 · x − (θ 0)²/2`. -/
private theorem logLR_eq (θ : E1) (x : ℝ) :
    logLR (fun θ x => gaussianPDFReal (θ 0) 1 x) (θ₀E : E1) θ x = θ 0 * x - θ 0 ^ 2 / 2 := by
  have h00 : (θ₀E : E1) 0 = 0 := by rw [θ₀E_coe]; rfl
  simp only [logLR, h00]
  rw [gaussianPDFReal_eq_mul_exp (θ 0) x,
    mul_div_cancel_left₀ _ (gaussianPDFReal_pos _ _ _ one_ne_zero).ne',
    Real.log_exp]

/-- `|s_θ(x)| ≤ ‖θ − θ₀‖(|x| + 1)` for `‖θ − θ₀‖ < 1`. -/
private theorem abs_logLR_le {θ : E1} (hθ : θ ∈ Metric.ball (θ₀E : E1) 1) (x : ℝ) :
    |logLR (fun θ x => gaussianPDFReal (θ 0) 1 x) (θ₀E : E1) θ x| ≤
      ‖θ - (θ₀E : E1)‖ * (|x| + 1) := by
  have hn := norm_lt_of_mem_ball hθ
  have ht := abs_apply_le_norm θ
  rw [logLR_eq, θ₀E_coe, sub_zero, mul_add, mul_one]
  have h1 : |θ 0 * x - θ 0 ^ 2 / 2| ≤ |θ 0| * |x| + |θ 0| ^ 2 / 2 := by
    calc _ ≤ |θ 0 * x| + |θ 0 ^ 2 / 2| := abs_sub _ _
      _ = _ := by rw [abs_mul, abs_div, abs_pow, abs_two]
  have h2 : |θ 0| ^ 2 ≤ |θ 0| := by
    rw [sq]
    exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)
  have h3 : |θ 0| * |x| ≤ ‖θ‖ * |x| := mul_le_mul_of_nonneg_right ht (abs_nonneg _)
  linarith [abs_nonneg (θ 0)]

/-- `P_{θ₀}(1 + L₀²)e^{|x| + 1} < ∞`. -/
private theorem integrable_moment :
    Integrable (fun x => (1 + Real.log (1 - GaussianLocation.extSetting.oracle (θ₀E : E1) x) ^ 2) *
      Real.exp (1 * (|x| + 1))) (GaussianLocation.extSetting.model (θ₀E : E1)) := by
  have hcont : Continuous fun x : ℝ => Real.exp (1 * (|x| + 1)) := by fun_prop
  have hc : Integrable (fun x : ℝ => (1 + Real.log (1 - 1 / 2) ^ 2) * Real.exp (1 * (|x| + 1)))
      (GaussianLocation.extSetting.model (θ₀E : E1)) := by
    rw [extSetting_model_θ₀E]
    refine ((integrable_exp_mul_abs_add_two 1).mono' hcont.aestronglyMeasurable
      (ae_of_all _ fun x => ?_)).const_mul _
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.2 (by linarith)
  refine hc.congr ?_
  filter_upwards [oracle_ae_eq_half] with x hx
  rw [hx]

/-- `L₀ = log(1 − D_{θ₀}) ∈ L²(P_{θ₀})`: it is `log(1/2)`, `P_{θ₀}`-a.e. -/
private theorem memLp_L :
    MemLp (fun x => Real.log (1 - GaussianLocation.extSetting.oracle (θ₀E : E1) x)) 2
      (GaussianLocation.extSetting.model (θ₀E : E1)) := by
  refine (memLp_const (Real.log (1 - 1 / 2))).ae_eq ?_
  filter_upwards [oracle_ae_eq_half] with x hx
  rw [hx]

/-- `L₀ℓ̇ ∈ L²(P_{θ₀})`: it is `log(1/2) ℓ̇`, `P_{θ₀}`-a.e. -/
private theorem memLp_L_score :
    MemLp (fun x => Real.log (1 - GaussianLocation.extSetting.oracle (θ₀E : E1) x) • score x) 2
      (GaussianLocation.extSetting.model (θ₀E : E1)) := by
  refine (localRegularity.memLp_score.const_smul (Real.log (1 - 1 / 2))).ae_eq ?_
  filter_upwards [oracle_ae_eq_half] with x hx
  rw [hx, Pi.smul_apply]

/-- The log-likelihood-ratio moment conditions for the Gaussian location model. -/
theorem logLRMoments :
    GaussianLocation.extSetting.LogLRMoments (θ₀E : E1) (fun θ x => gaussianPDFReal (θ 0) 1 x) :=
  GaussianLocation.extSetting.logLRMoments_of_lipschitz (H := fun x => |x| + 1) one_pos one_pos
    (fun x => by positivity) (fun _ hθ x => abs_logLR_le hθ x) integrable_moment

/-- The population expansion for the Gaussian location model, from Assumption 5. -/
theorem popExpansion_dqm :
    GaussianLocation.extSetting.PopExpansion (θ₀E : E1)
    (GaussianLocation.extSetting.adversarialInfo (θ₀E : E1) score hess) :=
  GaussianLocation.extSetting.popExpansion_of_dqm localRegularity (p₀ := gaussianPDFReal 0 1)
    (measurable_gaussianPDFReal 0 1) (fun x => gaussianPDFReal_nonneg _ _ _)
    (by rw [extSetting_P₀, gaussianReal_of_var_ne_zero 0 one_ne_zero]; rfl) one_pos
    (p := fun θ x => gaussianPDFReal (θ 0) 1 x)
    (fun θ _ => measurable_gaussianPDFReal _ _) (fun θ _ x => gaussianPDFReal_nonneg _ _ _)
    (fun θ _ x => iff_of_true (gaussianPDFReal_pos _ _ _ one_ne_zero)
      (gaussianPDFReal_pos _ _ _ one_ne_zero))
    (fun θ hθ => by
      rw [extSetting_model θ (norm_lt_of_mem_ball hθ).le, gaussianReal_of_var_ne_zero _ one_ne_zero]
      rfl)
    memLp_L memLp_L_score logLRMoments isLocalMin_oracleCrit

end Adversarial.GaussianLocation
