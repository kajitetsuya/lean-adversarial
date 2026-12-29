/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/

import Adversarial.Examples.GaussianExpansion
import Adversarial.UniformRemainder

/-!
# Lemma S.1 for the Gaussian location model

For the extension `GaussianLocation.extSetting` at `θ₀ = 0`, with the oracle versions `discExt`,
score `ℓ̇(x) = x`, and `τ = 0`:

* `GaussianLocation.uniformNegligible_remX`, `GaussianLocation.uniformNegligible_remZ`: the two
  remainder processes are negligible uniformly over compacts, by the local linearization theorem of
  `lean-empirical-process` (no entropy condition is needed);
* `GaussianLocation.localExpansion`: the conclusion of Lemma S.1.

Both follow from the Lipschitz sufficient condition
`tendsto_outerLIntegral_empProcSup_remFun_of_lipschitz` with `ρ = 1` and the square-integrable
envelope `|y| + 2`. On `ball 0 1`, with `t = θ 0`, `log D_θ(x) = log Λ(t²/2 − t x)` and
`log(1 − D_θ(T_θ z)) = log Λ(t²/2 + t z)`; both are `(|y| + 2)`-Lipschitz in `θ`
(`abs_log_sigmoid_quad_sub_le`), and since `(log Λ)'(0) = 1 − Λ(0) = 1/2` their gradients at
`0` are `−x/2 = −(1 − D_{θ₀}(x)) x` and `z/2 = D_{θ₀}(T_{θ₀} z) z`.
-/

namespace Adversarial.GaussianLocation

open MeasureTheory ProbabilityTheory Filter Adversarial.Setting
open scoped Topology

local notation "E1" => EuclideanSpace ℝ (Fin 1)

/-! ### The log terms on the ball -/

/-- On the ball, `log D_θ(x) = log Λ(t²/2 + s t x)` with `t = θ 0` and `s = −1`. -/
private theorem log_discExt {θ : E1} (hθ : ‖θ‖ ≤ 1) (x : ℝ) :
    Real.log (discExt θ x) = Real.log (Real.sigmoid (θ 0 ^ 2 / 2 + (-1) * θ 0 * x)) := by
  rw [discExt_eq θ hθ]
  congr 2
  ring

/-- On the ball, `log(1 − D_θ(T_θ z)) = log Λ(t²/2 + s t z)` with `t = θ 0` and `s = 1`. -/
private theorem log_one_sub_discExt {θ : E1} (hθ : ‖θ‖ ≤ 1) (z : ℝ) :
    Real.log (1 - discExt θ (GaussianLocation.extSetting.T θ z)) =
      Real.log (Real.sigmoid (θ 0 ^ 2 / 2 + 1 * θ 0 * z)) := by
  rw [extSetting_T θ hθ, discExt_eq θ hθ, ← Real.sigmoid_neg]
  congr 2
  ring

/-- On the ball, `θ ↦ log Λ(t²/2 + s t y)` is `(|y| + 2)`-Lipschitz, for `|s| ≤ 1`. -/
private theorem lip_aux {s : ℝ} (hs : |s| ≤ 1) {θ θ' : E1} (hθ : ‖θ‖ < 1) (hθ' : ‖θ'‖ < 1)
    (y : ℝ) :
    |Real.log (Real.sigmoid (θ 0 ^ 2 / 2 + s * θ 0 * y)) -
      Real.log (Real.sigmoid (θ' 0 ^ 2 / 2 + s * θ' 0 * y))| ≤ (|y| + 2) * ‖θ - θ'‖ := by
  refine (abs_log_sigmoid_quad_sub_le hs ((abs_apply_le_norm θ).trans hθ.le)
    ((abs_apply_le_norm θ').trans hθ'.le) y).trans ?_
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity : (0 : ℝ) ≤ |y| + 2)
  have h := abs_apply_le_norm (θ - θ')
  simpa using h

/-! ### The gradients at `θ₀ = 0` -/

/-- `t ↦ log Λ(t²/2 + s t y)` has derivative `s y / 2` at `0`. -/
private theorem hasDerivAt_log_sigmoid_quad (s y : ℝ) :
    HasDerivAt (fun t => Real.log (Real.sigmoid (t ^ 2 / 2 + s * t * y))) (s * y / 2) 0 := by
  have hq : HasDerivAt (fun t : ℝ => t ^ 2 / 2 + s * t * y) (s * y) 0 := by
    have h := ((hasDerivAt_pow 2 (0 : ℝ)).div_const 2).add
      (((hasDerivAt_id' (0 : ℝ)).const_mul s).mul_const y)
    convert h using 1
    norm_num
  have e : (0 : ℝ) ^ 2 / 2 + s * 0 * y = 0 := by ring
  have hσ : HasDerivAt (fun t => Real.sigmoid (t ^ 2 / 2 + s * t * y)) (s * y / 4) 0 :=
    ((Real.hasDerivAt_sigmoid _).comp 0 hq).congr_deriv (by rw [e, Real.sigmoid_zero]; ring)
  exact (hσ.log (Real.sigmoid_pos _).ne').congr_deriv (by rw [e, Real.sigmoid_zero]; ring)

/-- `θ ↦ log Λ(t²/2 + s t y)`, `t = θ 0`, has gradient `(s y / 2) e₀` at `0`. -/
private theorem hasGradientAt_log_sigmoid_quad (s y : ℝ) :
    HasGradientAt (fun θ : E1 => Real.log (Real.sigmoid (θ 0 ^ 2 / 2 + s * θ 0 * y)))
      ((s * y / 2) • score 1) 0 :=
  hasGradientAt_apply (g := fun t => Real.log (Real.sigmoid (t ^ 2 / 2 + s * t * y)))
    (hasDerivAt_log_sigmoid_quad s y)

/-- The gradient of `θ ↦ log D_θ(x)` at `θ₀` is `−(1 − D_{θ₀}(x)) ℓ̇(x)`. -/
private theorem hasGradientAt_log_discExt (x : ℝ) :
    HasGradientAt (fun θ => Real.log (discExt θ x))
      (-GaussianLocation.extSetting.scoreX discExt (θ₀E : E1) score x) (θ₀E : E1) := by
  have hv : -GaussianLocation.extSetting.scoreX discExt (θ₀E : E1) score x =
      ((-1) * x / 2) • score 1 := by
    rw [Setting.scoreX, discExt_zero]
    ext i
    rw [Fin.fin_one_eq_zero i]
    simp [score]
    ring
  rw [hv, θ₀E_coe]
  refine (hasGradientAt_log_sigmoid_quad (-1) x).congr_of_eventuallyEq ?_
  filter_upwards [Metric.ball_mem_nhds (0 : E1) one_pos] with θ hθ
  exact log_discExt (mem_ball_zero_iff.1 hθ).le x

/-- The gradient of `θ ↦ log(1 − D_θ(T_θ z))` at `θ₀` is `D_{θ₀}(T_{θ₀} z) ℓ̇(T_{θ₀} z)`
(`scoreZ` with `τ = 0`). -/
private theorem hasGradientAt_log_one_sub_discExt (z : ℝ) :
    HasGradientAt (fun θ => Real.log (1 - discExt θ (GaussianLocation.extSetting.T θ z)))
      (GaussianLocation.extSetting.scoreZ discExt (θ₀E : E1) score 0 z) (θ₀E : E1) := by
  have hv : GaussianLocation.extSetting.scoreZ discExt (θ₀E : E1) score 0 z =
      (1 * z / 2) • score 1 := by
    rw [Setting.scoreZ, extSetting_T_θ₀E, discExt_zero]
    ext i
    rw [Fin.fin_one_eq_zero i]
    simp [score]
    ring
  rw [hv, θ₀E_coe]
  refine (hasGradientAt_log_sigmoid_quad 1 z).congr_of_eventuallyEq ?_
  filter_upwards [Metric.ball_mem_nhds (0 : E1) one_pos] with θ hθ
  exact log_one_sub_discExt (mem_ball_zero_iff.1 hθ).le z

/-! ### Lemma S.1 -/

private theorem measurable_discExt (θ : E1) : Measurable (discExt θ) :=
  (isDisc_discExt θ).1

private theorem discExt_mem_Icc (θ : E1) (x : ℝ) : discExt θ x ∈ Set.Icc 0 1 :=
  ⟨((isDisc_discExt θ).2 x).1.le, ((isDisc_discExt θ).2 x).2.le⟩

private theorem measurable_abs_add_two : Measurable fun y : ℝ => |y| + 2 :=
  (continuous_abs.add continuous_const).measurable

private theorem memLp_abs_add_two : MemLp (fun y : ℝ => |y| + 2) 2 (gaussianReal 0 1) :=
  (memLp_id_gaussianReal' 2 (by norm_num)).norm.add (memLp_const 2)

/-- `remX` is negligible uniformly over compacts, by the Lipschitz condition. -/
theorem uniformNegligible_remX :
    GaussianLocation.extSetting.UniformNegligible
    (GaussianLocation.extSetting.remX discExt (θ₀E : E1) score) :=
  GaussianLocation.extSetting.uniformNegligible_remX_of_tendsto measurable_discExt discExt_mem_Icc
    discExt_ae_eq
    localRegularity.measurable_score localRegularity.memLp_score fun _ hK =>
    tendsto_outerLIntegral_empProcSup_remFun_of_lipschitz GaussianLocation.extSetting.measurable_X
      GaussianLocation.extSetting.indep_X GaussianLocation.extSetting.law_X
      (g := fun θ x => Real.log (discExt θ x))
      (ġ := fun x => -GaussianLocation.extSetting.scoreX discExt (θ₀E : E1) score x)
      (fun θ => (measurable_discExt θ).log)
      (GaussianLocation.extSetting.measurable_scoreX measurable_discExt
      localRegularity.measurable_score).neg one_pos
      measurable_abs_add_two memLp_abs_add_two
      (ae_of_all _ fun x θ hθ θ' hθ' => by
        rw [log_discExt (norm_lt_of_mem_ball hθ).le, log_discExt (norm_lt_of_mem_ball hθ').le]
        exact lip_aux (by norm_num) (norm_lt_of_mem_ball hθ) (norm_lt_of_mem_ball hθ') x)
      (ae_of_all _ hasGradientAt_log_discExt) hK.isBounded (m := fun n => n) tendsto_id

/-- `remZ` (with `τ = 0`) is negligible uniformly over compacts, by the Lipschitz condition. -/
theorem uniformNegligible_remZ :
    GaussianLocation.extSetting.UniformNegligible
    (GaussianLocation.extSetting.remZ discExt (θ₀E : E1) score 0) :=
  GaussianLocation.extSetting.uniformNegligible_remZ_of_tendsto growingSynthetic measurable_discExt
    discExt_mem_Icc discExt_ae_eq localRegularity.measurable_score
    localRegularity.memLp_score MemLp.zero
    fun _ hK => tendsto_outerLIntegral_empProcSup_remFun_of_lipschitz
      GaussianLocation.extSetting.measurable_Z
      GaussianLocation.extSetting.indep_Z GaussianLocation.extSetting.law_Z
      (g := fun θ z => Real.log (1 - discExt θ (GaussianLocation.extSetting.T θ z)))
      (fun θ => (measurable_const.sub
        ((measurable_discExt θ).comp (GaussianLocation.extSetting.measurable_T θ))).log)
      (GaussianLocation.extSetting.measurable_scoreZ measurable_discExt
        localRegularity.measurable_score
        measurable_const) one_pos
      measurable_abs_add_two memLp_abs_add_two
      (ae_of_all _ fun z θ hθ θ' hθ' => by
        rw [log_one_sub_discExt (norm_lt_of_mem_ball hθ).le,
          log_one_sub_discExt (norm_lt_of_mem_ball hθ').le]
        exact lip_aux (by norm_num) (norm_lt_of_mem_ball hθ) (norm_lt_of_mem_ball hθ') z)
      (ae_of_all _ hasGradientAt_log_one_sub_discExt) hK.isBounded growingSynthetic.tendsto_atTop

/-- The conclusion of **Lemma S.1** for the Gaussian location model, from the two remainders
above. -/
theorem localExpansion :
    GaussianLocation.extSetting.LocalExpansion discExt (θ₀E : E1) score 0
      (GaussianLocation.extSetting.adversarialInfo (θ₀E : E1) score hess) :=
  GaussianLocation.extSetting.localExpansion_of_popExpansion measurable_discExt discExt_mem_Icc
    discExt_ae_eq localRegularity.measurable_score
    localRegularity.memLp_score MemLp.zero (by simp) popExpansion uniformNegligible_remX
    uniformNegligible_remZ

end Adversarial.GaussianLocation
