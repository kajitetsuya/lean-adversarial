/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/

import Adversarial.Examples.GaussianDQM
import Adversarial.SmoothExpansion
import Adversarial.CorrectSpecification
import EmpiricalProcess.Statistics.MEstimatorsNormalityExamples

/-!
# Assumption 5 and the population expansion for the Gaussian location model

For the extension `GaussianLocation.extSetting` at `θ₀ = 0`, with Lebesgue measure, score
`ℓ̇(x) = x`, and second derivative `ℓ̈(x) = −1`:

* `GaussianLocation.fisherInfo_eq`, `GaussianLocation.adversarialInfo_eq`: `I = Ĩ = 1`;
* `GaussianLocation.localRegularity`: Assumption 5;
* `GaussianLocation.isLocalMin_oracleCrit`: `M` has a local minimum at `θ₀` (correct specification);
* `GaussianLocation.popExpansion`: `M(θ₀ + g) − M(θ₀) = g'Ĩg/4 + o(‖g‖²)`, by
  `Setting.popExpansion_of_smooth`.

Write `φ_c` for the `N(c, 1)` density. The oracle at `θ₀` is `1/2`, so the integrand of `Ĩ` is
`x²/2 + (x² − 1) log(1/2)`. For the expansion, `p_θ = φ_{θ 0}`, `∇p_θ(x) = (x − θ 0) φ_{θ 0}(x)`,
and `∇²p_θ(x) = ((x − θ 0)² − 1) φ_{θ 0}(x)`. Since `|log(b/(a + b))| ≤ a/b`, the Hessian of
`θ ↦ φ(φ₀(x), φ_{θ 0}(x))` is at most `(x − t)² φ_t(x) + φ₀(x)((x − t)² + 1)` with `t = θ 0`,
and `φ_t(x) ≤ e^{|x|} φ₀(x)` for `|t| ≤ 1`.
-/

namespace Adversarial.GaussianLocation

open MeasureTheory ProbabilityTheory Filter Adversarial.Setting
open scoped Topology InnerProductSpace
open EmpiricalProcess.MEstimators (gaussMean_integral_sq)

local notation "E1" => EuclideanSpace ℝ (Fin 1)

/-! ### Vocabulary on `ℝ¹` -/

private theorem score_apply (x : ℝ) (i : Fin 1) : (score x).ofLp i = x := by
  rw [Fin.fin_one_eq_zero i]
  simp [score]

private theorem score_eq_smul (x : ℝ) : score x = x • score 1 := by
  ext i
  rw [Fin.fin_one_eq_zero i]
  simp [score]

private theorem norm_score (x : ℝ) : ‖score x‖ = |x| := by
  rw [score, PiLp.norm_single, Real.norm_eq_abs]

private theorem measurable_score : Measurable score := by
  have h : score = fun x : ℝ => x • score 1 := funext score_eq_smul
  rw [h]
  exact measurable_id.smul_const _

/-! ### `I` and `Ĩ` -/

private theorem integrable_sq_gaussianReal :
    Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) :=
  (memLp_id_gaussianReal' 2 (by norm_num)).integrable_sq

/-- The oracle at `θ₀` is `1/2`, `P_{θ₀}`-a.e. -/
theorem oracle_ae_eq_half :
    ∀ᵐ x ∂GaussianLocation.extSetting.model (θ₀E : E1),
    GaussianLocation.extSetting.oracle (θ₀E : E1) x = 1 / 2 := by
  have h := ae_mono (Measure.le_add_left le_rfl) (discExt_ae_eq (θ₀E : E1))
  filter_upwards [h] with x hx
  rw [← hx, discExt_zero]

/-- The integrand of `Ĩ` is `x²/2 + (x² − 1) log(1/2)`, `P_{θ₀}`-a.e. -/
private theorem tilde_ae (i j : Fin 1) :
    GaussianLocation.extSetting.adversarialInfoIntegrand (θ₀E : E1) score hess i j
      =ᵐ[GaussianLocation.extSetting.model (θ₀E : E1)]
      fun x => x ^ 2 / 2 + (x ^ 2 - 1) * Real.log (1 / 2) := by
  filter_upwards [oracle_ae_eq_half] with x hx
  rw [adversarialInfoIntegrand, hx, score_apply, score_apply, Fin.fin_one_eq_zero i,
    Fin.fin_one_eq_zero j]
  simp only [hess, Matrix.neg_apply, Matrix.one_apply_eq]
  norm_num
  ring

private theorem integrable_tilde_aux :
    Integrable (fun x : ℝ => x ^ 2 / 2 + (x ^ 2 - 1) * Real.log (1 / 2)) (gaussianReal 0 1) :=
  (integrable_sq_gaussianReal.div_const _).add
    ((integrable_sq_gaussianReal.sub (integrable_const _)).mul_const _)

private theorem integral_tilde_aux :
    ∫ x, (x ^ 2 / 2 + (x ^ 2 - 1) * Real.log (1 / 2)) ∂gaussianReal 0 1 = 1 / 2 := by
  have h1 : Integrable (fun x : ℝ => x ^ 2 / 2) (gaussianReal 0 1) :=
    integrable_sq_gaussianReal.div_const _
  have h2 : Integrable (fun x : ℝ => (x ^ 2 - 1) * Real.log (1 / 2)) (gaussianReal 0 1) :=
    (integrable_sq_gaussianReal.sub (integrable_const 1)).mul_const _
  have h3 : Integrable (fun x : ℝ => (1 : ℝ)) (gaussianReal 0 1) := integrable_const 1
  rw [integral_add h1 h2, integral_div, integral_mul_const,
    integral_sub integrable_sq_gaussianReal h3, gaussMean_integral_sq]
  simp

/-- The Fisher information is `I = 1`. -/
theorem fisherInfo_eq : GaussianLocation.extSetting.fisherInfo (θ₀E : E1) score = 1 := by
  ext i j
  rw [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j]
  simp only [fisherInfo, secondMoment, Matrix.of_apply, score_apply, Matrix.one_apply_eq,
    extSetting_model_θ₀E]
  rw [← gaussMean_integral_sq]
  simp only [sq]

/-- The curvature matrix is `Ĩ = 1`. -/
theorem adversarialInfo_eq :
    GaussianLocation.extSetting.adversarialInfo (θ₀E : E1) score hess = 1 := by
  ext i j
  rw [adversarialInfo, Matrix.of_apply, integral_congr_ae (tilde_ae i j), extSetting_model_θ₀E,
    integral_tilde_aux, Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j, Matrix.one_apply_eq]
  norm_num

/-- **Assumption 5** for the Gaussian location model. -/
theorem localRegularity :
    GaussianLocation.extSetting.LocalRegularity volume (θ₀E : E1) score hess where
  sigmaFinite := inferInstance
  ac θ := by
    rw [extSetting_model_eq, model_eq]
    exact gaussianReal_absolutelyContinuous _ one_ne_zero
  measurable_score := measurable_score
  memLp_score := by
    rw [extSetting_model_θ₀E]
    refine (memLp_id_gaussianReal' 2 (by norm_num)).of_le measurable_score.aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [norm_score, id, Real.norm_eq_abs]
  measurable_hess := measurable_const
  integrable_hess i j := by
    rw [extSetting_model_θ₀E]
    exact integrable_const _
  integrable_adversarialInfoIntegrand i j := by
    refine Integrable.congr ?_ (tilde_ae i j).symm
    rw [extSetting_model_θ₀E]
    exact integrable_tilde_aux
  uniformDQM := uniformDQM
  twiceDQM := twiceDQM
  info_eq := by
    rw [fisherInfo_eq, extSetting_model_θ₀E]
    ext i j
    rw [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j]
    simp [hess]
  posDef := by
    rw [adversarialInfo_eq]
    exact Matrix.PosDef.one

/-! ### The population expansion -/

/-- `∂_c φ_c(x) = (x − c) φ_c(x)`. -/
private theorem hasDerivAt_pdf (x c : ℝ) :
    HasDerivAt (fun c => gaussianPDFReal c 1 x) ((x - c) * gaussianPDFReal c 1 x) c := by
  have h := ((((hasDerivAt_id c).const_sub x).pow 2).neg.div_const 2).exp.const_mul
    (Real.sqrt (2 * Real.pi))⁻¹
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one]
  convert h using 1
  · funext y
    simp only [Pi.pow_apply, Pi.neg_apply, id]
  · simp only [Pi.pow_apply, Pi.neg_apply, id]
    push_cast
    ring_nf

/-- `∂_c ((x − c) φ_c(x)) = ((x − c)² − 1) φ_c(x)`. -/
private theorem hasDerivAt_pdf' (x c : ℝ) :
    HasDerivAt (fun c => (x - c) * gaussianPDFReal c 1 x)
      (((x - c) ^ 2 - 1) * gaussianPDFReal c 1 x) c := by
  have h := ((hasDerivAt_id c).const_sub x).mul (hasDerivAt_pdf x c)
  convert h using 1
  · funext y
    simp only [Pi.mul_apply, id]
  · simp only [id]
    ring

private theorem continuous_pdf (x : ℝ) : Continuous fun c => gaussianPDFReal c 1 x :=
  continuous_iff_continuousAt.2 fun c => (hasDerivAt_pdf x c).continuousAt

/-- A function of `θ 0` has gradient `g'(θ 0) e₀`. -/
theorem hasGradientAt_apply {g : ℝ → ℝ} {g' : ℝ} {θ : E1} (h : HasDerivAt g g' (θ 0)) :
    HasGradientAt (fun θ' : E1 => g (θ' 0)) (g' • score 1) θ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (h.comp_hasFDerivAt θ (EuclideanSpace.proj (0 : Fin 1) : E1 →L[ℝ] ℝ).hasFDerivAt
    ).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v => ?_
  simp [score, EuclideanSpace.inner_single_left]

/-- The derivative of `θ ↦ g(θ 0) e₀` is `g'(θ 0)` times the identity. -/
private theorem hasFDerivAt_apply_smul {g : ℝ → ℝ} {g' : ℝ} {θ : E1}
    (h : HasDerivAt g g' (θ 0)) :
    HasFDerivAt (fun θ' : E1 => g (θ' 0) • score 1)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (g' • (1 : Matrix (Fin 1) (Fin 1) ℝ))) θ := by
  refine ((h.comp_hasFDerivAt θ (EuclideanSpace.proj (0 : Fin 1) : E1 →L[ℝ] ℝ).hasFDerivAt
    ).smul_const (score 1)).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v => ?_
  ext i
  rw [Fin.fin_one_eq_zero i]
  simp [score]

/-- `φ_t(x) = φ₀(x) e^{tx − t²/2}`. -/
theorem gaussianPDFReal_eq_mul_exp (t x : ℝ) :
    gaussianPDFReal t 1 x = gaussianPDFReal 0 1 x * Real.exp (t * x - t ^ 2 / 2) := by
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one]
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

/-- `φ_t(x) ≤ e^{|x|} φ₀(x)` for `|t| ≤ 1`. -/
private theorem pdf_le {t : ℝ} (ht : |t| ≤ 1) (x : ℝ) :
    gaussianPDFReal t 1 x ≤ gaussianPDFReal 0 1 x * Real.exp |x| := by
  rw [gaussianPDFReal_eq_mul_exp]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (gaussianPDFReal_nonneg _ _ _)
  have h1 : t * x ≤ |t| * |x| := by rw [← abs_mul]; exact le_abs_self _
  have h2 : |t| * |x| ≤ |x| := mul_le_of_le_one_left (abs_nonneg _) ht
  have h3 : 0 ≤ t ^ 2 / 2 := by positivity
  linarith

/-- `|log(b/(a + b))| ≤ a/b`. -/
private theorem abs_log_div_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    |Real.log (b / (a + b))| ≤ a / b := by
  have hab : 0 < a + b := by linarith
  have hl1 : Real.log (b / (a + b)) ≤ 0 :=
    Real.log_nonpos (by positivity) ((div_le_one hab).2 (by linarith))
  have hl2 : -(a / b) ≤ Real.log (b / (a + b)) := by
    have h := Real.one_sub_inv_le_log_of_pos (div_pos hb hab)
    have e : 1 - (b / (a + b))⁻¹ = -(a / b) := by
      field_simp
      ring
    linarith
  rw [abs_of_nonpos hl1]
  linarith

/-- The Hessian of `ψ`, abstractly: `a/(b(a + b)) (rb)² + log(b/(a + b)) qb`. -/
private theorem abs_hess_le {a b r q : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    |a / (b * (a + b)) * ((r * b) * (r * b)) + Real.log (b / (a + b)) * (q * b)| ≤
      r ^ 2 * b + a * |q| := by
  have hab : 0 < a + b := by linarith
  have e1 : a / (b * (a + b)) * ((r * b) * (r * b)) = r ^ 2 * b * (a / (a + b)) := by
    field_simp
  have h1 : 0 ≤ a / (a + b) := by positivity
  have h2 : a / (a + b) ≤ 1 := (div_le_one hab).2 (by linarith)
  have hr : 0 ≤ r ^ 2 * b := by positivity
  have hl := abs_log_div_le ha hb
  have hq : 0 ≤ |q| * b := by positivity
  calc _ ≤ |a / (b * (a + b)) * ((r * b) * (r * b))| + |Real.log (b / (a + b)) * (q * b)| :=
        abs_add_le _ _
    _ = r ^ 2 * b * (a / (a + b)) + |Real.log (b / (a + b))| * (|q| * b) := by
        rw [e1, abs_of_nonneg (mul_nonneg hr h1), abs_mul, abs_mul, abs_of_pos hb]
    _ ≤ r ^ 2 * b * 1 + a / b * (|q| * b) :=
        add_le_add (mul_le_mul_of_nonneg_left h2 hr) (mul_le_mul_of_nonneg_right hl hq)
    _ = r ^ 2 * b + a * |q| := by
        field_simp

/-- The dominating function `G(x) = 3 φ₀(x) e^{3(|x| + 2)}`. -/
private theorem hess_le_G {t : ℝ} (ht : |t| ≤ 1) (x : ℝ) :
    (x - t) ^ 2 * gaussianPDFReal t 1 x + gaussianPDFReal 0 1 x * |(x - t) ^ 2 - 1| ≤
      3 * (gaussianPDFReal 0 1 x * Real.exp (3 * (|x| + 2))) := by
  set φ := gaussianPDFReal 0 1 x
  have hφ : 0 ≤ φ := gaussianPDFReal_nonneg _ _ _
  set Y := |x| + 1
  have hY : 0 ≤ Y := by positivity
  have hxt : |x - t| ≤ Y := by
    have := abs_sub (x) t
    simp only [Y]
    linarith
  have hQ : (x - t) ^ 2 ≤ Real.exp (2 * Y) := by
    have hY2 := pow_le_exp_mul hY 2
    push_cast at hY2
    calc (x - t) ^ 2 = |x - t| ^ 2 := (sq_abs _).symm
      _ ≤ Y ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hxt 2
      _ ≤ Real.exp (2 * Y) := hY2
  have hQ0 : 0 ≤ (x - t) ^ 2 := sq_nonneg _
  have hq : |(x - t) ^ 2 - 1| ≤ (x - t) ^ 2 + 1 := by
    rw [abs_le]
    constructor <;> linarith
  set B := Real.exp (3 * (|x| + 2))
  have hB1 : Real.exp (2 * Y) * Real.exp |x| ≤ B := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by simp only [Y]; linarith [abs_nonneg x])
  have hB2 : Real.exp (2 * Y) ≤ B := Real.exp_le_exp.2 (by simp only [Y]; linarith [abs_nonneg x])
  have hB3 : 1 ≤ B := Real.one_le_exp (by positivity)
  have e1 : (x - t) ^ 2 * gaussianPDFReal t 1 x ≤ φ * B :=
    calc (x - t) ^ 2 * gaussianPDFReal t 1 x ≤ Real.exp (2 * Y) * (φ * Real.exp |x|) :=
          mul_le_mul hQ (pdf_le ht x) (gaussianPDFReal_nonneg _ _ _) (Real.exp_pos _).le
      _ = φ * (Real.exp (2 * Y) * Real.exp |x|) := by ring
      _ ≤ φ * B := mul_le_mul_of_nonneg_left hB1 hφ
  have e2 : φ * |(x - t) ^ 2 - 1| ≤ φ * (B + B) :=
    mul_le_mul_of_nonneg_left (hq.trans (add_le_add (hQ.trans hB2) hB3)) hφ
  linarith

private theorem integrable_G :
    Integrable (fun x => 3 * (gaussianPDFReal 0 1 x * Real.exp (3 * (|x| + 2)))) volume := by
  have h := integrable_exp_mul_abs_add_two 3
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, integrable_withDensity_iff_integrable_smul'
    (measurable_gaussianPDF 0 1) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at h
  simp_rw [toReal_gaussianPDF, smul_eq_mul] at h
  exact h.const_mul 3

/-- `M` has a local minimum at `θ₀`: by correct specification, `M(θ) ≥ M(θ₀)` for every `θ`
(`half_mul_hellDist_sq_le_popCrit_sub`). -/
theorem isLocalMin_oracleCrit : IsLocalMin GaussianLocation.extSetting.oracleCrit (θ₀E : E1) := by
  have h₀ : GaussianLocation.extSetting.model (θ₀E : E1) = GaussianLocation.extSetting.P₀ :=
    extSetting_P₀_eq_model.symm
  refine Filter.Eventually.of_forall fun θ => ?_
  have h := GaussianLocation.extSetting.half_mul_hellDist_sq_le_popCrit_sub (θ₀E : E1) h₀ θ
  have h2 := sq_nonneg (hellDist (GaussianLocation.extSetting.model θ)
    (GaussianLocation.extSetting.model (θ₀E : E1)))
  change popCrit _ _ _ ≤ popCrit _ _ _
  linarith

/-- The population expansion for the Gaussian location model. -/
theorem popExpansion :
    GaussianLocation.extSetting.PopExpansion (θ₀E : E1)
    (GaussianLocation.extSetting.adversarialInfo (θ₀E : E1) score hess) := by
  have h00 : (θ₀E : E1) 0 = 0 := by rw [θ₀E_coe]; rfl
  refine GaussianLocation.extSetting.popExpansion_of_smooth (ν := volume)
    (p₀ := gaussianPDFReal 0 1)
    (measurable_gaussianPDFReal 0 1) (fun x => gaussianPDFReal_nonneg _ _ _)
    (by rw [extSetting_P₀, gaussianReal_of_var_ne_zero 0 one_ne_zero]; rfl) one_pos
    (p := fun θ x => gaussianPDFReal (θ 0) 1 x)
    (p' := fun θ x => ((x - θ 0) * gaussianPDFReal (θ 0) 1 x) • score 1)
    (p'' := fun θ x => (((x - θ 0) ^ 2 - 1) * gaussianPDFReal (θ 0) 1 x) •
      (1 : Matrix (Fin 1) (Fin 1) ℝ))
    (fun θ _ => measurable_gaussianPDFReal _ _) (fun θ _ x => gaussianPDFReal_nonneg _ _ _)
    (fun θ _ x => iff_of_true (gaussianPDFReal_pos _ _ _ one_ne_zero)
      (gaussianPDFReal_pos _ _ _ one_ne_zero))
    (fun θ hθ => by
      rw [extSetting_model θ (norm_lt_of_mem_ball hθ).le, gaussianReal_of_var_ne_zero _ one_ne_zero]
      rfl)
    (fun θ _ x => hasGradientAt_apply (hasDerivAt_pdf x (θ 0)))
    (fun θ _ x => hasFDerivAt_apply_smul (hasDerivAt_pdf' x (θ 0)))
    (fun x => ((((continuous_const.sub continuous_id).pow 2).sub continuous_const).mul
      (continuous_pdf x)).continuousAt.comp
        ((EuclideanSpace.proj (0 : Fin 1) : E1 →L[ℝ] ℝ).continuous.continuousAt) |>.smul
          continuousAt_const)
    (((measurable_id.sub_const _).mul (measurable_gaussianPDFReal _ _)).smul_const _)
    (fun i j => by
      simp only [Matrix.smul_apply, smul_eq_mul]
      exact (((measurable_id.sub_const _).pow_const 2).sub_const _).mul
        (measurable_gaussianPDFReal _ _) |>.mul_const _)
    integrable_G (fun θ hθ x i j => ?_) (ae_of_all _ fun x => ?_)
    (ae_of_all _ fun x i j => ?_) isLocalMin_oracleCrit
  · have ht := (abs_apply_le_norm θ).trans (norm_lt_of_mem_ball hθ).le
    rw [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j]
    simp only [WithLp.ofLp_smul, Pi.smul_apply, score_apply, smul_eq_mul, mul_one,
      Matrix.smul_apply, Matrix.one_apply_eq]
    exact (abs_hess_le (gaussianPDFReal_nonneg _ _ _) (gaussianPDFReal_pos _ _ _ one_ne_zero)).trans
      (hess_le_G ht x)
  · simp only [h00, sub_zero]
    rw [score_eq_smul x, smul_smul, mul_comm]
  · rw [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j]
    simp only [h00, sub_zero, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      score_apply, hess, Matrix.neg_apply]
    ring

end Adversarial.GaussianLocation
