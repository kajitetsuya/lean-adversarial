/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/

import Adversarial.Examples.GaussianExpansion
import Adversarial.LogisticSMM
import Adversarial.LogisticOrth

/-!
# The logistic discriminator in the Gaussian location model

* `GaussianLocation.logisticVar_eq` (Proposition S.4): for the extension
  `GaussianLocation.extSetting` at `θ₀ = 0`, with score `ℓ̇(x) = x` and `P₀ = N(0, 1)`, the variance
  `V = (J' E[XX']⁻¹ J)⁻¹` of the logistic adversarial estimator equals `I⁻¹`, the inverse Fisher
  information, so the limit variance `(1 + κ)V` attains the bound `(1 + κ) I⁻¹` of Corollary 4.
  Here `X̃ = x` on actual data and `X̃_θ = z + θ` on synthetic data, so `G̃ = 1`. By
  `augJac_inv_secondMoment_eq_inv_covMatrix`, `J' E[XX']⁻¹ J = G̃' Cov(X̃)⁻¹ G̃ = Cov(ℓ̇)⁻¹`, and
  `Cov(ℓ̇) = Var(N(0, 1)) = 1 = I`.
* `GaussianLocation.oracleCoeff`, `GaussianLocation.logitDisc_oracleCoeff_eq`,
  `GaussianLocation.logitDisc_oracleCoeff_ae_eq` (Section 4.2.1): the logit class on `(1, x)` is
  correctly specified in `GaussianLocation.setting`. With `λ_θ = (θ²/2, −θ)`, `Λ(λ_θ'X)` equals the
  oracle version `disc θ` pointwise, hence is a version of the oracle `dP₀ / d(P₀ + P_θ)`.
-/

namespace Adversarial.GaussianLocation

open MeasureTheory ProbabilityTheory Matrix Adversarial.Setting
open EmpiricalProcess (covMatrix)

local notation "E1" => EuclideanSpace ℝ (Fin 1)

/-- The covariance matrix of the score under `N(0, 1)` is `1`. -/
private theorem covMat_score : covMatrix (gaussianReal 0 1) score = 1 := by
  ext i j
  rw [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j]
  have h : (fun x : ℝ => (score x).ofLp 0) = id := by
    ext x
    simp [score]
  simp only [covMatrix, Matrix.of_apply, h]
  rw [covariance_self measurable_id.aemeasurable, variance_id_gaussianReal]
  simp

/-- **Proposition S.4** in the Gaussian location model: with `X̃ = x` on actual data and
`X̃_θ = z + θ` on synthetic data (so `G̃ = 1`), the logistic adversarial variance
`V = (J' E[XX']⁻¹ J)⁻¹` is the inverse Fisher information, so the limit variance `(1 + κ)V` of
`Setting.logistic_normality` equals Corollary 4's bound `(1 + κ) I⁻¹`. Its hypotheses `hlin` and
`hlam` are not instantiated. -/
theorem logisticVar_eq :
    ((augJac (1 : Matrix (Fin 1) (Fin 1) ℝ))ᵀ *
        (secondMoment (gaussianReal 0 1) (augment ∘ score))⁻¹ * augJac 1)⁻¹ =
      (GaussianLocation.extSetting.fisherInfo (θ₀E : E1) score)⁻¹ := by
  have hmem : MemLp score 2 (gaussianReal 0 1) := by
    simpa only [extSetting_model_θ₀E] using localRegularity.memLp_score
  rw [augJac_inv_secondMoment_eq_inv_covMatrix (gaussianReal 0 1) hmem, covMat_score, fisherInfo_eq]
  simp

/-- `λ_θ = (θ²/2, −θ)`: the oracle's logit coefficients on the features `(1, x)`. -/
noncomputable def oracleCoeff (θ : Param) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(θ : ℝ) ^ 2 / 2, -(θ : ℝ)]

/-- The pointwise identity behind `logitDisc_oracleCoeff_ae_eq`: the logistic discriminator on
`(1, x)` at `λ_θ` is the oracle version `disc θ` everywhere, not only almost everywhere. With it,
the Gaussian location model's `isDisc_disc` and `paramEntropy` apply to `D = Λ(λ_θ'X)` by rewriting.
-/
theorem logitDisc_oracleCoeff_eq (θ : Param) :
    logitDisc (augment ∘ score) (oracleCoeff θ) = disc θ := by
  funext x
  simp only [logitDisc, disc, Function.comp_apply, oracleCoeff, augment, score, dotProduct]
  congr 1
  simp only [Nat.reduceAdd, Fin.isValue, PiLp.ofLp_single, Fin.sum_univ_two, cons_val_zero,
    Fin.cons_zero, mul_one, cons_val_one, cons_val_fin_one, Fin.cons_one, Pi.single_eq_same,
    neg_mul]
  ring

/-- The logit class on `(1, x)` is correctly specified in the Gaussian location model
`GaussianLocation.setting` (`Θ = [−1, 1]`, the Gaussian location setting of Theorems 1-2, with
oracle version `disc`): at `λ_θ` the logistic discriminator `Λ(λ_θ'X)` is a version of the oracle
`dP₀ / d(P₀ + P_θ)`. So `D_θ = Λ(λ_θ'X)` meets `hDae` of Theorems 2-3. The hypotheses of
`Setting.nearMinOrth_logit` are not instantiated. -/
theorem logitDisc_oracleCoeff_ae_eq (θ : Param) :
    logitDisc (augment ∘ score) (oracleCoeff θ) =ᵐ[setting.P₀ + setting.model θ]
      setting.oracle θ := by
  rw [logitDisc_oracleCoeff_eq]
  exact disc_ae_eq θ

end Adversarial.GaussianLocation
