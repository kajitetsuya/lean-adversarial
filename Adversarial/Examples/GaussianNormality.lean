/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/

import Adversarial.Examples.GaussianLocalExpansion
import Adversarial.Efficiency

/-!
# Theorem 3 and Corollary 4 in the Gaussian location model

The hypotheses of Theorem 3 and Corollary 4 hold in the Gaussian location model of
`GaussianLocation.lean`, moved to the ball `closedBall 0 1 ⊂ ℝ¹` (`GaussianEuclid.lean`), with
`θ₀ = 0`, score `ℓ̇(x) = x`, `ℓ̈ = −1`, `τ = 0`, and `m_n = n` (so `κ = 1`):

* `GaussianLocation.normality`: **Theorem 3** for the model, by `Setting.normality_subset`;
* `GaussianLocation.limitCov_eq_two`: its limit covariance `Ĩ⁻¹ (4 • linVar) Ĩ⁻¹` is `2`;
* `GaussianLocation.efficiency`: **Corollary 4** for the model, by `Setting.efficiency` applied to
  the extension `GaussianLocation.extSetting`. Since `I_{θ₀} = 1` and `T_{θ₀} z = z`, it reads
  `√n θ̂_n = √n (X̄_n − Z̄_n) + o*_P(1) ⇝ N(0, 2)`.

Both use the outside theorems E2, E4, E6, E8, and E9 and, for Lemma S.1, the local
linearization theorem, all proved in `lean-empirical-process`.
-/

namespace Adversarial.GaussianLocation

open MeasureTheory ProbabilityTheory Filter Adversarial.Setting
open scoped Topology
open EmpiricalProcess (DistTendstoOuterProb WeakConv)

local notation "E1" => EuclideanSpace ℝ (Fin 1)

/-- **Theorem 3** in the Gaussian location model, by E2, E4, E6, E8, and E9. The statement is
`normality_subset`'s conclusion with `GaussianLocation.extSetting = settingE.extend θ₀E …`,
`discExt = discE ∘ extendPt`, `τ = 0`, and `κ = 1`; `limitCov_eq_two` shows that the covariance is
`2`. -/
theorem normality :
    DistTendstoOuterProb (fun _ => settingE.μ)
        (fun (n : ℕ) ω => Real.sqrt n • ((θhatE n ω : E1) - (θ₀E : E1)))
        (fun n ω => matVec (2 •
          (GaussianLocation.extSetting.adversarialInfo (θ₀E : E1) score hess)⁻¹)
          (GaussianLocation.extSetting.linTerm discExt (θ₀E : E1) score 0 n ω))
        atTop ∧
      WeakConv (fun _ => settingE.μ)
        (fun (n : ℕ) ω => Real.sqrt n • ((θhatE n ω : E1) - (θ₀E : E1))) atTop
        (multivariateGaussian 0
          ((GaussianLocation.extSetting.adversarialInfo (θ₀E : E1) score hess)⁻¹ *
          (4 • GaussianLocation.extSetting.linVar discExt (θ₀E : E1) score 0 1) *
          (GaussianLocation.extSetting.adversarialInfo (θ₀E : E1) score hess)⁻¹)) :=
  settingE.normality_subset growingSynthetic θ₀E one_pos closedBall_subset_paramE
    (fun θ => (isDisc_discE θ).1)
    (fun θ x => ⟨((isDisc_discE θ).2 x).1.le, ((isDisc_discE θ).2 x).2.le⟩) discE_ae_eq
    localRegularity measurable_const MemLp.zero (integral_zero _ _) localExpansion
    (fun _ _ => isDisc_discE) nearMinOrth_discE boundedOuterProb_sqrt_mul_norm_θhatE_sub

/-- The covariance of the limit in `normality` is `Ĩ⁻¹ (4 • linVar) Ĩ⁻¹ = 2`. -/
theorem limitCov_eq_two : (GaussianLocation.extSetting.adversarialInfo (θ₀E : E1) score hess)⁻¹ *
    (4 • GaussianLocation.extSetting.linVar discExt (θ₀E : E1) score 0 1) *
    (GaussianLocation.extSetting.adversarialInfo (θ₀E : E1) score hess)⁻¹ = 2 := by
  rw [GaussianLocation.extSetting.linVar_eq_smul_fisherInfo extSetting_P₀_eq_model discExt_zero
    localRegularity, fisherInfo_eq,
    adversarialInfo_eq, inv_one, one_mul, mul_one, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  norm_num [two_smul]

/-- **Corollary 4** in the Gaussian location model, by E2, E4, E6, E8, and E9:
`√n θ̂_n = √n (X̄_n − Z̄_n) + o*_P(1) ⇝ N(0, 2)`. -/
theorem efficiency :
    DistTendstoOuterProb (fun _ => settingE.μ)
        (fun (n : ℕ) ω => Real.sqrt n • ((θhatE n ω : E1) - (θ₀E : E1)))
        (fun (n : ℕ) ω => Real.sqrt n •
          ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, score (setting.X i ω) -
            (n : ℝ)⁻¹ • ∑ j ∈ Finset.range n, score (setting.Z j ω))) atTop ∧
      WeakConv (fun _ => settingE.μ)
        (fun (n : ℕ) ω => Real.sqrt n • ((θhatE n ω : E1) - (θ₀E : E1))) atTop
        (multivariateGaussian 0 (2 : Matrix (Fin 1) (Fin 1) ℝ)) := by
  obtain ⟨h1, h2⟩ := GaussianLocation.extSetting.efficiency growingSynthetic (θ₀E : E1)
    (fun θ => (isDisc_discExt θ).1)
    (fun θ x => ⟨((isDisc_discExt θ).2 x).1.le, ((isDisc_discExt θ).2 x).2.le⟩) discExt_ae_eq
    extSetting_P₀_eq_model discExt_zero localRegularity localExpansion (fun _ _ => isDisc_discExt)
    nearMinOrth_discExt boundedOuterProb_sqrt_mul_norm_θhatE_sub
  have hlin : (fun (n : ℕ) ω => matVec (GaussianLocation.extSetting.fisherInfo (θ₀E : E1) score)⁻¹
      (Real.sqrt n • ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, score (GaussianLocation.extSetting.X i ω) -
        (GaussianLocation.extSetting.m n : ℝ)⁻¹ •
          ∑ j ∈ Finset.range (GaussianLocation.extSetting.m n),
          score (GaussianLocation.extSetting.T (θ₀E : E1) (GaussianLocation.extSetting.Z j ω))))) =
      fun (n : ℕ) ω => Real.sqrt n •
        ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, score (setting.X i ω) -
          (n : ℝ)⁻¹ • ∑ j ∈ Finset.range n, score (setting.Z j ω)) := by
    funext n ω
    simp only [fisherInfo_eq, inv_one, matVec, Matrix.one_mulVec, WithLp.toLp_ofLp,
      extSetting_T_θ₀E]
    -- `GaussianLocation.extSetting.X ≡ setting.X`, `GaussianLocation.extSetting.Z ≡ setting.Z`, and
    -- `GaussianLocation.extSetting.m n ≡ n`.
    rfl
  have hcov : (1 + 1 : ℝ) • (GaussianLocation.extSetting.fisherInfo (θ₀E : E1) score)⁻¹ = 2 := by
    rw [fisherInfo_eq, inv_one]
    norm_num [two_smul]
  rw [hlin] at h1
  rw [hcov] at h2
  exact ⟨h1, h2⟩

end Adversarial.GaussianLocation
