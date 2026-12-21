/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/

import Adversarial.Examples.GaussLemmaS1
import Adversarial.Efficiency

/-!
# Theorem 3 and Corollary 4 in the Gaussian location model

The hypotheses of Theorem 3 and Corollary 4 hold in the Gaussian location model of
`GaussLocation.lean`, moved to the ball `closedBall 0 1 ⊂ ℝ¹` (`GaussEuclid.lean`), with
`θ₀ = 0`, score `ℓ̇(x) = x`, `ℓ̈ = −1`, `τ = 0`, and `m_n = n` (so `κ = 1`):

* `GaussLoc.normality`: **Theorem 3** for the model, by `Setting.normality_subset`;
* `GaussLoc.normality_cov`: its limit covariance `Ĩ⁻¹ (4 • linVar) Ĩ⁻¹` is `2`;
* `GaussLoc.efficiency`: **Corollary 4** for the model, by `Setting.efficiency` applied to the
  extension `GaussLoc.ext`. Since `I_{θ₀} = 1` and `T_{θ₀} z = z`, it reads
  `√n θ̂_n = √n (X̄_n − Z̄_n) + o*_P(1) ⇝ N(0, 2)`.

Both use the outside theorems E2, E4, E6, E8, and E9 and, for Lemma S.1, the local
linearization theorem, all proved in `lean-empirical-process`.
-/

namespace Adversarial.GaussLoc

open MeasureTheory ProbabilityTheory Filter Adversarial.Setting
open scoped Topology
open EmpiricalProcess (DistTendstoOuterProb WeakConv)

local notation "E1" => EuclideanSpace ℝ (Fin 1)

/-- **Theorem 3** in the Gaussian location model, by E2, E4, E6, E8, and E9. The statement is
`normality_subset`'s conclusion with `GaussLoc.ext = settingE.extend θ₀E …`,
`discX = discE ∘ extendPt`, `τ = 0`, and `κ = 1`; `normality_cov` shows that the covariance is
`2`. -/
theorem normality :
    DistTendstoOuterProb (fun _ => settingE.μ)
        (fun (n : ℕ) ω => Real.sqrt n • ((θhatE n ω : E1) - (θ₀E : E1)))
        (fun n ω => matVec (2 • (GaussLoc.ext.tildeInfo (θ₀E : E1) score hess)⁻¹)
          (GaussLoc.ext.linTerm discX (θ₀E : E1) score 0 n ω))
        atTop ∧
      WeakConv (fun _ => settingE.μ)
        (fun (n : ℕ) ω => Real.sqrt n • ((θhatE n ω : E1) - (θ₀E : E1))) atTop
        (multivariateGaussian 0 ((GaussLoc.ext.tildeInfo (θ₀E : E1) score hess)⁻¹ *
          (4 • GaussLoc.ext.linVar discX (θ₀E : E1) score 0 1) *
          (GaussLoc.ext.tildeInfo (θ₀E : E1) score hess)⁻¹)) :=
  settingE.normality_subset growingSynthetic θ₀E one_pos hrE
    (fun θ => (isDisc_discE θ).1)
    (fun θ x => ⟨((isDisc_discE θ).2 x).1.le, ((isDisc_discE θ).2 x).2.le⟩) discE_ae_eq
    assumption5 measurable_const MemLp.zero (integral_zero _ _) localExpansion
    (fun _ _ => isDisc_discE) nearMinOrthE rateE

/-- The covariance of the limit in `normality` is `Ĩ⁻¹ (4 • linVar) Ĩ⁻¹ = 2`. -/
theorem normality_cov : (GaussLoc.ext.tildeInfo (θ₀E : E1) score hess)⁻¹ *
    (4 • GaussLoc.ext.linVar discX (θ₀E : E1) score 0 1) *
    (GaussLoc.ext.tildeInfo (θ₀E : E1) score hess)⁻¹ = 2 := by
  rw [GaussLoc.ext.linVar_eq_of_correct ext_P₀_eq_model discX_zero assumption5, fisherInfo_eq,
    tildeInfo_eq, inv_one, one_mul, mul_one, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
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
  obtain ⟨h1, h2⟩ := GaussLoc.ext.efficiency growingSynthetic (θ₀E : E1)
    (fun θ => (isDisc_discX θ).1)
    (fun θ x => ⟨((isDisc_discX θ).2 x).1.le, ((isDisc_discX θ).2 x).2.le⟩) discX_ae_eq
    ext_P₀_eq_model discX_zero assumption5 localExpansion (fun _ _ => isDisc_discX)
    nearMinOrth_ext rateE
  have hlin : (fun (n : ℕ) ω => matVec (GaussLoc.ext.fisherInfo (θ₀E : E1) score)⁻¹
      (Real.sqrt n • ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, score (GaussLoc.ext.X i ω) -
        (GaussLoc.ext.m n : ℝ)⁻¹ • ∑ j ∈ Finset.range (GaussLoc.ext.m n),
          score (GaussLoc.ext.T (θ₀E : E1) (GaussLoc.ext.Z j ω))))) =
      fun (n : ℕ) ω => Real.sqrt n •
        ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, score (setting.X i ω) -
          (n : ℝ)⁻¹ • ∑ j ∈ Finset.range n, score (setting.Z j ω)) := by
    funext n ω
    simp only [fisherInfo_eq, inv_one, matVec, Matrix.one_mulVec, WithLp.toLp_ofLp, ext_T_θ₀E]
    -- `GaussLoc.ext.X ≡ setting.X`, `GaussLoc.ext.Z ≡ setting.Z`, and `GaussLoc.ext.m n ≡ n`.
    rfl
  have hcov : (1 + 1 : ℝ) • (GaussLoc.ext.fisherInfo (θ₀E : E1) score)⁻¹ = 2 := by
    rw [fisherInfo_eq, inv_one]
    norm_num [two_smul]
  rw [hlin] at h1
  rw [hcov] at h2
  exact ⟨h1, h2⟩

end Adversarial.GaussLoc
