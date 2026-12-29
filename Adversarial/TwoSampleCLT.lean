/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/

import Adversarial.LocalAsymptotics
import EmpiricalProcess.Bootstrap.FiniteDim
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Independence.CharacteristicFunction

/-!
# The linear term of Theorem 3 and the two-sample CLT

The linear term `Zₙ = √n [ℙ₀(1 − D_{θ₀})ℓ̇ − ℙ_{θ₀} D_{θ₀}ℓ̇ − ℙ̃₀τ]` of Theorem 3 (PDF p. 31) is a
difference of two independent sample means. Its limit covariance is `linVar`, and
`Setting.tendstoInDistribution_linTerm` is the two-sample CLT `Zₙ ⇝ N(0, linVar)`, proved from E6
(`EmpiricalProcess.tendstoInDistribution_empiricalVec`) for each sample, Slutsky for the
deterministic factor `√(n/m n) → √κ`, and characteristic functions for the independent sum.
-/

universe u v

namespace Adversarial

open MeasureTheory ProbabilityTheory Set Filter Topology Matrix
open scoped ENNReal NNReal InnerProductSpace
open EmpiricalProcess (empiricalVec empiricalCovMatrix covMatrix posSemidef_covMatrix)

variable {k : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin k)

/-- Covariance matrices only see their argument up to null sets. -/
private theorem covMat_congr_ae {α : Type*} [MeasurableSpace α] {P : Measure α} {f g : α → E}
    (h : f =ᵐ[P] g) : covMatrix P f = covMatrix P g := by
  have hc : ∀ i, (fun x => (f x).ofLp i) =ᵐ[P] fun x => (g x).ofLp i := fun i =>
    h.mono fun x hx => by simp only [hx]
  ext i j
  simp only [covMatrix, of_apply, covariance]
  rw [integral_congr_ae (hc i), integral_congr_ae (hc j)]
  refine integral_congr_ae ?_
  filter_upwards [hc i, hc j] with x h1 h2
  rw [h1, h2]

namespace Setting

variable {Ω : Type u} {𝒳 𝒵 : Type v} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
  [MeasurableSpace 𝒵] (S : Setting Ω 𝒳 𝒵 (EuclideanSpace ℝ (Fin k)))

/-- The actual-sample part `(1 − D_{θ₀}) ℓ̇`. It does not use the setting; the explicit `_S` lets
it be written `S.scoreX`. -/
noncomputable def scoreX (_S : Setting Ω 𝒳 𝒵 E) (D : E → 𝒳 → ℝ) (θ₀ : E) (ℓ : 𝒳 → E) (x : 𝒳) :
    E :=
  (1 - D θ₀ x) • ℓ x

/-- The synthetic-sample part `D_{θ₀} ℓ̇ ∘ T_{θ₀} + τ`. -/
noncomputable def scoreZ (D : E → 𝒳 → ℝ) (θ₀ : E) (ℓ : 𝒳 → E) (τ : 𝒵 → E) (z : 𝒵) : E :=
  D θ₀ (S.T θ₀ z) • ℓ (S.T θ₀ z) + τ z

/-- `Zₙ = √n [ℙ₀(1 − D_{θ₀})ℓ̇ − ℙ_{θ₀} D_{θ₀}ℓ̇ − ℙ̃₀τ]` (uncentered, as printed on PDF p. 31). -/
noncomputable def linTerm (D : E → 𝒳 → ℝ) (θ₀ : E) (ℓ : 𝒳 → E) (τ : 𝒵 → E) (n : ℕ) (ω : Ω) : E :=
  Real.sqrt n • ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, S.scoreX D θ₀ ℓ (S.X i ω) -
    (S.m n : ℝ)⁻¹ • ∑ j ∈ Finset.range (S.m n), S.scoreZ D θ₀ ℓ τ (S.Z j ω))

/-- `Cov_{P₀}((1 − D)ℓ̇) + κ Cov_{P̃₀}(Dℓ̇ ∘ T + τ)`, the limit covariance of `Zₙ`; the paper's
`V` is `4 •` this, corrected (item 11 of `docs/Deviations.md`). -/
noncomputable def linVar (D : E → 𝒳 → ℝ) (θ₀ : E) (ℓ : 𝒳 → E) (τ : 𝒵 → E) (κ : ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  covMatrix S.P₀ (S.scoreX D θ₀ ℓ) + κ • covMatrix S.Pz (S.scoreZ D θ₀ ℓ τ)

/-- `dP₀ = D d(P₀ + P_θ)` for a version `D` of the oracle. -/
private theorem withDensity_P₀ {θ : E} {q : 𝒳 → ℝ} (hq : q =ᵐ[S.P₀ + S.model θ] S.oracle θ) :
    (S.P₀ + S.model θ).withDensity (fun x => ENNReal.ofReal (q x)) = S.P₀ :=
  withDensity_of_ae_eq_oracleDisc hq

/-- `dP_θ = (1 − D) d(P₀ + P_θ)` for a version `D` of the oracle. -/
private theorem withDensity_model {θ : E} {q : 𝒳 → ℝ}
    (hq : q =ᵐ[S.P₀ + S.model θ] S.oracle θ) :
    (S.P₀ + S.model θ).withDensity (fun x => ENNReal.ofReal (1 - q x)) = S.model θ :=
  withDensity_one_sub_of_ae_eq_oracleDisc hq

theorem measurable_scoreX {θ₀ : E} {D : E → 𝒳 → ℝ} (hDm : ∀ θ, Measurable (D θ))
    {ℓ : 𝒳 → E} (hℓm : Measurable ℓ) : Measurable (S.scoreX D θ₀ ℓ) :=
  (measurable_const.sub (hDm θ₀)).smul hℓm

theorem measurable_scoreZ {θ₀ : E} {D : E → 𝒳 → ℝ} (hDm : ∀ θ, Measurable (D θ))
    {ℓ : 𝒳 → E} (hℓm : Measurable ℓ) {τ : 𝒵 → E} (hτm : Measurable τ) :
    Measurable (S.scoreZ D θ₀ ℓ τ) :=
  (((hDm θ₀).comp (S.measurable_T θ₀)).smul (hℓm.comp (S.measurable_T θ₀))).add hτm

/-- `D ℓ̇ ∈ L²(P_{θ₀})`. -/
private theorem memLp_smul_score {θ₀ : E} {D : E → 𝒳 → ℝ} (hDm : ∀ θ, Measurable (D θ))
    (hD : ∀ θ x, D θ x ∈ Set.Icc 0 1) {ℓ : 𝒳 → E} (hℓm : Measurable ℓ)
    (hℓ : MemLp ℓ 2 (S.model θ₀)) : MemLp (fun x => D θ₀ x • ℓ x) 2 (S.model θ₀) := by
  refine hℓ.of_le ((hDm θ₀).smul hℓm).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hD θ₀ x).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (hD θ₀ x).2

theorem memLp_scoreX {θ₀ : E} {D : E → 𝒳 → ℝ} (hDm : ∀ θ, Measurable (D θ))
    (hD : ∀ θ x, D θ x ∈ Set.Icc 0 1) (hDae : ∀ θ, D θ =ᵐ[S.P₀ + S.model θ] S.oracle θ)
    {ℓ : 𝒳 → E} (hℓm : Measurable ℓ) (hℓ : MemLp ℓ 2 (S.model θ₀)) :
    MemLp (S.scoreX D θ₀ ℓ) 2 S.P₀ := by
  have hm := S.measurable_scoreX (θ₀ := θ₀) hDm hℓm
  have hDm' : Measurable fun x => ENNReal.ofReal (D θ₀ x) :=
    ENNReal.measurable_ofReal.comp (hDm θ₀)
  have hDm'' : Measurable fun x => ENNReal.ofReal (1 - D θ₀ x) :=
    ENNReal.measurable_ofReal.comp (measurable_const.sub (hDm θ₀))
  have hℓ2 : Integrable (fun x => ‖ℓ x‖ ^ 2) (S.model θ₀) :=
    (memLp_two_iff_integrable_sq_norm hℓ.aestronglyMeasurable).1 hℓ
  refine (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).2
    ⟨(hm.norm.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => by positivity)]
  calc ∫⁻ x, ENNReal.ofReal (‖S.scoreX D θ₀ ℓ x‖ ^ 2) ∂S.P₀
      = ∫⁻ x, ENNReal.ofReal (D θ₀ x) * ENNReal.ofReal (‖S.scoreX D θ₀ ℓ x‖ ^ 2)
          ∂(S.P₀ + S.model θ₀) := by
        conv_lhs => rw [← S.withDensity_P₀ (hDae θ₀)]
        exact lintegral_withDensity_eq_lintegral_mul _ hDm'
          (ENNReal.measurable_ofReal.comp (hm.norm.pow_const 2))
    _ ≤ ∫⁻ x, ENNReal.ofReal (1 - D θ₀ x) * ENNReal.ofReal (‖ℓ x‖ ^ 2)
          ∂(S.P₀ + S.model θ₀) := by
        refine lintegral_mono fun x => ?_
        have h0 := hD θ₀ x
        rw [← ENNReal.ofReal_mul h0.1, ← ENNReal.ofReal_mul (sub_nonneg.2 h0.2)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [scoreX, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        calc D θ₀ x * ((1 - D θ₀ x) ^ 2 * ‖ℓ x‖ ^ 2)
            = (D θ₀ x * (1 - D θ₀ x) ^ 2) * ‖ℓ x‖ ^ 2 := by ring
          _ ≤ (1 - D θ₀ x) * ‖ℓ x‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (by nlinarith [h0.1, h0.2]) (sq_nonneg _)
    _ = ∫⁻ x, ENNReal.ofReal (‖ℓ x‖ ^ 2) ∂S.model θ₀ := by
        conv_rhs => rw [← S.withDensity_model (hDae θ₀)]
        exact (lintegral_withDensity_eq_lintegral_mul _ hDm''
          (ENNReal.measurable_ofReal.comp (hℓm.norm.pow_const 2))).symm
    _ < ⊤ := (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => by positivity)).1
        hℓ2.hasFiniteIntegral

theorem memLp_scoreZ {θ₀ : E} {D : E → 𝒳 → ℝ} (hDm : ∀ θ, Measurable (D θ))
    (hD : ∀ θ x, D θ x ∈ Set.Icc 0 1) {ℓ : 𝒳 → E} (hℓm : Measurable ℓ)
    (hℓ : MemLp ℓ 2 (S.model θ₀)) {τ : 𝒵 → E} (hτ : MemLp τ 2 S.Pz) :
    MemLp (S.scoreZ D θ₀ ℓ τ) 2 S.Pz := by
  have h1 : MemLp (fun x => D θ₀ x • ℓ x) 2 (S.Pz.map (S.T θ₀)) :=
    S.memLp_smul_score hDm hD hℓm hℓ
  have h2 := (memLp_map_measure_iff h1.aestronglyMeasurable
    (S.measurable_T θ₀).aemeasurable).1 h1
  exact h2.add hτ

/-- `P₀(1 − D)ℓ̇ = P_{θ₀} Dℓ̇`, so with `P̃₀τ = 0` the two means agree. -/
theorem integral_scoreX_eq_integral_scoreZ {θ₀ : E} {D : E → 𝒳 → ℝ}
    (hDm : ∀ θ, Measurable (D θ))
    (hD : ∀ θ x, D θ x ∈ Set.Icc 0 1) (hDae : ∀ θ, D θ =ᵐ[S.P₀ + S.model θ] S.oracle θ)
    {ℓ : 𝒳 → E} (hℓm : Measurable ℓ) (hℓ : MemLp ℓ 2 (S.model θ₀)) {τ : 𝒵 → E}
    (hτ : MemLp τ 2 S.Pz) (hτ0 : ∫ z, τ z ∂S.Pz = 0) :
    ∫ x, S.scoreX D θ₀ ℓ x ∂S.P₀ = ∫ z, S.scoreZ D θ₀ ℓ τ z ∂S.Pz := by
  have h1 : MemLp (fun x => D θ₀ x • ℓ x) 2 (S.Pz.map (S.T θ₀)) :=
    S.memLp_smul_score hDm hD hℓm hℓ
  have h2 := (memLp_map_measure_iff h1.aestronglyMeasurable
    (S.measurable_T θ₀).aemeasurable).1 h1
  have hfin : ∀ᵐ x ∂(S.P₀ + S.model θ₀), ∀ c : ℝ, ENNReal.ofReal c < ⊤ :=
    ae_of_all _ fun x c => ENNReal.ofReal_lt_top
  have eX : ∫ x, S.scoreX D θ₀ ℓ x ∂S.P₀ =
      ∫ x, D θ₀ x • ((1 - D θ₀ x) • ℓ x) ∂(S.P₀ + S.model θ₀) := by
    conv_lhs => rw [← S.withDensity_P₀ (hDae θ₀)]
    rw [integral_withDensity_eq_integral_toReal_smul (f := fun x => ENNReal.ofReal (D θ₀ x))
      (hDm θ₀).ennreal_ofReal (hfin.mono fun x hx => hx _)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [scoreX, ENNReal.toReal_ofReal (hD θ₀ x).1]
  have eZ : ∫ x, D θ₀ x • ℓ x ∂S.model θ₀ =
      ∫ x, D θ₀ x • ((1 - D θ₀ x) • ℓ x) ∂(S.P₀ + S.model θ₀) := by
    conv_lhs => rw [← S.withDensity_model (hDae θ₀)]
    rw [integral_withDensity_eq_integral_toReal_smul (f := fun x => ENNReal.ofReal (1 - D θ₀ x))
      (measurable_const.sub (hDm θ₀)).ennreal_ofReal (hfin.mono fun x hx => hx _)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [ENNReal.toReal_ofReal (sub_nonneg.2 (hD θ₀ x).2), smul_smul, mul_comm]
  have eZ' : ∫ z, S.scoreZ D θ₀ ℓ τ z ∂S.Pz = ∫ x, D θ₀ x • ℓ x ∂S.model θ₀ := by
    have hi : Integrable (fun z => D θ₀ (S.T θ₀ z) • ℓ (S.T θ₀ z)) S.Pz :=
      h2.integrable one_le_two
    calc ∫ z, S.scoreZ D θ₀ ℓ τ z ∂S.Pz
        = ∫ z, D θ₀ (S.T θ₀ z) • ℓ (S.T θ₀ z) ∂S.Pz + ∫ z, τ z ∂S.Pz :=
          integral_add hi (hτ.integrable one_le_two)
      _ = ∫ x, D θ₀ x • ℓ x ∂S.model θ₀ := by
          rw [hτ0, add_zero, model,
            integral_map (S.measurable_T θ₀).aemeasurable h1.aestronglyMeasurable]
  rw [eX, eZ', eZ]

/-- `linVar` does not depend on the version: it equals the one built from `S.oracle θ₀`
under `P₀`, `P̃₀`. -/
theorem linVar_congr {θ₀ : E} {D : E → 𝒳 → ℝ}
    (hDae : ∀ θ, D θ =ᵐ[S.P₀ + S.model θ] S.oracle θ) {ℓ : 𝒳 → E} {τ : 𝒵 → E} {D' : E → 𝒳 → ℝ}
    (hD'ae : D' θ₀ =ᵐ[S.P₀ + S.model θ₀] S.oracle θ₀) (κ : ℝ) :
    S.linVar D θ₀ ℓ τ κ = S.linVar D' θ₀ ℓ τ κ := by
  have hQ : D θ₀ =ᵐ[S.P₀ + S.model θ₀] D' θ₀ := (hDae θ₀).trans hD'ae.symm
  have hP₀ : D θ₀ =ᵐ[S.P₀] D' θ₀ :=
    Measure.AbsolutelyContinuous.ae_le (Measure.absolutelyContinuous_of_le
      (Measure.le_add_right le_rfl)) hQ
  have hPθ : D θ₀ =ᵐ[S.Pz.map (S.T θ₀)] D' θ₀ :=
    Measure.AbsolutelyContinuous.ae_le (Measure.absolutelyContinuous_of_le
      (Measure.le_add_left le_rfl)) hQ
  have hPz : ∀ᵐ z ∂S.Pz, D θ₀ (S.T θ₀ z) = D' θ₀ (S.T θ₀ z) :=
    ae_of_ae_map (S.measurable_T θ₀).aemeasurable hPθ
  have hX : S.scoreX D θ₀ ℓ =ᵐ[S.P₀] S.scoreX D' θ₀ ℓ :=
    hP₀.mono fun x hx => by simp only [scoreX, hx]
  have hZ : S.scoreZ D θ₀ ℓ τ =ᵐ[S.Pz] S.scoreZ D' θ₀ ℓ τ :=
    hPz.mono fun z hz => by simp only [scoreZ, hz]
  rw [linVar, linVar, covMat_congr_ae hX, covMat_congr_ae hZ]

theorem measurable_linTerm {θ₀ : E} {D : E → 𝒳 → ℝ} (hDm : ∀ θ, Measurable (D θ))
    {ℓ : 𝒳 → E} (hℓm : Measurable ℓ) {τ : 𝒵 → E} (hτm : Measurable τ) (n : ℕ) :
    Measurable (S.linTerm D θ₀ ℓ τ n) := by
  have hX := S.measurable_scoreX (θ₀ := θ₀) hDm hℓm
  have hZ := S.measurable_scoreZ (θ₀ := θ₀) hDm hℓm hτm
  have h1 : Measurable fun ω => ∑ i ∈ Finset.range n, S.scoreX D θ₀ ℓ (S.X i ω) :=
    Finset.measurable_sum _ fun i _ => hX.comp (S.measurable_X i)
  have h2 : Measurable fun ω => ∑ j ∈ Finset.range (S.m n), S.scoreZ D θ₀ ℓ τ (S.Z j ω) :=
    Finset.measurable_sum _ fun j _ => hZ.comp (S.measurable_Z j)
  exact ((h1.const_smul ((n : ℝ)⁻¹)).sub (h2.const_smul ((S.m n : ℝ)⁻¹))).const_smul (Real.sqrt n)

/-- For `n, m n > 0`, `Zₙ` is the centered `√n(ℙ₀ − P₀)a − √(n/m)·√m(ℙ̃ − P̃₀)b`. -/
theorem linTerm_eq_empiricalVec_sub {θ₀ : E} {D : E → 𝒳 → ℝ} (hDm : ∀ θ, Measurable (D θ))
    (hD : ∀ θ x, D θ x ∈ Set.Icc 0 1) (hDae : ∀ θ, D θ =ᵐ[S.P₀ + S.model θ] S.oracle θ)
    {ℓ : 𝒳 → E} (hℓm : Measurable ℓ) (hℓ : MemLp ℓ 2 (S.model θ₀)) {τ : 𝒵 → E}
    (hτ : MemLp τ 2 S.Pz) (hτ0 : ∫ z, τ z ∂S.Pz = 0) {n : ℕ} (hn : 0 < n) (hmn : 0 < S.m n)
    (ω : Ω) :
    S.linTerm D θ₀ ℓ τ n ω =
      empiricalVec S.μ S.X (fun i x => (S.scoreX D θ₀ ℓ x).ofLp i) n ω -
        Real.sqrt ((n : ℝ) / S.m n) •
          empiricalVec S.μ S.Z (fun i z => (S.scoreZ D θ₀ ℓ τ z).ofLp i) (S.m n) ω := by
  have hXm := S.memLp_scoreX hDm hD hDae hℓm hℓ
  have hZm := S.memLp_scoreZ hDm hD hℓm hℓ hτ
  have heq := S.integral_scoreX_eq_integral_scoreZ hDm hD hDae hℓm hℓ hτ hτ0
  have hcX : ∀ j, S.μ[(fun x => (S.scoreX D θ₀ ℓ x).ofLp j) ∘ S.X 0] =
      (∫ x, S.scoreX D θ₀ ℓ x ∂S.P₀).ofLp j := by
    intro j
    show ∫ ω, (S.scoreX D θ₀ ℓ (S.X 0 ω)).ofLp j ∂S.μ = _
    rw [← integral_map (f := fun x => (S.scoreX D θ₀ ℓ x).ofLp j) (S.measurable_X 0).aemeasurable
      (by rw [S.law_X 0]; exact (memLp_ofLp hXm j).aestronglyMeasurable), S.law_X 0]
    simpa using (EuclideanSpace.proj j : E →L[ℝ] ℝ).integral_comp_comm (hXm.integrable one_le_two)
  have hcZ : ∀ j, S.μ[(fun z => (S.scoreZ D θ₀ ℓ τ z).ofLp j) ∘ S.Z 0] =
      (∫ x, S.scoreX D θ₀ ℓ x ∂S.P₀).ofLp j := by
    intro j
    show ∫ ω, (S.scoreZ D θ₀ ℓ τ (S.Z 0 ω)).ofLp j ∂S.μ = _
    rw [← integral_map (f := fun z => (S.scoreZ D θ₀ ℓ τ z).ofLp j) (S.measurable_Z 0).aemeasurable
      (by rw [S.law_Z 0]; exact (memLp_ofLp hZm j).aestronglyMeasurable), S.law_Z 0, heq]
    simpa using (EuclideanSpace.proj j : E →L[ℝ] ℝ).integral_comp_comm (hZm.integrable one_le_two)
  have key : ∀ A B c s t N M : ℝ, 0 < s → 0 < t → s ^ 2 = N → t ^ 2 = M →
      s * (N⁻¹ * A - M⁻¹ * B) = s⁻¹ * (A - N * c) - s / t * (t⁻¹ * (B - M * c)) := by
    intro A B c s t N M hs ht hN hM
    subst hN hM
    field_simp
    ring
  ext j
  simp only [linTerm, empiricalVec, WithLp.ofLp_sub, WithLp.ofLp_smul, WithLp.ofLp_sum,
    Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, hcX, hcZ]
  rw [Real.sqrt_div (Nat.cast_nonneg _)]
  exact key _ _ _ _ _ _ _ (Real.sqrt_pos.2 (Nat.cast_pos.2 hn))
    (Real.sqrt_pos.2 (Nat.cast_pos.2 hmn)) (Real.sq_sqrt (Nat.cast_nonneg _))
    (Real.sq_sqrt (Nat.cast_nonneg _))

/-- **The two-sample CLT**: `Zₙ ⇝ N(0, linVar)`. -/
theorem tendstoInDistribution_linTerm {κ : ℝ}
    (hm : GrowingSynthetic S.m κ) {θ₀ : E} {D : E → 𝒳 → ℝ} (hDm : ∀ θ, Measurable (D θ))
    (hD : ∀ θ x, D θ x ∈ Set.Icc 0 1) (hDae : ∀ θ, D θ =ᵐ[S.P₀ + S.model θ] S.oracle θ)
    {ℓ : 𝒳 → E} (hℓm : Measurable ℓ) (hℓ : MemLp ℓ 2 (S.model θ₀)) {τ : 𝒵 → E}
    (hτm : Measurable τ) (hτ : MemLp τ 2 S.Pz) (hτ0 : ∫ z, τ z ∂S.Pz = 0) :
    TendstoInDistribution (fun n => S.linTerm D θ₀ ℓ τ n) atTop id (fun _ => S.μ)
      (multivariateGaussian 0 (S.linVar D θ₀ ℓ τ κ)) := by
  have hmt := hm.tendsto_atTop
  obtain ⟨hκ, hmpos, hlim⟩ := hm
  have hXm := S.memLp_scoreX hDm hD hDae hℓm hℓ
  have hZm := S.memLp_scoreZ hDm hD hℓm hℓ hτ
  have hXmeas := S.measurable_scoreX (θ₀ := θ₀) hDm hℓm
  have hZmeas := S.measurable_scoreZ (θ₀ := θ₀) hDm hℓm hτm
  set a : Fin k → 𝒳 → ℝ := fun i x => (S.scoreX D θ₀ ℓ x).ofLp i with ha
  set b : Fin k → 𝒵 → ℝ := fun i z => (S.scoreZ D θ₀ ℓ τ z).ofLp i with hb
  have ham : ∀ j, Measurable (a j) := fun j => by fun_prop
  have hbm : ∀ j, Measurable (b j) := fun j => by fun_prop
  -- E6 for the actual sample.
  have haL : ∀ j, MemLp (a j ∘ S.X 0) 2 S.μ := fun j =>
    (memLp_map_measure_iff (by rw [S.law_X 0]; exact (memLp_ofLp hXm j).aestronglyMeasurable)
      (S.measurable_X 0).aemeasurable).1 (by rw [S.law_X 0]; exact memLp_ofLp hXm j)
  have hidX : ∀ i, IdentDistrib (S.X i) (S.X 0) S.μ S.μ := fun i =>
    ⟨(S.measurable_X i).aemeasurable, (S.measurable_X 0).aemeasurable, by
      rw [S.law_X i, S.law_X 0]⟩
  have hA := EmpiricalProcess.tendstoInDistribution_empiricalVec ham haL S.indep_X hidX
  have hcovA : empiricalCovMatrix S.μ S.X a = covMatrix S.P₀ (S.scoreX D θ₀ ℓ) := by
    ext i j
    simp only [empiricalCovMatrix, covMatrix, of_apply]
    rw [← covariance_map
      (by rw [S.law_X 0]; exact (memLp_ofLp hXm i).aestronglyMeasurable)
      (by rw [S.law_X 0]; exact (memLp_ofLp hXm j).aestronglyMeasurable)
      (S.measurable_X 0).aemeasurable, S.law_X 0]
  simp only [hcovA] at hA
  -- E6 for the latent sample, along `m n → ∞`.
  have hbL : ∀ j, MemLp (b j ∘ S.Z 0) 2 S.μ := fun j =>
    (memLp_map_measure_iff (by rw [S.law_Z 0]; exact (memLp_ofLp hZm j).aestronglyMeasurable)
      (S.measurable_Z 0).aemeasurable).1 (by rw [S.law_Z 0]; exact memLp_ofLp hZm j)
  have hidZ : ∀ i, IdentDistrib (S.Z i) (S.Z 0) S.μ S.μ := fun i =>
    ⟨(S.measurable_Z i).aemeasurable, (S.measurable_Z 0).aemeasurable, by
      rw [S.law_Z i, S.law_Z 0]⟩
  have hB0 := EmpiricalProcess.tendstoInDistribution_empiricalVec hbm hbL S.indep_Z hidZ
  have hcovB : empiricalCovMatrix S.μ S.Z b = covMatrix S.Pz (S.scoreZ D θ₀ ℓ τ) := by
    ext i j
    simp only [empiricalCovMatrix, covMatrix, of_apply]
    rw [← covariance_map
      (by rw [S.law_Z 0]; exact (memLp_ofLp hZm i).aestronglyMeasurable)
      (by rw [S.law_Z 0]; exact (memLp_ofLp hZm j).aestronglyMeasurable)
      (S.measurable_Z 0).aemeasurable, S.law_Z 0]
  simp only [hcovB] at hB0
  have hB : TendstoInDistribution (fun n => empiricalVec S.μ S.Z b (S.m n)) atTop id
      (fun _ => S.μ) (multivariateGaussian 0 (covMatrix S.Pz (S.scoreZ D θ₀ ℓ τ))) :=
    ⟨fun n => hB0.forall_aemeasurable _, hB0.aemeasurable_limit, hB0.tendsto.comp hmt⟩
  -- Slutsky for the deterministic factor `−√(n/m n) → −√κ`.
  have hc : Tendsto (fun n : ℕ => -Real.sqrt ((n : ℝ) / S.m n)) atTop (𝓝 (-Real.sqrt κ)) :=
    hlim.sqrt.neg
  have hC := hB.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun p : E × ℝ => p.2 • p.1) (by fun_prop)
    (Y := fun (n : ℕ) (_ : Ω) => -Real.sqrt ((n : ℝ) / S.m n)) (c := -Real.sqrt κ)
    (tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const)
      (ae_of_all _ fun _ => hc)) (fun _ => aemeasurable_const)
  -- The two parts are independent.
  set A : ℕ → Ω → E := fun n => empiricalVec S.μ S.X a n with hAdef
  set C : ℕ → Ω → E := fun n ω =>
    (-Real.sqrt ((n : ℝ) / S.m n)) • empiricalVec S.μ S.Z b (S.m n) ω with hCdef
  let φ : ℕ → (ℕ → 𝒳) → E := fun n x => WithLp.toLp 2 fun j =>
    (Real.sqrt n)⁻¹ * (∑ i ∈ Finset.range n, a j (x i) - n * S.μ[a j ∘ S.X 0])
  let ψ : ℕ → (ℕ → 𝒵) → E := fun n z => (-Real.sqrt ((n : ℝ) / S.m n)) • WithLp.toLp 2 fun j =>
    (Real.sqrt (S.m n))⁻¹ * (∑ i ∈ Finset.range (S.m n), b j (z i) - S.m n * S.μ[b j ∘ S.Z 0])
  have hφ : ∀ n, Measurable (φ n) := fun n => by fun_prop
  have hψ : ∀ n, Measurable (ψ n) := fun n => by fun_prop
  have hXall : Measurable fun ω i => S.X i ω := Measurable.of_eval S.measurable_X
  have hZall : Measurable fun ω i => S.Z i ω := Measurable.of_eval S.measurable_Z
  have hAm : ∀ n, Measurable (A n) := fun n => (hφ n).comp hXall
  have hCm : ∀ n, Measurable (C n) := fun n => (hψ n).comp hZall
  have hind : ∀ n, IndepFun (A n) (C n) S.μ := fun n => S.indep_XZ.comp (hφ n) (hψ n)
  -- Characteristic functions.
  have hVa := posSemidef_covMatrix hXm
  have hVb := posSemidef_covMatrix hZm
  have hV : (S.linVar D θ₀ ℓ τ κ).PosSemidef := hVa.add (hVb.smul hκ)
  have hev : ∀ᶠ n in atTop, S.linTerm D θ₀ ℓ τ n = fun ω => A n ω + C n ω := by
    filter_upwards [hmpos, eventually_gt_atTop 0] with n hmn hn
    funext ω
    rw [S.linTerm_eq_empiricalVec_sub hDm hD hDae hℓm hℓ hτ hτ0 hn hmn ω, sub_eq_add_neg,
      ← neg_smul]
  refine TendstoInDistribution.of_tendsto_charFun
    (fun n => (S.measurable_linTerm hDm hℓm hτm n).aemeasurable)
    aemeasurable_id fun t => ?_
  have hprod : ∀ᶠ n in atTop, charFun (S.μ.map (A n)) t * charFun (S.μ.map (C n)) t =
      charFun (S.μ.map (S.linTerm D θ₀ ℓ τ n)) t := by
    filter_upwards [hev] with n hn
    rw [hn, (hind n).charFun_map_fun_add_eq_mul (hAm n).aemeasurable (hCm n).aemeasurable,
      Pi.mul_apply]
  refine Tendsto.congr' hprod ?_
  have h1 := hA.tendsto_charFun t
  have h2 := hC.tendsto_charFun t
  have hL : charFun ((multivariateGaussian 0 (covMatrix S.P₀ (S.scoreX D θ₀ ℓ))).map id) t *
      charFun ((multivariateGaussian 0 (covMatrix S.Pz (S.scoreZ D θ₀ ℓ τ))).map
        fun x => (-Real.sqrt κ) • x) t =
      charFun ((multivariateGaussian 0 (S.linVar D θ₀ ℓ τ κ)).map id) t := by
    rw [Measure.map_id, Measure.map_id, charFun_map_smul, charFun_multivariateGaussian hVa,
      charFun_multivariateGaussian hVb, charFun_multivariateGaussian hV, ← Complex.exp_add]
    congr 1
    simp only [linVar, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, inner_zero_right,
      WithLp.ofLp_smul, mulVec_smul, smul_dotProduct, smul_eq_mul]
    set qb := t.ofLp ⬝ᵥ covMatrix S.Pz (S.scoreZ D θ₀ ℓ τ) *ᵥ t.ofLp
    have hkC : ((Real.sqrt κ : ℝ) : ℂ) * (Real.sqrt κ : ℂ) = (κ : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt hκ
    push_cast
    linear_combination (-(qb : ℂ) / 2) * hkC
  rw [← hL]
  exact h1.mul h2

end Setting

end Adversarial
