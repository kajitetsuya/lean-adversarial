/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/

import Adversarial.Normality

/-!
# Corollary 4: efficiency under correct specification

Under Assumption 7 (`P₀ = P_{θ₀}`), with the version `D_{θ₀} ≡ 1/2` and `τ = 0`:

* `Setting.adversarialInfo_eq_fisherInfo`: `Ĩ_{θ₀} = I_{θ₀}`.
* `Setting.linVar_eq_smul_fisherInfo`: `linVar = ((1 + κ)/4) I_{θ₀}`.
* `Setting.efficiency`: **Corollary 4** (PDF p. 31),
  `√n(θ̂ − θ₀) = I⁻¹√n(ℙ₀ − ℙ_{θ₀})ℓ̇ + o*_P(1) ⇝ N(0, (1 + κ) I⁻¹)`.
-/

universe u v

namespace Adversarial

open MeasureTheory ProbabilityTheory Set Filter Topology Matrix
open scoped ENNReal NNReal InnerProductSpace
open EmpiricalProcess (DistTendstoOuterProb WeakConv covMatrix)
open EmpiricalProcess.MEstimators (BoundedOuterProb)

variable {k : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin k)

/-- `Cov_P(c f) = c² Cov_P(f)`. -/
private theorem covMat_smul {α : Type*} [MeasurableSpace α] (P : Measure α) (c : ℝ) (f : α → E) :
    covMatrix P (fun x => c • f x) = (c * c) • covMatrix P f := by
  ext i j
  simp only [covMatrix, Matrix.smul_apply, of_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    covariance_const_mul_left, covariance_const_mul_right]
  ring

/-- `Cov_P(f ∘ T) = Cov_{T_*P}(f)`. -/
private theorem covMat_comp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {P : Measure β} {T : β → α} (hT : Measurable T) {f : α → E}
    (hf : AEStronglyMeasurable f (P.map T)) :
    covMatrix P (fun z => f (T z)) = covMatrix (P.map T) f := by
  have hc : ∀ i, AEStronglyMeasurable (fun x => (f x).ofLp i) (P.map T) := fun i =>
    (EuclideanSpace.proj i : E →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable hf
  ext i j
  simp only [covMatrix, of_apply]
  exact (covariance_map (hc i) (hc j) hT.aemeasurable).symm

namespace Setting

variable {Ω : Type u} {𝒳 𝒵 : Type v} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
  [MeasurableSpace 𝒵] (S : Setting Ω 𝒳 𝒵 (EuclideanSpace ℝ (Fin k)))

/-- Under Assumption 7, `Ĩ_{θ₀} = I_{θ₀}`. -/
theorem adversarialInfo_eq_fisherInfo {θ₀ : E} (hA7 : S.P₀ = S.model θ₀) {ν : Measure 𝒳}
    {ℓ : 𝒳 → E} {ℓ₂ : 𝒳 → Matrix (Fin k) (Fin k) ℝ} (hA5 : S.LocalRegularity ν θ₀ ℓ ℓ₂) :
    S.adversarialInfo θ₀ ℓ ℓ₂ = S.fisherInfo θ₀ ℓ := by
  have hc : ∀ i, MemLp (fun x => (ℓ x).ofLp i) 2 (S.model θ₀) :=
    fun i => memLp_ofLp hA5.memLp_score i
  -- `D_{θ₀} = 1/2` `P_{θ₀}`-a.e.
  have hhalf : ∀ᵐ x ∂S.model θ₀, S.oracle θ₀ x = 1 / 2 := by
    simpa only [oracle, hA7] using oracleDisc_self_ae (P₀ := S.model θ₀)
  ext i j
  have hii : Integrable (fun x => (ℓ x).ofLp i * (ℓ x).ofLp j) (S.model θ₀) :=
    (hc i).integrable_mul (hc j)
  have hh := hA5.integrable_hess i j
  have hinfo := congrFun (congrFun hA5.info_eq i) j
  simp only [fisherInfo, secondMoment, of_apply, Matrix.neg_apply] at hinfo
  simp only [adversarialInfo, fisherInfo, secondMoment, of_apply]
  rw [integral_congr_ae (g := fun x => 1 / 2 * ((ℓ x).ofLp i * (ℓ x).ofLp j) +
      (ℓ₂ x i j + (ℓ x).ofLp i * (ℓ x).ofLp j) * Real.log (1 - 1 / 2)) ?_]
  · have hsum : Integrable (fun x => ℓ₂ x i j + (ℓ x).ofLp i * (ℓ x).ofLp j) (S.model θ₀) :=
      hh.add hii
    rw [integral_add (hii.const_mul _) (hsum.mul_const _), integral_const_mul,
      integral_mul_const, integral_add hh hii, hinfo]
    ring
  · filter_upwards [hhalf] with x hx
    simp only [adversarialInfoIntegrand, hx]

/-- Under Assumption 7 with `D θ₀ ≡ 1/2` and `τ = 0`, `linVar = ((1 + κ)/4) • I_{θ₀}`. -/
theorem linVar_eq_smul_fisherInfo {θ₀ : E} (hA7 : S.P₀ = S.model θ₀) {D : E → 𝒳 → ℝ}
    (hhalf : D θ₀ = fun _ => 1 / 2) {ν : Measure 𝒳} {ℓ : 𝒳 → E}
    {ℓ₂ : 𝒳 → Matrix (Fin k) (Fin k) ℝ} (hA5 : S.LocalRegularity ν θ₀ ℓ ℓ₂) (κ : ℝ) :
    S.linVar D θ₀ ℓ 0 κ = ((1 + κ) / 4) • S.fisherInfo θ₀ ℓ := by
  have := hA5.sigmaFinite
  have hℓ := hA5.memLp_score
  have hc : ∀ i, MemLp (fun x => (ℓ x).ofLp i) 2 (S.model θ₀) := fun i => memLp_ofLp hℓ i
  -- `P_{θ₀}ℓ̇ = 0`, so `Cov_{P_{θ₀}}(ℓ̇) = I_{θ₀}`.
  have h0 := S.integral_score_eq_zero hA5.ac hℓ hA5.uniformDQM
  have hmean : ∀ i, ∫ x, (ℓ x).ofLp i ∂S.model θ₀ = 0 := fun i => by
    have h := (EuclideanSpace.proj i : E →L[ℝ] ℝ).integral_comp_comm (hℓ.integrable one_le_two)
    rw [h0] at h
    simpa using h
  have hcov : covMatrix (S.model θ₀) ℓ = S.fisherInfo θ₀ ℓ := by
    ext i j
    simp only [covMatrix, fisherInfo, secondMoment, of_apply]
    rw [covariance_eq_sub (hc i) (hc j), hmean i, hmean j, mul_zero, sub_zero]
    rfl
  have hX : S.scoreX D θ₀ ℓ = fun x => (1 / 2 : ℝ) • ℓ x := by
    funext x
    simp only [scoreX, hhalf]
    norm_num
  have hZ : S.scoreZ D θ₀ ℓ 0 = fun z => (1 / 2 : ℝ) • ℓ (S.T θ₀ z) := by
    funext z
    simp only [scoreZ, hhalf, Pi.zero_apply, add_zero]
  rw [linVar, hX, hZ, hA7, covMat_comp (f := fun x => (1 / 2 : ℝ) • ℓ x) (S.measurable_T θ₀)
    (by exact hℓ.aestronglyMeasurable.const_smul (1 / 2 : ℝ)),
    show S.Pz.map (S.T θ₀) = S.model θ₀ from rfl, covMat_smul, hcov, smul_smul, ← add_smul]
  congr 1
  ring

/-- **Corollary 4** (PDF p. 31): under Assumption 7, `√n(θ̂ − θ₀) = I⁻¹√n(ℙ₀ − ℙ_{θ₀})ℓ̇ +
o*_P(1) ⇝ N(0, (1 + κ) I⁻¹)`. -/
theorem efficiency {κ : ℝ}
    (hm : GrowingSynthetic S.m κ) (θ₀ : E) {D : E → 𝒳 → ℝ} (hDm : ∀ θ, Measurable (D θ))
    (hD : ∀ θ x, D θ x ∈ Set.Icc 0 1) (hDae : ∀ θ, D θ =ᵐ[S.P₀ + S.model θ] S.oracle θ)
    (hA7 : S.P₀ = S.model θ₀) (hhalf : D θ₀ = fun _ => 1 / 2)
    {ν : Measure 𝒳} {ℓ : 𝒳 → E} {ℓ₂ : 𝒳 → Matrix (Fin k) (Fin k) ℝ}
    (hA5 : S.LocalRegularity ν θ₀ ℓ ℓ₂)
    (hS1 : S.LocalExpansion D θ₀ ℓ 0 (S.adversarialInfo θ₀ ℓ ℓ₂))
    {Dhat : ℕ → Ω → E → 𝒳 → ℝ} (hDhat : ∀ n ω θ, IsDisc (Dhat n ω θ))
    {θhat : ℕ → Ω → E} (hA3 : S.NearMinOrth θ₀ D Dhat θhat)
    (hrate : BoundedOuterProb (fun _ => S.μ) fun n ω =>
      Real.sqrt n * ‖θhat n ω - θ₀‖) :
    DistTendstoOuterProb (fun _ => S.μ) (fun (n : ℕ) ω => Real.sqrt n • (θhat n ω - θ₀))
        (fun (n : ℕ) ω => matVec (S.fisherInfo θ₀ ℓ)⁻¹ (Real.sqrt n •
          ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, ℓ (S.X i ω) -
            (S.m n : ℝ)⁻¹ • ∑ j ∈ Finset.range (S.m n), ℓ (S.T θ₀ (S.Z j ω))))) atTop ∧
      WeakConv (fun _ => S.μ) (fun (n : ℕ) ω => Real.sqrt n • (θhat n ω - θ₀)) atTop
        (multivariateGaussian 0 ((1 + κ) • (S.fisherInfo θ₀ ℓ)⁻¹)) := by
  have hItI := S.adversarialInfo_eq_fisherInfo hA7 hA5
  have hI : (S.fisherInfo θ₀ ℓ).PosDef := hItI ▸ hA5.posDef
  obtain ⟨h1, h2⟩ := S.normality hm θ₀ hDm hD hDae hA5 (τ := 0) measurable_const
    (memLp_const 0) (by simp) hS1 hDhat hA3 hrate
  rw [S.linVar_eq_smul_fisherInfo hA7 hhalf hA5 κ, hItI] at h2
  rw [hItI] at h1
  set I := S.fisherInfo θ₀ ℓ with hIdef
  -- `2Ĩ⁻¹Zₙ = I⁻¹√n(ℙ₀ − ℙ_{θ₀})ℓ̇`, pointwise.
  have hlin : ∀ (n : ℕ) ω, matVec (2 • I⁻¹) (S.linTerm D θ₀ ℓ 0 n ω) =
      matVec I⁻¹ (Real.sqrt n • ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, ℓ (S.X i ω) -
        (S.m n : ℝ)⁻¹ • ∑ j ∈ Finset.range (S.m n), ℓ (S.T θ₀ (S.Z j ω)))) := by
    intro n ω
    have e : S.linTerm D θ₀ ℓ 0 n ω = (1 / 2 : ℝ) • (Real.sqrt n •
        ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, ℓ (S.X i ω) -
          (S.m n : ℝ)⁻¹ • ∑ j ∈ Finset.range (S.m n), ℓ (S.T θ₀ (S.Z j ω)))) := by
      simp only [linTerm, scoreX, scoreZ, hhalf, Pi.zero_apply, add_zero, ← Finset.smul_sum]
      module
    rw [e]
    simp only [matVec, two_smul, add_mulVec, WithLp.ofLp_smul, mulVec_smul, WithLp.toLp_add,
      WithLp.toLp_smul]
    module
  have hU : IsUnit I.det := (isUnit_iff_isUnit_det _).1 hI.isUnit
  have hcov : I⁻¹ * (4 • ((1 + κ) / 4) • I) * I⁻¹ = (1 + κ) • I⁻¹ := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, nonsing_inv_mul _ hU, Matrix.one_mul]
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    congr 1
    push_cast
    ring
  rw [hcov] at h2
  simp only [hlin] at h1
  exact ⟨h1, h2⟩

end Setting

end Adversarial
