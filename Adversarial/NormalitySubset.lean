/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/

import Adversarial.Normality

/-!
# Theorem 3 for a parameter set `U ⊂ ℝᵏ` with `θ₀` interior (item 12 of `docs/Deviations.md`)

A model on `U ⊇ closedBall θ₀ r` is extended to `ℝᵏ` by `T'_θ = T_{ρ(θ)}`, where `ρ = ballProj θ₀ r`
is the radial projection onto `closedBall θ₀ r`. The extension agrees with the model on the ball.

* `ballProj`, `ballProj_mem`, `ballProj_of_mem`: the radial projection.
* `Setting.extend`, `Setting.extendPt`, `Setting.extend_model`, `Setting.extend_sampleCrit`.
* `Setting.oracleNearMin_extend`: Assumption 3 on `U` gives `OracleNearMin` for the extension,
  once `θ̂ ∈ closedBall θ₀ r` with outer probability tending to one.
* `Setting.normality_subset`: **Theorem 3** for `Θ = U`, `θ₀` interior.
-/

universe u v

namespace Adversarial

open MeasureTheory ProbabilityTheory Set Filter Topology Matrix Metric
open scoped ENNReal NNReal InnerProductSpace
open EmpiricalProcess (DistTendstoOuterProb WeakConv)
open EmpiricalProcess.MEstimators (BoundedOuterProb)

variable {k : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin k)

/-- Radial projection of `ℝᵏ` onto `closedBall θ₀ r`. -/
noncomputable def ballProj (θ₀ : E) (r : ℝ) (θ : E) : E :=
  θ₀ + min 1 (r / ‖θ - θ₀‖) • (θ - θ₀)

theorem ballProj_mem (θ₀ : E) {r : ℝ} (hr : 0 ≤ r) (θ : E) :
    ballProj θ₀ r θ ∈ closedBall θ₀ r := by
  rw [mem_closedBall, ballProj, dist_eq_norm, add_sub_cancel_left, norm_smul]
  rcases eq_or_ne (θ - θ₀) 0 with h | h
  · simp [h, hr]
  · have hn : 0 < ‖θ - θ₀‖ := norm_pos_iff.2 h
    have hc : 0 ≤ min 1 (r / ‖θ - θ₀‖) := le_min zero_le_one (div_nonneg hr hn.le)
    rw [Real.norm_of_nonneg hc]
    calc min 1 (r / ‖θ - θ₀‖) * ‖θ - θ₀‖ ≤ r / ‖θ - θ₀‖ * ‖θ - θ₀‖ :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hn.le
      _ = r := div_mul_cancel₀ r hn.ne'

theorem ballProj_of_mem {θ₀ θ : E} {r : ℝ} (h : θ ∈ closedBall θ₀ r) : ballProj θ₀ r θ = θ := by
  rw [mem_closedBall, dist_eq_norm] at h
  rw [ballProj]
  rcases eq_or_ne (θ - θ₀) 0 with h0 | h0
  · rw [h0, smul_zero, add_zero]
    exact (sub_eq_zero.1 h0).symm
  · have hn : 0 < ‖θ - θ₀‖ := norm_pos_iff.2 h0
    rw [min_eq_left ((one_le_div hn).2 h), one_smul, add_sub_cancel]

namespace Setting

variable {Ω : Type u} {𝒳 𝒵 : Type v} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
  [MeasurableSpace 𝒵] {U : Set (EuclideanSpace ℝ (Fin k))} (S : Setting Ω 𝒳 𝒵 U)

/-- The point of `U` that `θ` is sent to. -/
noncomputable def extendPt (θ₀ : E) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : closedBall θ₀ r ⊆ U) (θ : E) : U := ⟨ballProj θ₀ r θ, hr (ballProj_mem θ₀ hr0 θ)⟩

/-- `extendPt` fixes the points of `U` in the ball. -/
theorem extendPt_of_mem (θ₀ : E) {r : ℝ} (hr0 : 0 ≤ r) (hr : closedBall θ₀ r ⊆ U) (θ : U)
    (h : (θ : E) ∈ closedBall θ₀ r) : extendPt θ₀ hr0 hr θ = θ :=
  Subtype.ext (ballProj_of_mem h)

/-- The extension of a model on `U ⊇ closedBall θ₀ r` to `ℝᵏ`: `T'_θ = T_{ρ(θ)}`. -/
noncomputable def extend (θ₀ : E) {r : ℝ} (hr0 : 0 ≤ r) (hr : closedBall θ₀ r ⊆ U) :
    Setting Ω 𝒳 𝒵 E :=
  { S with
    T := fun θ => S.T (extendPt θ₀ hr0 hr θ)
    measurable_T := fun θ => S.measurable_T (extendPt θ₀ hr0 hr θ) }

theorem extend_model (θ₀ : E) {r : ℝ} (hr0 : 0 ≤ r) (hr : closedBall θ₀ r ⊆ U) (θ : E) :
    (S.extend θ₀ hr0 hr).model θ = S.model (extendPt θ₀ hr0 hr θ) :=
  rfl

theorem extend_sampleCrit (θ₀ : E) {r : ℝ} (hr0 : 0 ≤ r) (hr : closedBall θ₀ r ⊆ U) (n : ℕ)
    (θ : E) (D : 𝒳 → ℝ) (ω : Ω) :
    (S.extend θ₀ hr0 hr).sampleCrit n θ D ω = S.sampleCrit n (extendPt θ₀ hr0 hr θ) D ω :=
  rfl

/-- Assumption 3 on `U` gives `OracleNearMin` for the extension, at the version
`D' θ = D (extendPt θ)` and the estimator `(θ̂ : E)`, once `θ̂ ∈ closedBall θ₀ r` with outer
probability tending to one. -/
theorem oracleNearMin_extend (θ₀ : U) {r : ℝ} (hr0 : 0 ≤ r) (hr : closedBall (θ₀ : E) r ⊆ U)
    {D : U → 𝒳 → ℝ} {Dhat : ℕ → Ω → U → 𝒳 → ℝ} {θhat : ℕ → Ω → U}
    (hA3 : S.NearMinOrth θ₀ D Dhat θhat)
    (hball : Tendsto (fun n => S.μ {ω | (θhat n ω : E) ∉ closedBall (θ₀ : E) r}) atTop (𝓝 0)) :
    (S.extend θ₀ hr0 hr).OracleNearMin θ₀ (fun θ => D (extendPt θ₀ hr0 hr θ))
      fun n ω => (θhat n ω : E) := by
  obtain ⟨η, hη, R, hR, hall⟩ := hA3.oracleNearMin
  have hρ0 : extendPt (θ₀ : E) hr0 hr θ₀ = θ₀ :=
    extendPt_of_mem (θ₀ : E) hr0 hr θ₀ (mem_closedBall_self hr0)
  -- `R' = R + (𝕄_{ρ(θ̂)}(D_{ρ(θ̂)}) − 𝕄_{θ̂}(D_{θ̂}))`; the added term is `0` on the ball.
  refine ⟨η, hη, fun n ω => R n ω +
    (S.sampleCrit n (extendPt θ₀ hr0 hr (θhat n ω)) (D (extendPt θ₀ hr0 hr (θhat n ω))) ω -
      S.sampleCrit n (θhat n ω) (D (θhat n ω)) ω), fun ε hε => ?_, fun n ω θ hθ => ?_⟩
  · have hsub : ∀ n : ℕ, {ω | ε < |(n : ℝ) * (R n ω +
        (S.sampleCrit n (extendPt θ₀ hr0 hr (θhat n ω)) (D (extendPt θ₀ hr0 hr (θhat n ω))) ω -
          S.sampleCrit n (θhat n ω) (D (θhat n ω)) ω))|} ⊆
        {ω | ε < |(n : ℝ) * R n ω|} ∪ {ω | (θhat n ω : E) ∉ closedBall (θ₀ : E) r} := by
      intro n ω hω
      by_contra hc
      simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hc
      have hω : ε < |(n : ℝ) * (R n ω +
          (S.sampleCrit n (extendPt θ₀ hr0 hr (θhat n ω)) (D (extendPt θ₀ hr0 hr (θhat n ω))) ω -
            S.sampleCrit n (θhat n ω) (D (θhat n ω)) ω))| := hω
      rw [extendPt_of_mem (θ₀ : E) hr0 hr _ hc.2, sub_self, add_zero] at hω
      exact hc.1 hω
    have hlim := (hR ε hε).add hball
    rw [add_zero] at hlim
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ => zero_le) fun n => (measure_mono (hsub n)).trans (measure_union_le _ _)
  · have hθ' : hellDist (S.model (extendPt θ₀ hr0 hr θ)) (S.model θ₀) < η n := by
      rw [extend_model, extend_model, hρ0] at hθ
      exact hθ
    have h := hall n ω _ hθ'
    simp only [extend_sampleCrit]
    linarith

-- `hDhat` is unused: by the library's convention (`docs/Deviations.md`, (e)), sieve
-- discriminators satisfy `IsDisc`.
set_option linter.unusedVariables false in
/-- **Theorem 3 for `Θ ⊂ ℝᵏ`, `θ₀` interior** (item 12 of `docs/Deviations.md`).
Hypotheses that are local at `θ₀` (Assumption 5, Lemma S.1's conclusion) are stated for the
extension `S.extend θ₀ hr0 hr`, which agrees with `S` on `closedBall θ₀ r`; Assumption 3 and the
rate are stated on `U`. -/
theorem normality_subset {κ : ℝ}
    (hm : GrowingSynthetic S.m κ) (θ₀ : U) {r : ℝ} (hr0 : 0 < r)
    (hr : closedBall (θ₀ : E) r ⊆ U) {D : U → 𝒳 → ℝ} (hDm : ∀ θ, Measurable (D θ))
    (hD : ∀ θ x, D θ x ∈ Set.Icc 0 1) (hDae : ∀ θ, D θ =ᵐ[S.P₀ + S.model θ] S.oracle θ)
    {ν : Measure 𝒳} {ℓ : 𝒳 → E} {ℓ₂ : 𝒳 → Matrix (Fin k) (Fin k) ℝ}
    (hA5 : (S.extend θ₀ hr0.le hr).LocalRegularity ν θ₀ ℓ ℓ₂)
    {τ : 𝒵 → E} (hτm : Measurable τ) (hτ : MemLp τ 2 S.Pz) (hτ0 : ∫ z, τ z ∂S.Pz = 0)
    (hS1 : (S.extend θ₀ hr0.le hr).LocalExpansion (fun θ => D (extendPt θ₀ hr0.le hr θ)) θ₀ ℓ τ
      ((S.extend θ₀ hr0.le hr).adversarialInfo θ₀ ℓ ℓ₂))
    {Dhat : ℕ → Ω → U → 𝒳 → ℝ} (hDhat : ∀ n ω θ, IsDisc (Dhat n ω θ))
    {θhat : ℕ → Ω → U} (hA3 : S.NearMinOrth θ₀ D Dhat θhat)
    (hrate : BoundedOuterProb (fun _ => S.μ) fun n ω =>
      Real.sqrt n * ‖(θhat n ω : E) - (θ₀ : E)‖) :
    DistTendstoOuterProb (fun _ => S.μ)
        (fun (n : ℕ) ω => Real.sqrt n • ((θhat n ω : E) - (θ₀ : E)))
        (fun n ω => matVec (2 • ((S.extend θ₀ hr0.le hr).adversarialInfo θ₀ ℓ ℓ₂)⁻¹)
          ((S.extend θ₀ hr0.le hr).linTerm (fun θ => D (extendPt θ₀ hr0.le hr θ)) θ₀ ℓ τ n ω))
        atTop ∧
      WeakConv (fun _ => S.μ)
        (fun (n : ℕ) ω => Real.sqrt n • ((θhat n ω : E) - (θ₀ : E))) atTop
        (multivariateGaussian 0 (((S.extend θ₀ hr0.le hr).adversarialInfo θ₀ ℓ ℓ₂)⁻¹ *
          (4 • (S.extend θ₀ hr0.le hr).linVar (fun θ => D (extendPt θ₀ hr0.le hr θ)) θ₀ ℓ τ κ) *
          ((S.extend θ₀ hr0.le hr).adversarialInfo θ₀ ℓ ℓ₂)⁻¹)) := by
  -- `θ̂ ∉ closedBall θ₀ r` forces `√n r < √n‖θ̂ − θ₀‖`, which has small outer probability.
  have hball : Tendsto (fun n => S.μ {ω | (θhat n ω : E) ∉ closedBall (θ₀ : E) r}) atTop
      (𝓝 0) := by
    rw [ENNReal.tendsto_nhds_zero]
    intro e he
    obtain ⟨δ, -, hδ, hδe⟩ := ENNReal.lt_iff_exists_real_btwn.1 he
    obtain ⟨M, hM⟩ := hrate δ (ENNReal.ofReal_pos.1 hδ)
    have hsqrt : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    filter_upwards [hM, (hsqrt.atTop_mul_const hr0).eventually_gt_atTop M] with n hn hnM
    refine (measure_mono fun ω hω => ?_).trans (hn.trans hδe.le)
    simp only [mem_ofPred_eq, mem_closedBall, dist_eq_norm, not_le] at hω
    show M < |Real.sqrt n * ‖(θhat n ω : E) - (θ₀ : E)‖|
    rw [abs_of_nonneg (by positivity)]
    calc M < Real.sqrt n * r := hnM
      _ ≤ Real.sqrt n * ‖(θhat n ω : E) - (θ₀ : E)‖ :=
          mul_le_mul_of_nonneg_left hω.le (Real.sqrt_nonneg _)
  exact (S.extend θ₀ hr0.le hr).normality_of_oracleNearMin hm θ₀
    (fun θ => hDm _) (fun θ x => hD _ x) (fun θ => hDae _) hA5 hτm hτ hτ0 hS1
    (S.oracleNearMin_extend θ₀ hr0.le hr hA3 hball) hrate

end Setting

end Adversarial
