/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/

import Adversarial.Criterion
import Mathlib.Probability.Independence.Basic

/-!
# The probabilistic setting

One probability space `Ω` carries the actual data `X i`, i.i.d. with law `P₀`, and
the latent shocks `Z i` (the paper's `X̃ i`), i.i.d. with law `Pz` (the paper's `P̃₀`) and
independent of `X`. The synthetic data at `θ` are `T θ (Z i)`, so the model is
`P_θ = Pz ∘ (T θ)⁻¹`. The synthetic sample size is `m n`; Assumption 2 is `GrowingSynthetic`.
-/

namespace Adversarial

open MeasureTheory

/-- Actual data `X`, latent shocks `Z` (the paper's `X̃`), synthetic data `T θ ∘ Z`. -/
structure Setting (Ω 𝒳 𝒵 Θ : Type*) [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    [MeasurableSpace 𝒵] where
  /-- The probability measure on the sample space. -/
  μ : Measure Ω
  /-- The law `P₀` of the actual data. -/
  P₀ : Measure 𝒳
  /-- The law `P̃₀` of the latent shocks. -/
  Pz : Measure 𝒵
  /-- Actual data `X i`. -/
  X : ℕ → Ω → 𝒳
  /-- Latent shocks `Z i` (the paper's `X̃ i`). -/
  Z : ℕ → Ω → 𝒵
  /-- The structural map: the synthetic observation at `θ` from shock `z` is `T θ z`. -/
  T : Θ → 𝒵 → 𝒳
  /-- Synthetic sample size `m(n)` for actual sample size `n`. -/
  m : ℕ → ℕ
  /-- `μ` is a probability measure. -/
  prob_μ : IsProbabilityMeasure μ
  /-- Each actual observation is measurable. -/
  measurable_X : ∀ i, Measurable (X i)
  /-- Each latent shock is measurable. -/
  measurable_Z : ∀ i, Measurable (Z i)
  /-- The structural map is measurable at each `θ`. -/
  measurable_T : ∀ θ, Measurable (T θ)
  /-- The actual data are identically distributed with law `P₀`. -/
  law_X : ∀ i, μ.map (X i) = P₀
  /-- The latent shocks are identically distributed with law `Pz`. -/
  law_Z : ∀ i, μ.map (Z i) = Pz
  /-- The actual data are independent. -/
  indep_X : ProbabilityTheory.iIndepFun X μ
  /-- The latent shocks are independent. -/
  indep_Z : ProbabilityTheory.iIndepFun Z μ
  /-- The actual data sequence is independent of the latent shock sequence. -/
  indep_XZ : ProbabilityTheory.IndepFun (fun ω i => X i ω) (fun ω i => Z i ω) μ

attribute [instance] Setting.prob_μ

namespace Setting

variable {Ω 𝒳 𝒵 Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒵]
  (S : Setting Ω 𝒳 𝒵 Θ)

/-- The model `P_θ = Pz ∘ (T θ)⁻¹`, the law of the synthetic data at `θ`. -/
noncomputable def model (θ : Θ) : Measure 𝒳 := S.Pz.map (S.T θ)

/-- The oracle discriminator `D_θ = p₀ / (p₀ + p_θ)` at `θ`. -/
noncomputable def oracle (θ : Θ) : 𝒳 → ℝ := oracleDisc S.P₀ (S.model θ)

/-- The sample criterion `𝕄_θ(D)` on the first `n` actual and `m n` synthetic observations. -/
noncomputable def sampleCrit (n : ℕ) (θ : Θ) (D : 𝒳 → ℝ) (ω : Ω) : ℝ :=
  empCrit D (fun i : Fin n => S.X i ω) (fun j : Fin (S.m n) => S.T θ (S.Z j ω))

/-- `P₀` is a probability measure. -/
theorem isProbabilityMeasure_P₀ : IsProbabilityMeasure S.P₀ := by
  rw [← S.law_X 0]
  infer_instance

/-- The law `Pz` of the synthetic noise is a probability measure. -/
theorem isProbabilityMeasure_Pz : IsProbabilityMeasure S.Pz := by
  rw [← S.law_Z 0]
  infer_instance

attribute [instance] isProbabilityMeasure_Pz

/-- The model `P_θ` is a probability measure. -/
theorem isProbabilityMeasure_model (θ : Θ) : IsProbabilityMeasure (S.model θ) := by
  rw [model]
  infer_instance

attribute [instance] isProbabilityMeasure_P₀ isProbabilityMeasure_model

/-- Each synthetic observation `T θ (Z i)` has law `P_θ`. -/
theorem law_synthetic (θ : Θ) (i : ℕ) : S.μ.map (fun ω => S.T θ (S.Z i ω)) = S.model θ := by
  rw [model, ← S.law_Z i, Measure.map_map (S.measurable_T θ) (S.measurable_Z i)]
  rfl

/-- The synthetic observations at `θ` are independent. -/
theorem iIndepFun_synthetic (θ : Θ) :
    ProbabilityTheory.iIndepFun (fun i ω => S.T θ (S.Z i ω)) S.μ :=
  S.indep_Z.comp (fun _ => S.T θ) fun _ => S.measurable_T θ

/-- For a measurable discriminator, the sample criterion is measurable in `ω`. -/
theorem measurable_sampleCrit (n : ℕ) (θ : Θ) {D : 𝒳 → ℝ} (hD : Measurable D) :
    Measurable (S.sampleCrit n θ D) := by
  have hX : ∀ i : Fin n, Measurable fun ω => Real.log (D (S.X i ω)) :=
    fun i => (hD.comp (S.measurable_X i)).log
  have hY : ∀ j : Fin (S.m n), Measurable fun ω => Real.log (1 - D (S.T θ (S.Z j ω))) :=
    fun j => (measurable_const.sub (hD.comp ((S.measurable_T θ).comp (S.measurable_Z j)))).log
  unfold sampleCrit empCrit
  exact (measurable_const.mul (Finset.measurable_fun_sum Finset.univ fun i _ => hX i)).add
    (measurable_const.mul (Finset.measurable_fun_sum Finset.univ fun j _ => hY j))

end Setting

/-- **Assumption 2**: `n / m(n) → κ ∈ [0, ∞)`, with a synthetic sample eventually present. -/
def GrowingSynthetic (m : ℕ → ℕ) (κ : ℝ) : Prop :=
  0 ≤ κ ∧ (∀ᶠ n in Filter.atTop, 0 < m n) ∧
    Filter.Tendsto (fun n : ℕ => (n : ℝ) / m n) Filter.atTop (nhds κ)

/-- Under Assumption 2 the synthetic sample size tends to infinity. -/
theorem GrowingSynthetic.tendsto_atTop {m : ℕ → ℕ} {κ : ℝ} (h : GrowingSynthetic m κ) :
    Filter.Tendsto m Filter.atTop Filter.atTop := by
  obtain ⟨hκ, hpos, hlim⟩ := h
  have hc : (0 : ℝ) < κ + 1 := by linarith
  -- Eventually `n / m n < κ + 1` and `m n > 0`, hence `n / (κ + 1) ≤ m n`.
  have hle : ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) / (κ + 1) ≤ (m n : ℝ) := by
    filter_upwards [hlim.eventually_lt_const (lt_add_one κ), hpos] with n hn hm
    have hm' : (0 : ℝ) < m n := Nat.cast_pos.2 hm
    rw [div_lt_iff₀ hm'] at hn
    rw [div_le_iff₀ hc]
    linarith
  have hlow : Filter.Tendsto (fun n : ℕ => (n : ℝ) / (κ + 1)) Filter.atTop Filter.atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const hc
  exact tendsto_natCast_atTop_iff.1 (Filter.tendsto_atTop_mono' _ hle hlow)

end Adversarial
