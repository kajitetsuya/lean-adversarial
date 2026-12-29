/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/

import Adversarial.RemEntropy
import Adversarial.LocalExpansion

/-!
# The remainders of Lemma S.1 under the entropy condition or a Lipschitz condition

The two sample remainders of Lemma S.1 are empirical processes of rescaled first-order
remainders, so `RemEntropy` and E4 make them negligible uniformly over compacts.
`Setting.normality_of_lipschitz` takes another route, without `RemEntropy` or E4: a
square-integrable Lipschitz envelope gives the outer-mean limit directly, by
`tendsto_outerLIntegral_empProcSup_remFun_of_lipschitz` (the library's local linearization
theorem).

* `Setting.remFunX`, `Setting.remFunZ`: the functions whose empirical processes are `remX` and
  `remZ`.
* `Setting.remX_eq_empProc`, `Setting.remZ_eq_empProc`: `remX = 𝔾ₙ f` for every `n`, and
  `remZ = √(n/m) 𝔾̃ₘ f̃` whenever `0 < m n`, for every `ω`.
* `Setting.uniformNegligible_remX_of_tendsto`, `Setting.uniformNegligible_remZ_of_tendsto`:
  `UniformNegligible` once the outer mean of the supremum of the empirical process over each
  compact tends to `0`.
* `Setting.uniformNegligible_remX`, `Setting.uniformNegligible_remZ`: `UniformNegligible` from
  `RemEntropy` and E4.
* `Setting.normality_of_remEntropy`, `Setting.normality_of_lipschitz`: Theorem 3 with the entropy
  condition, and with the primitive Lipschitz condition, in place of `hX` and `hZ`.
-/

universe u v

namespace Adversarial

open MeasureTheory ProbabilityTheory Set Filter Topology Matrix
open scoped ENNReal NNReal InnerProductSpace
open EmpiricalProcess (empProc empProcSup outerLIntegral DistTendstoOuterProb WeakConv
    measure_lt_le_outerLIntegral_div)
open EmpiricalProcess.MEstimators (BoundedOuterProb)

variable {k : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin k)

namespace Setting

variable {Ω : Type u} {𝒳 𝒵 : Type v} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
  [MeasurableSpace 𝒵] (S : Setting Ω 𝒳 𝒵 (EuclideanSpace ℝ (Fin k)))

/-- `√n(log D_{θ₀+h/√n} − log D_{θ₀}) + h'(1 − D_{θ₀})ℓ̇`, whose `𝔾ₙ` is `remX`. -/
noncomputable def remFunX (D : E → 𝒳 → ℝ) (θ₀ : E) (ℓ : 𝒳 → E) : ℕ → E → 𝒳 → ℝ :=
  remFun (fun θ x => Real.log (D θ x)) (fun x => -S.scoreX D θ₀ ℓ x) θ₀

/-- `√n(log(1 − D_θ ∘ T_θ) − log(1 − D_{θ₀} ∘ T_{θ₀})) − h'(D_{θ₀}ℓ̇ ∘ T_{θ₀} + τ)` at
`θ = θ₀ + h/√n`, whose `√(n/m) 𝔾̃ₘ` is `remZ`. -/
noncomputable def remFunZ (D : E → 𝒳 → ℝ) (θ₀ : E) (ℓ : 𝒳 → E) (τ : 𝒵 → E) :
    ℕ → E → 𝒵 → ℝ :=
  remFun (fun θ z => Real.log (1 - D θ (S.T θ z))) (S.scoreZ D θ₀ ℓ τ) θ₀

/-- `remX = 𝔾ₙ (remFunX n h)`, at every `ω` and for every `n` (also `n = 0`). -/
theorem remX_eq_empProc {θ₀ : E} {D : E → 𝒳 → ℝ} (hDm : ∀ θ, Measurable (D θ))
    (hD : ∀ θ x, D θ x ∈ Set.Icc 0 1) (hDae : ∀ θ, D θ =ᵐ[S.P₀ + S.model θ] S.oracle θ)
    {ℓ : 𝒳 → E} (hℓm : Measurable ℓ) (hℓ : MemLp ℓ 2 (S.model θ₀)) (n : ℕ) (h : E)
    (ω : Ω) :
    S.remX D θ₀ ℓ n h ω =
      empProc S.P₀ (S.remFunX D θ₀ ℓ n h) fun i : Fin n => S.X i ω := by
  set θ := θ₀ + (Real.sqrt n)⁻¹ • h with hθ
  -- the centering integral is genuine
  have hlogθ := S.integrable_log_of_ae_eq_oracle hDm hDae θ
  have hlog₀ := S.integrable_log_of_ae_eq_oracle hDm hDae θ₀
  have hsc := (S.memLp_scoreX hDm hD hDae hℓm hℓ).integrable one_le_two
  have hI : ∫ x, S.remFunX D θ₀ ℓ n h x ∂S.P₀ =
      Real.sqrt n * (∫ x, Real.log (D θ x) ∂S.P₀ - ∫ x, Real.log (D θ₀ x) ∂S.P₀) +
        ⟪h, ∫ x, S.scoreX D θ₀ ℓ x ∂S.P₀⟫_ℝ := by
    have h1 : Integrable (fun x => Real.sqrt n * (Real.log (D θ x) - Real.log (D θ₀ x)))
        S.P₀ := (hlogθ.sub hlog₀).const_mul _
    simp only [remFunX, remFun, ← hθ, inner_neg_right, sub_neg_eq_add]
    rw [integral_add h1 (hsc.const_inner h), integral_const_mul, integral_sub hlogθ hlog₀,
      integral_inner hsc]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [remX, empProc]
  rw [remX, empProc, hI, Fin.sum_univ_eq_sum_range
    (fun i => S.remFunX D θ₀ ℓ n h (S.X i ω) - (Real.sqrt n *
      (∫ x, Real.log (D θ x) ∂S.P₀ - ∫ x, Real.log (D θ₀ x) ∂S.P₀) +
        ⟪h, ∫ x, S.scoreX D θ₀ ℓ x ∂S.P₀⟫_ℝ)) n]
  simp only [remFunX, remFun, ← hθ, inner_neg_right, sub_neg_eq_add, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    inner_smul_right, inner_sub_right, inner_sum]
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (Nat.cast_pos.2 hn)
  have hsq : (n : ℝ) = Real.sqrt n * Real.sqrt n := (Real.mul_self_sqrt (Nat.cast_nonneg _)).symm
  set C := ∑ i ∈ Finset.range n, ⟪h, S.scoreX D θ₀ ℓ (S.X i ω)⟫_ℝ
  set c := ⟪h, ∫ x, S.scoreX D θ₀ ℓ x ∂S.P₀⟫_ℝ
  field_simp
  linear_combination ((n : ℝ) * c - C) * hsq

/-- `remZ = √(n/m) 𝔾̃ₘ (remFunZ n h)`, at every `ω`, whenever `0 < m n`. -/
theorem remZ_eq_empProc {θ₀ : E} {D : E → 𝒳 → ℝ} (hDm : ∀ θ, Measurable (D θ))
    (hD : ∀ θ x, D θ x ∈ Set.Icc 0 1) (hDae : ∀ θ, D θ =ᵐ[S.P₀ + S.model θ] S.oracle θ)
    {ℓ : 𝒳 → E} (hℓm : Measurable ℓ) (hℓ : MemLp ℓ 2 (S.model θ₀)) {τ : 𝒵 → E}
    (hτ : MemLp τ 2 S.Pz) {n : ℕ} (hmn : 0 < S.m n) (h : E) (ω : Ω) :
    S.remZ D θ₀ ℓ τ n h ω = Real.sqrt (n / S.m n) *
      empProc S.Pz (S.remFunZ D θ₀ ℓ τ n h) fun j : Fin (S.m n) => S.Z j ω := by
  set θ := θ₀ + (Real.sqrt n)⁻¹ • h with hθ
  -- `∫ log(1 − D_θ') dP_θ' = ∫ log(1 − D_θ' ∘ T_θ') dP̃₀`, a genuine integral
  have hmap : ∀ θ' : E, Integrable (fun z => Real.log (1 - D θ' (S.T θ' z))) S.Pz ∧
      ∫ x, Real.log (1 - D θ' x) ∂S.model θ' =
        ∫ z, Real.log (1 - D θ' (S.T θ' z)) ∂S.Pz := by
    intro θ'
    have hgm : AEStronglyMeasurable (fun x => Real.log (1 - D θ' x)) (S.Pz.map (S.T θ')) :=
      (measurable_const.sub (hDm θ')).log.aestronglyMeasurable
    have hint : Integrable (fun x => Real.log (1 - D θ' x)) (S.Pz.map (S.T θ')) :=
      S.integrable_log_one_sub_of_ae_eq_oracle hDm hDae θ'
    exact ⟨(integrable_map_measure hgm (S.measurable_T θ').aemeasurable).1 hint,
      integral_map (S.measurable_T θ').aemeasurable hgm⟩
  obtain ⟨hiθ, heθ⟩ := hmap θ
  obtain ⟨hi₀, he₀⟩ := hmap θ₀
  have hsc := (S.memLp_scoreZ hDm hD hℓm hℓ hτ).integrable one_le_two
  have hI : ∫ z, S.remFunZ D θ₀ ℓ τ n h z ∂S.Pz =
      Real.sqrt n * (∫ z, Real.log (1 - D θ (S.T θ z)) ∂S.Pz -
        ∫ z, Real.log (1 - D θ₀ (S.T θ₀ z)) ∂S.Pz) - ⟪h, ∫ z, S.scoreZ D θ₀ ℓ τ z ∂S.Pz⟫_ℝ := by
    have h1 : Integrable (fun z => Real.sqrt n *
        (Real.log (1 - D θ (S.T θ z)) - Real.log (1 - D θ₀ (S.T θ₀ z)))) S.Pz :=
      (hiθ.sub hi₀).const_mul _
    simp only [remFunZ, remFun, ← hθ]
    rw [integral_sub h1 (hsc.const_inner h), integral_const_mul, integral_sub hiθ hi₀,
      integral_inner hsc]
  rw [remZ, empProc, hI, ← hθ, heθ, he₀, Fin.sum_univ_eq_sum_range
    (fun j => S.remFunZ D θ₀ ℓ τ n h (S.Z j ω) - (Real.sqrt n *
      (∫ z, Real.log (1 - D θ (S.T θ z)) ∂S.Pz - ∫ z, Real.log (1 - D θ₀ (S.T θ₀ z)) ∂S.Pz) -
        ⟪h, ∫ z, S.scoreZ D θ₀ ℓ τ z ∂S.Pz⟫_ℝ)) (S.m n)]
  simp only [remFunZ, remFun, ← hθ, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, inner_smul_right, inner_sub_right, inner_sum]
  have hsm : 0 < Real.sqrt (S.m n) := Real.sqrt_pos.2 (Nat.cast_pos.2 hmn)
  have hsq : (n : ℝ) = Real.sqrt n * Real.sqrt n := (Real.mul_self_sqrt (Nat.cast_nonneg _)).symm
  have hsqm : (S.m n : ℝ) = Real.sqrt (S.m n) * Real.sqrt (S.m n) :=
    (Real.mul_self_sqrt (Nat.cast_nonneg _)).symm
  rw [Real.sqrt_div (Nat.cast_nonneg _)]
  set C := ∑ j ∈ Finset.range (S.m n), ⟪h, S.scoreZ D θ₀ ℓ τ (S.Z j ω)⟫_ℝ
  set c := ⟪h, ∫ z, S.scoreZ D θ₀ ℓ τ z ∂S.Pz⟫_ℝ
  clear_value θ C c
  generalize Real.sqrt (n : ℝ) = s at hsq ⊢
  generalize (n : ℝ) = N at hsq ⊢
  subst hsq
  generalize Real.sqrt (S.m n : ℝ) = t at hsm hsqm ⊢
  generalize (S.m n : ℝ) = M at hsqm ⊢
  subst hsqm
  field_simp
  ring

/-- `remX` is negligible uniformly over compacts once, for every compact `K`, the outer mean of
`sup_{h ∈ K} |𝔾ₙ (remFunX n h)|` tends to `0`. -/
theorem uniformNegligible_remX_of_tendsto {θ₀ : E}
    {D : E → 𝒳 → ℝ} (hDm : ∀ θ, Measurable (D θ)) (hD : ∀ θ x, D θ x ∈ Set.Icc 0 1)
    (hDae : ∀ θ, D θ =ᵐ[S.P₀ + S.model θ] S.oracle θ) {ℓ : 𝒳 → E} (hℓm : Measurable ℓ)
    (hℓ : MemLp ℓ 2 (S.model θ₀))
    (hlim : ∀ K : Set E, IsCompact K → Tendsto (fun n => outerLIntegral S.μ fun ω =>
      empProcSup S.P₀ (S.remFunX D θ₀ ℓ n '' K) fun i : Fin n => S.X i ω) atTop (𝓝 0)) :
    S.UniformNegligible (S.remX D θ₀ ℓ) := by
  intro K hK ε hε
  have hdiv := ENNReal.Tendsto.div_const (hlim K hK) (Or.inr (ENNReal.ofReal_pos.2 hε).ne')
  rw [ENNReal.zero_div] at hdiv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiv
    (fun _ => zero_le) fun n => ?_
  refine (measure_mono fun ω hω => ?_).trans
    (measure_lt_le_outerLIntegral_div S.μ _ (ENNReal.ofReal_pos.2 hε).ne' ENNReal.ofReal_ne_top)
  obtain ⟨h, hh, hlt⟩ := hω
  show ENNReal.ofReal ε <
    empProcSup S.P₀ (S.remFunX D θ₀ ℓ n '' K) fun i : Fin n => S.X i ω
  -- `|remX n h ω| = |𝔾ₙ (remFunX n h)| ≤ ‖𝔾ₙ‖_{remFunX n '' K}`
  rw [S.remX_eq_empProc hDm hD hDae hℓm hℓ n h ω] at hlt
  exact ((ENNReal.ofReal_lt_ofReal_iff (hε.trans hlt)).2 hlt).trans_le
    (le_iSup₂_of_le (f := fun f (_ : f ∈ S.remFunX D θ₀ ℓ n '' K) =>
      ENNReal.ofReal |empProc S.P₀ f fun i : Fin n => S.X i ω|) _
      (mem_image_of_mem _ hh) le_rfl)

/-- By E4, the entropy condition makes `remX` negligible uniformly over compacts. -/
theorem uniformNegligible_remX {θ₀ : E}
    {D : E → 𝒳 → ℝ} (hDm : ∀ θ, Measurable (D θ)) (hD : ∀ θ x, D θ x ∈ Set.Icc 0 1)
    (hDae : ∀ θ, D θ =ᵐ[S.P₀ + S.model θ] S.oracle θ) {ℓ : 𝒳 → E} (hℓm : Measurable ℓ)
    (hℓ : MemLp ℓ 2 (S.model θ₀)) (hent : RemEntropy S.P₀ (S.remFunX D θ₀ ℓ)) :
    S.UniformNegligible (S.remX D θ₀ ℓ) := by
  have hfm : ∀ n h, Measurable (S.remFunX D θ₀ ℓ n h) := fun n h =>
    (measurable_const.mul ((hDm _).log.sub (hDm _).log)).sub
      ((innerSL ℝ h).continuous.measurable.comp (S.measurable_scoreX hDm hℓm).neg)
  -- E4 on the actual sample, at sample size `n`
  exact S.uniformNegligible_remX_of_tendsto hDm hD hDae hℓm hℓ fun K hK =>
    tendsto_outerLIntegral_empProcSup_of_remEntropy S.measurable_X S.indep_X S.law_X hfm hent
      hK (m := fun n => n) tendsto_id

/-- Under Assumption 2, `remZ` is negligible uniformly over compacts once, for every compact
`K`, the outer mean of `sup_{h ∈ K} |𝔾̃_{m n} (remFunZ n h)|` tends to `0`. -/
theorem uniformNegligible_remZ_of_tendsto {κ : ℝ}
    (hm : GrowingSynthetic S.m κ) {θ₀ : E} {D : E → 𝒳 → ℝ} (hDm : ∀ θ, Measurable (D θ))
    (hD : ∀ θ x, D θ x ∈ Set.Icc 0 1) (hDae : ∀ θ, D θ =ᵐ[S.P₀ + S.model θ] S.oracle θ)
    {ℓ : 𝒳 → E} (hℓm : Measurable ℓ) (hℓ : MemLp ℓ 2 (S.model θ₀)) {τ : 𝒵 → E}
    (hτ : MemLp τ 2 S.Pz)
    (hlim : ∀ K : Set E, IsCompact K → Tendsto (fun n => outerLIntegral S.μ fun ω =>
      empProcSup S.Pz (S.remFunZ D θ₀ ℓ τ n '' K) fun j : Fin (S.m n) => S.Z j ω)
      atTop (𝓝 0)) :
    S.UniformNegligible (S.remZ D θ₀ ℓ τ) := by
  intro K hK ε hε
  obtain ⟨hκ, hpos, hratio⟩ := hm
  have hc : 0 < Real.sqrt (κ + 1) := Real.sqrt_pos.2 (by linarith)
  have hε' : 0 < ε / Real.sqrt (κ + 1) := div_pos hε hc
  have hdiv := ENNReal.Tendsto.div_const (hlim K hK) (Or.inr (ENNReal.ofReal_pos.2 hε').ne')
  rw [ENNReal.zero_div] at hdiv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdiv
    (Eventually.of_forall fun _ => zero_le) ?_
  -- eventually `0 < m n` and `√(n/m n) ≤ √(κ + 1)`
  filter_upwards [hpos, hratio.eventually_lt_const (lt_add_one κ)] with n hmn hn
  refine (measure_mono fun ω hω => ?_).trans
    (measure_lt_le_outerLIntegral_div S.μ _ (ENNReal.ofReal_pos.2 hε').ne' ENNReal.ofReal_ne_top)
  obtain ⟨h, hh, hlt⟩ := hω
  show ENNReal.ofReal (ε / Real.sqrt (κ + 1)) <
    empProcSup S.Pz (S.remFunZ D θ₀ ℓ τ n '' K) fun j : Fin (S.m n) => S.Z j ω
  rw [S.remZ_eq_empProc hDm hD hDae hℓm hℓ hτ hmn h ω, abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg _)] at hlt
  set e := empProc S.Pz (S.remFunZ D θ₀ ℓ τ n h) fun j : Fin (S.m n) => S.Z j ω
  have key : ε < Real.sqrt (κ + 1) * |e| :=
    hlt.trans_le (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hn.le) (abs_nonneg _))
  have hlt' : ε / Real.sqrt (κ + 1) < |e| := by
    rw [div_lt_iff₀ hc]
    linarith
  exact ((ENNReal.ofReal_lt_ofReal_iff (hε'.trans hlt')).2 hlt').trans_le
    (le_iSup₂_of_le (f := fun f (_ : f ∈ S.remFunZ D θ₀ ℓ τ n '' K) =>
      ENNReal.ofReal |empProc S.Pz f fun j : Fin (S.m n) => S.Z j ω|) _
      (mem_image_of_mem _ hh) le_rfl)

/-- Under Assumption 2, E4 and the entropy condition make `remZ` negligible uniformly over
compacts. -/
theorem uniformNegligible_remZ {κ : ℝ}
    (hm : GrowingSynthetic S.m κ) {θ₀ : E} {D : E → 𝒳 → ℝ} (hDm : ∀ θ, Measurable (D θ))
    (hD : ∀ θ x, D θ x ∈ Set.Icc 0 1) (hDae : ∀ θ, D θ =ᵐ[S.P₀ + S.model θ] S.oracle θ)
    {ℓ : 𝒳 → E} (hℓm : Measurable ℓ) (hℓ : MemLp ℓ 2 (S.model θ₀)) {τ : 𝒵 → E}
    (hτm : Measurable τ) (hτ : MemLp τ 2 S.Pz)
    (hent : RemEntropy S.Pz (S.remFunZ D θ₀ ℓ τ)) :
    S.UniformNegligible (S.remZ D θ₀ ℓ τ) := by
  have hfm : ∀ n h, Measurable (S.remFunZ D θ₀ ℓ τ n h) := fun n h =>
    (measurable_const.mul ((measurable_const.sub ((hDm _).comp (S.measurable_T _))).log.sub
      (measurable_const.sub ((hDm _).comp (S.measurable_T _))).log)).sub
      ((innerSL ℝ h).continuous.measurable.comp (S.measurable_scoreZ hDm hℓm hτm))
  -- E4 on the latent sample, at sample size `m n → ∞`
  exact S.uniformNegligible_remZ_of_tendsto hm hDm hD hDae hℓm hℓ hτ fun K hK =>
    tendsto_outerLIntegral_empProcSup_of_remEntropy S.measurable_Z S.indep_Z S.law_Z hfm hent
      hK hm.tendsto_atTop

/-- **Theorem 3** (PDF p. 31) with the entropy condition `RemEntropy` on the remainder classes
in place of `hX` and `hZ`. -/
theorem normality_of_remEntropy {κ : ℝ}
    (hm : GrowingSynthetic S.m κ) (θ₀ : E) {D : E → 𝒳 → ℝ} (hDm : ∀ θ, Measurable (D θ))
    (hD : ∀ θ x, D θ x ∈ Set.Icc 0 1) (hDae : ∀ θ, D θ =ᵐ[S.P₀ + S.model θ] S.oracle θ)
    {ν : Measure 𝒳} {ℓ : 𝒳 → E} {ℓ₂ : 𝒳 → Matrix (Fin k) (Fin k) ℝ}
    (hA5 : S.LocalRegularity ν θ₀ ℓ ℓ₂) {τ : 𝒵 → E} (hτm : Measurable τ) (hτ : MemLp τ 2 S.Pz)
    (hτ0 : ∫ z, τ z ∂S.Pz = 0) (hpop : S.PopExpansion θ₀ (S.adversarialInfo θ₀ ℓ ℓ₂))
    (hentX : RemEntropy S.P₀ (S.remFunX D θ₀ ℓ))
    (hentZ : RemEntropy S.Pz (S.remFunZ D θ₀ ℓ τ))
    {Dhat : ℕ → Ω → E → 𝒳 → ℝ} (hDhat : ∀ n ω θ, IsDisc (Dhat n ω θ))
    {θhat : ℕ → Ω → E} (hA3 : S.NearMinOrth θ₀ D Dhat θhat)
    (hrate : BoundedOuterProb (fun _ => S.μ) fun n ω =>
      Real.sqrt n * ‖θhat n ω - θ₀‖) :
    DistTendstoOuterProb (fun _ => S.μ) (fun (n : ℕ) ω => Real.sqrt n • (θhat n ω - θ₀))
        (fun n ω => matVec (2 • (S.adversarialInfo θ₀ ℓ ℓ₂)⁻¹) (S.linTerm D θ₀ ℓ τ n ω)) atTop ∧
      WeakConv (fun _ => S.μ) (fun (n : ℕ) ω => Real.sqrt n • (θhat n ω - θ₀)) atTop
        (multivariateGaussian 0 ((S.adversarialInfo θ₀ ℓ ℓ₂)⁻¹ * (4 • S.linVar D θ₀ ℓ τ κ) *
          (S.adversarialInfo θ₀ ℓ ℓ₂)⁻¹)) :=
  S.normality_of_popExpansion hm θ₀ hDm hD hDae hA5 hτm hτ hτ0 hpop
    (S.uniformNegligible_remX hDm hD hDae hA5.measurable_score hA5.memLp_score hentX)
    (S.uniformNegligible_remZ hm hDm hD hDae hA5.measurable_score hA5.memLp_score hτm hτ
      hentZ) hDhat hA3 hrate

/-- **Theorem 3** (PDF p. 31) with the primitive condition (square-integrable Lipschitz
envelopes near `θ₀`, and differentiability at `θ₀`, both almost everywhere) on both log terms in
place of `hX` and `hZ`. -/
theorem normality_of_lipschitz {κ : ℝ}
    (hm : GrowingSynthetic S.m κ) (θ₀ : E) {D : E → 𝒳 → ℝ} (hDm : ∀ θ, Measurable (D θ))
    (hD : ∀ θ x, D θ x ∈ Set.Icc 0 1) (hDae : ∀ θ, D θ =ᵐ[S.P₀ + S.model θ] S.oracle θ)
    {ν : Measure 𝒳} {ℓ : 𝒳 → E} {ℓ₂ : 𝒳 → Matrix (Fin k) (Fin k) ℝ}
    (hA5 : S.LocalRegularity ν θ₀ ℓ ℓ₂) {τ : 𝒵 → E} (hτm : Measurable τ) (hτ : MemLp τ 2 S.Pz)
    (hτ0 : ∫ z, τ z ∂S.Pz = 0) (hpop : S.PopExpansion θ₀ (S.adversarialInfo θ₀ ℓ ℓ₂))
    {ρ : ℝ} (hρ : 0 < ρ) {MX : 𝒳 → ℝ} (hMXm : Measurable MX) (hMX2 : MemLp MX 2 S.P₀)
    (hlipX : ∀ᵐ x ∂S.P₀, ∀ θ ∈ Metric.ball θ₀ ρ, ∀ θ' ∈ Metric.ball θ₀ ρ,
      |Real.log (D θ x) - Real.log (D θ' x)| ≤ MX x * ‖θ - θ'‖)
    (hdiffX : ∀ᵐ x ∂S.P₀,
      HasGradientAt (fun θ => Real.log (D θ x)) (-S.scoreX D θ₀ ℓ x) θ₀)
    {MZ : 𝒵 → ℝ} (hMZm : Measurable MZ) (hMZ2 : MemLp MZ 2 S.Pz)
    (hlipZ : ∀ᵐ z ∂S.Pz, ∀ θ ∈ Metric.ball θ₀ ρ, ∀ θ' ∈ Metric.ball θ₀ ρ,
      |Real.log (1 - D θ (S.T θ z)) - Real.log (1 - D θ' (S.T θ' z))| ≤ MZ z * ‖θ - θ'‖)
    (hdiffZ : ∀ᵐ z ∂S.Pz,
      HasGradientAt (fun θ => Real.log (1 - D θ (S.T θ z))) (S.scoreZ D θ₀ ℓ τ z) θ₀)
    {Dhat : ℕ → Ω → E → 𝒳 → ℝ} (hDhat : ∀ n ω θ, IsDisc (Dhat n ω θ))
    {θhat : ℕ → Ω → E} (hA3 : S.NearMinOrth θ₀ D Dhat θhat)
    (hrate : BoundedOuterProb (fun _ => S.μ) fun n ω =>
      Real.sqrt n * ‖θhat n ω - θ₀‖) :
    DistTendstoOuterProb (fun _ => S.μ) (fun (n : ℕ) ω => Real.sqrt n • (θhat n ω - θ₀))
        (fun n ω => matVec (2 • (S.adversarialInfo θ₀ ℓ ℓ₂)⁻¹) (S.linTerm D θ₀ ℓ τ n ω)) atTop ∧
      WeakConv (fun _ => S.μ) (fun (n : ℕ) ω => Real.sqrt n • (θhat n ω - θ₀)) atTop
        (multivariateGaussian 0 ((S.adversarialInfo θ₀ ℓ ℓ₂)⁻¹ * (4 • S.linVar D θ₀ ℓ τ κ) *
          (S.adversarialInfo θ₀ ℓ ℓ₂)⁻¹)) :=
  S.normality_of_popExpansion hm θ₀ hDm hD hDae hA5 hτm hτ hτ0 hpop
    (S.uniformNegligible_remX_of_tendsto hDm hD hDae hA5.measurable_score hA5.memLp_score
      fun _ hK => tendsto_outerLIntegral_empProcSup_remFun_of_lipschitz S.measurable_X S.indep_X
        S.law_X (g := fun θ x => Real.log (D θ x)) (ġ := fun x => -S.scoreX D θ₀ ℓ x)
        (fun θ => (hDm θ).log) (S.measurable_scoreX hDm hA5.measurable_score).neg hρ hMXm hMX2
        hlipX hdiffX hK.isBounded (m := fun n => n) tendsto_id)
    (S.uniformNegligible_remZ_of_tendsto hm hDm hD hDae hA5.measurable_score hA5.memLp_score hτ
      fun _ hK => tendsto_outerLIntegral_empProcSup_remFun_of_lipschitz S.measurable_Z S.indep_Z
        S.law_Z (g := fun θ z => Real.log (1 - D θ (S.T θ z)))
        (fun θ => (measurable_const.sub ((hDm θ).comp (S.measurable_T θ))).log)
        (S.measurable_scoreZ hDm hA5.measurable_score hτm) hρ hMZm hMZ2 hlipZ hdiffZ
        hK.isBounded hm.tendsto_atTop)
    hDhat hA3 hrate

end Setting

end Adversarial
