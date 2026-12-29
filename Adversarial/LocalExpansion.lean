/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/

import Adversarial.Normality

/-!
# Lemma S.1: the local expansion of the sample criterion

Lemma S.1 (PDF pp. 46–47) gives, uniformly in `h` over compacts,
`n[𝕄_{θ₀+h/√n}(D_{θ₀+h/√n}) − 𝕄_{θ₀}(D_{θ₀})] = −h'Zₙ + h'Ĩh/4 + o*_P(1)`, the hypothesis
`Setting.LocalExpansion` of Theorem 3. Here it is split into a population part and two sample
remainders (items 8, 13–14 of `docs/Deviations.md`):

* `Setting.oracleCrit`, `Setting.PopExpansion`: `M(θ) = M_θ(D_θ)` and its quadratic expansion
  `M(θ₀ + g) − M(θ₀) = g'Ĩg/4 + o(‖g‖²)`.
* `Setting.remX`, `Setting.remZ`, `Setting.UniformNegligible`: the actual- and synthetic-sample
  remainders at `θ = θ₀ + h/√n`, and their negligibility uniformly over compacts.
* `Setting.integrable_log_of_ae_eq_oracle`, `Setting.integrable_log_one_sub_of_ae_eq_oracle`: the
  log terms of every version are integrable, so the centerings in `remX`, `remZ` are genuine.
* `Setting.sampleCrit_sub_eq`: the exact decomposition, for every `n` (also `n = 0`).
* `Setting.localExpansion_of_popExpansion`: **Lemma S.1**, and `Setting.normality_of_popExpansion`:
  Theorem 3 with Lemma S.1's hypotheses in place of `LocalExpansion`.
-/

universe u v

namespace Adversarial

open MeasureTheory ProbabilityTheory Set Filter Topology Matrix
open scoped ENNReal NNReal InnerProductSpace
open EmpiricalProcess (DistTendstoOuterProb WeakConv)
open EmpiricalProcess.MEstimators (BoundedOuterProb)

variable {k : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin k)

namespace Setting

variable {Ω : Type u} {𝒳 𝒵 : Type v} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
  [MeasurableSpace 𝒵] (S : Setting Ω 𝒳 𝒵 (EuclideanSpace ℝ (Fin k)))

/-- `M(θ) = M_θ(D_θ)`, the population criterion at the oracle. -/
noncomputable def oracleCrit (θ : E) : ℝ := popCrit S.P₀ (S.model θ) (S.oracle θ)

/-- The population expansion `M(θ₀ + g) − M(θ₀) = g'Ĩg/4 + o(‖g‖²)`
(item 13 of `docs/Deviations.md`). -/
def PopExpansion (θ₀ : E) (Itilde : Matrix (Fin k) (Fin k) ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ g : E, ‖g‖ < δ →
    |S.oracleCrit (θ₀ + g) - S.oracleCrit θ₀ - quadForm Itilde g / 4| ≤ ε * ‖g‖ ^ 2

/-- `R n h ω → 0` in outer probability, uniformly over `h` in each compact
(item 8 of `docs/Deviations.md`). -/
def UniformNegligible (R : ℕ → E → Ω → ℝ) : Prop :=
  ∀ K : Set E, IsCompact K → ∀ ε : ℝ, 0 < ε →
    Tendsto (fun n : ℕ => S.μ {ω | ∃ h ∈ K, ε < |R n h ω|}) atTop (𝓝 0)

/-- The actual-sample remainder at `θ = θ₀ + h/√n`:
`n(ℙ₀ − P₀)(log D_θ − log D_{θ₀}) + h'√n(ℙ₀ − P₀)(1 − D_{θ₀})ℓ̇`. -/
noncomputable def remX (D : E → 𝒳 → ℝ) (θ₀ : E) (ℓ : 𝒳 → E) (n : ℕ) (h : E) (ω : Ω) : ℝ :=
  (n : ℝ) * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
        (Real.log (D (θ₀ + (Real.sqrt n)⁻¹ • h) (S.X i ω)) - Real.log (D θ₀ (S.X i ω))) -
      (∫ x, Real.log (D (θ₀ + (Real.sqrt n)⁻¹ • h) x) ∂S.P₀ - ∫ x, Real.log (D θ₀ x) ∂S.P₀)) +
    ⟪h, Real.sqrt n • ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, S.scoreX D θ₀ ℓ (S.X i ω) -
      ∫ x, S.scoreX D θ₀ ℓ x ∂S.P₀)⟫_ℝ

/-- The synthetic-sample remainder at `θ = θ₀ + h/√n`:
`n[(ℙ_θ − P_θ) log(1 − D_θ) − (ℙ_{θ₀} − P_{θ₀}) log(1 − D_{θ₀})]
− h'√n(ℙ̃₀ − P̃₀)(D_{θ₀}ℓ̇ ∘ T_{θ₀} + τ)`.
It takes the place of Assumption 4's `τ` condition and Assumption 6
(item 14 of `docs/Deviations.md`). -/
noncomputable def remZ (D : E → 𝒳 → ℝ) (θ₀ : E) (ℓ : 𝒳 → E) (τ : 𝒵 → E) (n : ℕ) (h : E)
    (ω : Ω) : ℝ :=
  (n : ℝ) * (((S.m n : ℝ)⁻¹ * ∑ j ∈ Finset.range (S.m n), Real.log (1 -
          D (θ₀ + (Real.sqrt n)⁻¹ • h) (S.T (θ₀ + (Real.sqrt n)⁻¹ • h) (S.Z j ω))) -
        ∫ x, Real.log (1 - D (θ₀ + (Real.sqrt n)⁻¹ • h) x) ∂S.model (θ₀ + (Real.sqrt n)⁻¹ • h)) -
      ((S.m n : ℝ)⁻¹ * ∑ j ∈ Finset.range (S.m n), Real.log (1 - D θ₀ (S.T θ₀ (S.Z j ω))) -
        ∫ x, Real.log (1 - D θ₀ x) ∂S.model θ₀)) -
    ⟪h, Real.sqrt n • ((S.m n : ℝ)⁻¹ • ∑ j ∈ Finset.range (S.m n), S.scoreZ D θ₀ ℓ τ (S.Z j ω) -
      ∫ z, S.scoreZ D θ₀ ℓ τ z ∂S.Pz)⟫_ℝ

/-- `log D_θ ∈ L¹(P₀)` for every version `D` of the oracle. -/
theorem integrable_log_of_ae_eq_oracle {D : E → 𝒳 → ℝ} (hDm : ∀ θ, Measurable (D θ))
    (hDae : ∀ θ, D θ =ᵐ[S.P₀ + S.model θ] S.oracle θ) (θ : E) :
    Integrable (fun x => Real.log (D θ x)) S.P₀ :=
  ⟨(hDm θ).log.aestronglyMeasurable, (S.integrable_log_oracle θ).2.congr
    (((hDae θ).filter_mono (ae_mono (Measure.le_add_right le_rfl))).mono fun x hx => by
      simp only [hx])⟩

/-- `log(1 − D_θ) ∈ L¹(P_θ)` for every version `D` of the oracle. -/
theorem integrable_log_one_sub_of_ae_eq_oracle {D : E → 𝒳 → ℝ} (hDm : ∀ θ, Measurable (D θ))
    (hDae : ∀ θ, D θ =ᵐ[S.P₀ + S.model θ] S.oracle θ) (θ : E) :
    Integrable (fun x => Real.log (1 - D θ x)) (S.model θ) :=
  ⟨(measurable_const.sub (hDm θ)).log.aestronglyMeasurable,
    (S.integrable_log_one_sub_oracle θ).2.congr
      (((hDae θ).filter_mono (ae_mono (Measure.le_add_left le_rfl))).mono fun x hx => by
        simp only [hx])⟩

/-- The exact decomposition (no hypothesis on `n` or `S.m n`). -/
theorem sampleCrit_sub_eq {θ₀ : E} {D : E → 𝒳 → ℝ} (hDm : ∀ θ, Measurable (D θ))
    (hD : ∀ θ x, D θ x ∈ Set.Icc 0 1) (hDae : ∀ θ, D θ =ᵐ[S.P₀ + S.model θ] S.oracle θ)
    {ℓ : 𝒳 → E} (hℓm : Measurable ℓ) (hℓ : MemLp ℓ 2 (S.model θ₀)) {τ : 𝒵 → E}
    (hτ : MemLp τ 2 S.Pz) (hτ0 : ∫ z, τ z ∂S.Pz = 0) (Itilde : Matrix (Fin k) (Fin k) ℝ)
    (n : ℕ) (h : E) (ω : Ω) :
    (n : ℝ) * (S.sampleCrit n (θ₀ + (Real.sqrt n)⁻¹ • h) (D (θ₀ + (Real.sqrt n)⁻¹ • h)) ω -
        S.sampleCrit n θ₀ (D θ₀) ω) -
      (-⟪h, S.linTerm D θ₀ ℓ τ n ω⟫_ℝ + quadForm Itilde h / 4) =
    ((n : ℝ) * (S.oracleCrit (θ₀ + (Real.sqrt n)⁻¹ • h) - S.oracleCrit θ₀) -
        quadForm Itilde h / 4) +
      S.remX D θ₀ ℓ n h ω + S.remZ D θ₀ ℓ τ n h ω := by
  have hc := S.integral_scoreX_eq_integral_scoreZ hDm hD hDae hℓm hℓ hτ hτ0
  have hS : ∀ θ : E, S.sampleCrit n θ (D θ) ω =
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Real.log (D θ (S.X i ω)) +
        (S.m n : ℝ)⁻¹ * ∑ j ∈ Finset.range (S.m n), Real.log (1 - D θ (S.T θ (S.Z j ω))) := by
    intro θ
    rw [sampleCrit, empCrit, Fin.sum_univ_eq_sum_range (fun i => Real.log (D θ (S.X i ω))) n,
      Fin.sum_univ_eq_sum_range (fun j => Real.log (1 - D θ (S.T θ (S.Z j ω)))) (S.m n)]
  have hM : ∀ θ : E, S.oracleCrit θ =
      ∫ x, Real.log (D θ x) ∂S.P₀ + ∫ x, Real.log (1 - D θ x) ∂S.model θ := by
    intro θ
    rw [oracleCrit, ← popCrit_congr_ae (hDae θ), popCrit]
  rw [hS, hS, hM, hM, remX, remZ, linTerm, ← hc]
  simp only [inner_smul_right, inner_sub_right, Finset.sum_sub_distrib]
  ring

/-- **Lemma S.1** (PDF pp. 46–47; items 8, 13–14 of `docs/Deviations.md`). -/
theorem localExpansion_of_popExpansion {θ₀ : E} {D : E → 𝒳 → ℝ} (hDm : ∀ θ, Measurable (D θ))
    (hD : ∀ θ x, D θ x ∈ Set.Icc 0 1) (hDae : ∀ θ, D θ =ᵐ[S.P₀ + S.model θ] S.oracle θ)
    {ℓ : 𝒳 → E} (hℓm : Measurable ℓ) (hℓ : MemLp ℓ 2 (S.model θ₀)) {τ : 𝒵 → E}
    (hτ : MemLp τ 2 S.Pz) (hτ0 : ∫ z, τ z ∂S.Pz = 0) {Itilde : Matrix (Fin k) (Fin k) ℝ}
    (hpop : S.PopExpansion θ₀ Itilde) (hX : S.UniformNegligible (S.remX D θ₀ ℓ))
    (hZ : S.UniformNegligible (S.remZ D θ₀ ℓ τ)) :
    S.LocalExpansion D θ₀ ℓ τ Itilde := by
  intro K hK ε hε
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : E)
  set Rp := max R 0
  set ε' := ε / (3 * (Rp ^ 2 + 1)) with hε'def
  have hε' : 0 < ε' := by positivity
  obtain ⟨δ, hδ, hpopδ⟩ := hpop ε' hε'
  have hsqrt : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hlim := (hX K hK (ε / 3) (by positivity)).add (hZ K hK (ε / 3) (by positivity))
  rw [add_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [eventually_gt_atTop 0, hsqrt.eventually_gt_atTop (Rp / δ)] with n hn hsn
  refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  obtain ⟨h, hh, hlt⟩ := hω
  -- The population part is at most `ε'R² < ε/3` on `K`.
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (Nat.cast_pos.2 hn)
  have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.2 hn).ne'
  have hhR : ‖h‖ ≤ Rp := (mem_closedBall_zero_iff.1 (hR hh)).trans (le_max_left _ _)
  have hg : ‖(Real.sqrt n)⁻¹ • h‖ < δ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hs.le), inv_mul_eq_div, div_lt_iff₀ hs]
    rw [div_lt_iff₀ hδ] at hsn
    linarith
  have hsq : ((Real.sqrt n)⁻¹) ^ 2 = (n : ℝ)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  have hq : quadForm Itilde ((Real.sqrt n)⁻¹ • h) = (n : ℝ)⁻¹ * quadForm Itilde h := by
    rw [quadForm_smul, hsq]
  have hng : (n : ℝ) * ‖(Real.sqrt n)⁻¹ • h‖ ^ 2 = ‖h‖ ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_of_nonneg (inv_nonneg.2 hs.le), hsq, ← mul_assoc,
      mul_inv_cancel₀ hn0, one_mul]
  have hP : |(n : ℝ) * (S.oracleCrit (θ₀ + (Real.sqrt n)⁻¹ • h) - S.oracleCrit θ₀) -
      quadForm Itilde h / 4| < ε / 3 := by
    have key : (n : ℝ) * (S.oracleCrit (θ₀ + (Real.sqrt n)⁻¹ • h) - S.oracleCrit θ₀) -
          quadForm Itilde h / 4 =
        (n : ℝ) * (S.oracleCrit (θ₀ + (Real.sqrt n)⁻¹ • h) - S.oracleCrit θ₀ -
          quadForm Itilde ((Real.sqrt n)⁻¹ • h) / 4) := by
      rw [hq]
      field_simp
    rw [key, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    calc (n : ℝ) * |S.oracleCrit (θ₀ + (Real.sqrt n)⁻¹ • h) - S.oracleCrit θ₀ -
          quadForm Itilde ((Real.sqrt n)⁻¹ • h) / 4|
        ≤ (n : ℝ) * (ε' * ‖(Real.sqrt n)⁻¹ • h‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (hpopδ _ hg) (Nat.cast_nonneg _)
      _ = ε' * ‖h‖ ^ 2 := by rw [← hng]; ring
      _ ≤ ε' * Rp ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hhR 2) hε'.le
      _ < ε' * (Rp ^ 2 + 1) := mul_lt_mul_of_pos_left (lt_add_one _) hε'
      _ = ε / 3 := by rw [hε'def]; field_simp
  -- Hence one of the two remainders exceeds `ε/3`.
  rw [S.sampleCrit_sub_eq hDm hD hDae hℓm hℓ hτ hτ0 Itilde n h ω] at hlt
  by_cases h1 : ε / 3 < |S.remX D θ₀ ℓ n h ω|
  · exact Or.inl ⟨h, hh, h1⟩
  by_cases h2 : ε / 3 < |S.remZ D θ₀ ℓ τ n h ω|
  · exact Or.inr ⟨h, hh, h2⟩
  exfalso
  rw [not_lt, abs_le] at h1 h2
  rw [abs_lt] at hP
  rcases lt_abs.1 hlt with hlt | hlt <;> linarith [h1.1, h1.2, h2.1, h2.2, hP.1, hP.2]

/-- **Theorem 3** (PDF p. 31) with Lemma S.1's hypotheses (`hpop`, `hX`, `hZ`) in place of its
conclusion `LocalExpansion`. -/
theorem normality_of_popExpansion {κ : ℝ}
    (hm : GrowingSynthetic S.m κ) (θ₀ : E) {D : E → 𝒳 → ℝ} (hDm : ∀ θ, Measurable (D θ))
    (hD : ∀ θ x, D θ x ∈ Set.Icc 0 1) (hDae : ∀ θ, D θ =ᵐ[S.P₀ + S.model θ] S.oracle θ)
    {ν : Measure 𝒳} {ℓ : 𝒳 → E} {ℓ₂ : 𝒳 → Matrix (Fin k) (Fin k) ℝ}
    (hA5 : S.LocalRegularity ν θ₀ ℓ ℓ₂) {τ : 𝒵 → E} (hτm : Measurable τ) (hτ : MemLp τ 2 S.Pz)
    (hτ0 : ∫ z, τ z ∂S.Pz = 0) (hpop : S.PopExpansion θ₀ (S.adversarialInfo θ₀ ℓ ℓ₂))
    (hX : S.UniformNegligible (S.remX D θ₀ ℓ)) (hZ : S.UniformNegligible (S.remZ D θ₀ ℓ τ))
    {Dhat : ℕ → Ω → E → 𝒳 → ℝ} (hDhat : ∀ n ω θ, IsDisc (Dhat n ω θ))
    {θhat : ℕ → Ω → E} (hA3 : S.NearMinOrth θ₀ D Dhat θhat)
    (hrate : BoundedOuterProb (fun _ => S.μ) fun n ω =>
      Real.sqrt n * ‖θhat n ω - θ₀‖) :
    DistTendstoOuterProb (fun _ => S.μ) (fun (n : ℕ) ω => Real.sqrt n • (θhat n ω - θ₀))
        (fun n ω => matVec (2 • (S.adversarialInfo θ₀ ℓ ℓ₂)⁻¹) (S.linTerm D θ₀ ℓ τ n ω)) atTop ∧
      WeakConv (fun _ => S.μ) (fun (n : ℕ) ω => Real.sqrt n • (θhat n ω - θ₀)) atTop
        (multivariateGaussian 0 ((S.adversarialInfo θ₀ ℓ ℓ₂)⁻¹ * (4 • S.linVar D θ₀ ℓ τ κ) *
          (S.adversarialInfo θ₀ ℓ ℓ₂)⁻¹)) := by
  exact S.normality hm θ₀ hDm hD hDae hA5 hτm hτ hτ0
    (S.localExpansion_of_popExpansion hDm hD hDae hA5.measurable_score hA5.memLp_score hτ hτ0 hpop
    hX hZ) hDhat hA3
    hrate

end Setting

end Adversarial
