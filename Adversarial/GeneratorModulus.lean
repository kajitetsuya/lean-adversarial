/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/

import Adversarial.InvertedHellinger
import Adversarial.DiscBracketing
import EmpiricalProcess.Statistics.MEstimators

/-!
# The log-ratio classes, Assumption 1, and the modulus of Theorem 2′

Proof of Theorem 2′ (PDF pp. 41–42). `D` is a version of the oracle `D_θ`.

* `Setting.logRatio`, `Setting.logRatioZ`: `log D_{θ₀} − log D_θ` on `𝒳` and
  `log(1 − D_{θ₀}) ∘ T_{θ₀} − log(1 − D_θ) ∘ T_θ` on `𝒵`, in difference form.
* `Setting.paramClass`, `Setting.paramClassZ`: the classes `𝓜¹_δ` and `𝓜²_δ`.
* `Setting.ParamEntropy`: **Assumption 1** in the form the proof uses.
* `Setting.bernsteinFun_logRatio_le`, `Setting.bernsteinFun_logRatioZ_le`: Lemma S.3 at a version.
* `Setting.sqrt_mul_modulus_eq`: `√n (W(θ) − W(θ₀))` is `𝔾ₙ` of the first log ratio plus
  `√(n/m) 𝔾̃ₘ` of the second, with `W(θ) = −𝕄_θ(D_θ) + M_θ(D_θ)`.
* `Setting.outerLIntegral_modulus_le`: E4 on both classes bounds the outer expectation of the
  modulus by a factor depending on `A`, `C`, and `n/m` times `δ + n^{−1/2}`.
-/

universe u v w

namespace Adversarial

open MeasureTheory Set
open scoped ENNReal NNReal
open EmpiricalProcess (outerLIntegral bernsteinFunSq bernsteinFun bBracketingIntegral empProc
    empProcSup outerLIntegral_mono outerLIntegral_add_le outerLIntegral_const_mul_le)
open EmpiricalProcess.MEstimators (locSup)

/-! ### Scalar facts -/

/-- E4's bound with `J ≤ A r` at radius `2r`: `80 J (1 + J/(4r²s)) ≤ 80 A r + 20 A²/s`. -/
private theorem maximal_bound_le {J : ℝ≥0∞} {A r s : ℝ} (hA : 0 ≤ A) (hr : 0 < r) (hs : 0 < s)
    (hJ : J ≤ ENNReal.ofReal (A * r)) :
    ((80 : ℝ≥0) : ℝ≥0∞) * J * (1 + J / ENNReal.ofReal ((2 * r) ^ 2 * s)) ≤
      ENNReal.ofReal (80 * A * r + 20 * A ^ 2 * s⁻¹) := by
  have hr' := hr.ne'
  have hs' := hs.ne'
  calc ((80 : ℝ≥0) : ℝ≥0∞) * J * (1 + J / ENNReal.ofReal ((2 * r) ^ 2 * s))
      ≤ ((80 : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (A * r) *
          (1 + ENNReal.ofReal (A * r) / ENNReal.ofReal ((2 * r) ^ 2 * s)) := by
        gcongr
    _ = ENNReal.ofReal (80 * (A * r) * (1 + A * r / ((2 * r) ^ 2 * s))) := by
        simp (disch := positivity) only [ENNReal.ofReal_add, ENNReal.ofReal_mul,
          ENNReal.ofReal_div_of_pos, ENNReal.ofReal_one, ENNReal.ofReal_ofNat, ENNReal.coe_ofNat]
    _ = ENNReal.ofReal (80 * A * r + 20 * A ^ 2 * s⁻¹) := by
        congr 1
        field_simp
        ring

/-- The two E4 bounds add up to the stated modulus, with `t = √(n/m)`, `u = n^{−1/2}`, and
`t² = q = n/m`. -/
private theorem modulus_scalar_le {A C δ t u q : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) (hδ : 0 < δ)
    (ht : 0 ≤ t) (hu : 0 ≤ u) (hq : t ^ 2 = q) :
    80 * A * δ + 20 * A ^ 2 * u + t * (80 * A * ((C + 1) * δ) + 20 * A ^ 2 * (t * u)) ≤
      (80 * A + 20 * A ^ 2) * (1 + (C + 1) * t + (C + 1) * q) * (δ + u) := by
  subst hq
  have e : (80 * A + 20 * A ^ 2) * (1 + (C + 1) * t + (C + 1) * t ^ 2) * (δ + u) -
      (80 * A * δ + 20 * A ^ 2 * u + t * (80 * A * ((C + 1) * δ) + 20 * A ^ 2 * (t * u))) =
      80 * A * (u + (C + 1) * t * u + (C + 1) * t ^ 2 * (δ + u)) +
        20 * A ^ 2 * (δ + (C + 1) * t * δ + (C + 1) * t ^ 2 * δ + (C + 1) * t * u +
          C * t ^ 2 * u) := by
    ring
  have h : 0 ≤ 80 * A * (u + (C + 1) * t * u + (C + 1) * t ^ 2 * (δ + u)) +
      20 * A ^ 2 * (δ + (C + 1) * t * δ + (C + 1) * t ^ 2 * δ + (C + 1) * t * u +
        C * t ^ 2 * u) := by
    positivity
  linarith

namespace Setting

variable {Ω : Type u} {𝒳 𝒵 : Type v} {Θ : Type w} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
  [MeasurableSpace 𝒵] (S : Setting Ω 𝒳 𝒵 Θ)

/-- `log D_{θ₀} − log D_θ` at a version `D` (difference form: it differs from `log(D_{θ₀}/D_θ)`
where `D_θ = 0`, since `Real.log 0 = 0`, and it is what the sample criterion produces). -/
noncomputable def logRatio (_S : Setting Ω 𝒳 𝒵 Θ) (D : Θ → 𝒳 → ℝ) (θ₀ θ : Θ) (x : 𝒳) : ℝ :=
  Real.log (D θ₀ x) - Real.log (D θ x)

/-- `log(1 − D_{θ₀}) ∘ T_{θ₀} − log(1 − D_θ) ∘ T_θ` on `𝒵`. -/
noncomputable def logRatioZ (D : Θ → 𝒳 → ℝ) (θ₀ θ : Θ) (z : 𝒵) : ℝ :=
  Real.log (1 - D θ₀ (S.T θ₀ z)) - Real.log (1 - D θ (S.T θ z))

/-- The class `𝓜¹_δ` of PDF p. 42 (printed `{log(D_{θ₀}/D_θ) : h(θ, θ₀) ≤ δ}`), here
`{log D_{θ₀} − log D_θ : h(θ, θ₀) < δ}` at the version `D`. -/
noncomputable def paramClass (D : Θ → 𝒳 → ℝ) (θ₀ : Θ) (δ : ℝ) : Set (𝒳 → ℝ) :=
  S.logRatio D θ₀ '' {θ | hellDist (S.model θ) (S.model θ₀) < δ}

/-- The class `𝓜²_δ` of PDF p. 42 (printed with `log((1 − D_{θ₀}) ∘ T_{θ₀}/(1 − D_θ) ∘ T_θ)`
and `h̃(θ, θ₀) ≤ δ`), here the difference `logRatioZ` at the version `D` over
`h̃(θ, θ₀) < δ`. -/
noncomputable def paramClassZ (D : Θ → 𝒳 → ℝ) (θ₀ : Θ) (δ : ℝ) : Set (𝒵 → ℝ) :=
  S.logRatioZ D θ₀ '' {θ | S.invertedHellDist θ θ₀ < δ}

/-- **Assumption 1**, in the form its proof of Theorem 2′ uses:
`J_[](2δ, 𝓜¹_δ, ‖·‖_{P₀,B}) ≲ δ` and `J_[](2δ, 𝓜²_δ, ‖·‖_{P̃₀,B}) ≲ δ` for every `δ > 0`. It
follows from the printed `N_[](ε, 𝒫_δ, h) ≲ (δ/ε)^r` and `N_[](ε, 𝒫̃_δ, h̃) ≲ (δ/ε)^r` by the
bracket transfer of PDF p. 42 (carried out there for `𝓜¹`; "similarly" for `𝓜²`). -/
def ParamEntropy (D : Θ → 𝒳 → ℝ) (θ₀ : Θ) : Prop :=
  ∃ A : ℝ, ∀ δ : ℝ, 0 < δ →
    bBracketingIntegral S.P₀ (2 * δ) (S.paramClass D θ₀ δ) ≤ ENNReal.ofReal (A * δ) ∧
    bBracketingIntegral S.Pz (2 * δ) (S.paramClassZ D θ₀ δ) ≤ ENNReal.ofReal (A * δ)

/-! ### Integrability -/

/-- `log D_θ` is `P₀`-integrable: it is `≤ 0` `P₀`-a.e. and its loss is finite. -/
theorem integrable_log_oracle (θ : Θ) :
    Integrable (fun x => Real.log (S.oracle θ x)) S.P₀ := by
  have hac₀ : S.P₀ ≪ S.P₀ + S.model θ :=
    Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)
  have hfin := popLoss_oracleDisc_ne_top (P₀ := S.P₀) (P := S.model θ)
  rw [popLoss, ENNReal.add_ne_top] at hfin
  have h : Integrable (fun x => -Real.log (oracleDisc S.P₀ (S.model θ) x)) S.P₀ := by
    refine ⟨measurable_oracleDisc.log.neg.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal ?_).2 hfin.1.lt_top⟩
    filter_upwards [hac₀.ae_le (oracleDisc_le_one_ae (P₀ := S.P₀) (P := S.model θ))] with x hx
    exact neg_nonneg.2 (Real.log_nonpos (oracleDisc_nonneg x) hx)
  simpa [oracle] using h.neg

/-- `log(1 − D_θ)` is `P_θ`-integrable. -/
theorem integrable_log_one_sub_oracle (θ : Θ) :
    Integrable (fun x => Real.log (1 - S.oracle θ x)) (S.model θ) := by
  have hac : S.model θ ≪ S.P₀ + S.model θ :=
    Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)
  have hfin := popLoss_oracleDisc_ne_top (P₀ := S.P₀) (P := S.model θ)
  rw [popLoss, ENNReal.add_ne_top] at hfin
  have h : Integrable (fun x => -Real.log (1 - oracleDisc S.P₀ (S.model θ) x)) (S.model θ) := by
    refine ⟨(measurable_const.sub measurable_oracleDisc).log.neg.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal ?_).2 hfin.2.lt_top⟩
    filter_upwards [hac.ae_le (oracleDisc_le_one_ae (P₀ := S.P₀) (P := S.model θ))] with x hx
    exact neg_nonneg.2 (Real.log_nonpos (sub_nonneg.2 hx) (sub_le_self _ (oracleDisc_nonneg x)))
  simpa [oracle] using h.neg

/-! ### Lemma S.3 at a version -/

/-- Lemma S.3 at a version: `‖log D_{θ₀} − log D_θ‖_{P₀,B} ≤ 2 h(θ, θ₀)`
(constant `4` for the square, as p. 42 uses; p. 49 prints `8`). -/
theorem bernsteinFun_logRatio_le {D : Θ → 𝒳 → ℝ}
    (hDae : ∀ θ, D θ =ᵐ[S.P₀ + S.model θ] S.oracle θ) (θ₀ θ : Θ) :
    bernsteinFun S.P₀ (S.logRatio D θ₀ θ) ≤
      ENNReal.ofReal (2 * hellDist (S.model θ) (S.model θ₀)) := by
  have hae : ∀ θ', D θ' =ᵐ[S.P₀] S.oracle θ' := fun θ' =>
    (hDae θ').filter_mono (ae_mono (Measure.le_add_right le_rfl))
  have hpos : ∀ θ', ∀ᵐ x ∂S.P₀, 0 < S.oracle θ' x := fun θ' => oracleDisc_pos_ae
  have e : bernsteinFunSq S.P₀ (S.logRatio D θ₀ θ) =
      bernsteinFunSq S.P₀ (fun x => Real.log (S.oracle θ₀ x / S.oracle θ x)) := by
    refine lintegral_congr_ae ?_
    filter_upwards [hae θ₀, hae θ, hpos θ₀, hpos θ] with x h₀ h₁ p₀ p₁
    rw [logRatio, h₀, h₁, Real.log_div p₀.ne' p₁.ne']
  have hh : hellSq (S.model θ₀) (S.model θ) ≤
      ENNReal.ofReal (hellDist (S.model θ) (S.model θ₀) ^ 2) := by
    rw [hellDist_sq, hellSq_comm, ENNReal.ofReal_toReal
      (ne_top_of_le_ne_top ENNReal.ofNat_ne_top (hellSq_le_two _ _))]
  rw [bernsteinFun, e]
  exact rpow_half_le_two_mul (hellDist_nonneg _ _)
    (bernsteinFunSq_log_oracleDisc_div_le S.P₀ (S.model θ₀) (S.model θ)) hh

/-- Lemma S.3 at a version, synthetic side: `‖·‖_{P̃₀,B} ≤ 2 h̃(θ, θ₀)`
(constant `4` for the square, as p. 42 uses; p. 49 prints `8`). -/
theorem bernsteinFun_logRatioZ_le {D : Θ → 𝒳 → ℝ}
    (hDae : ∀ θ, D θ =ᵐ[S.P₀ + S.model θ] S.oracle θ) (θ₀ θ : Θ) :
    bernsteinFun S.Pz (S.logRatioZ D θ₀ θ) ≤ ENNReal.ofReal (2 * S.invertedHellDist θ θ₀) := by
  have hae : ∀ θ', ∀ᵐ z ∂S.Pz, D θ' (S.T θ' z) = S.oracle θ' (S.T θ' z) := fun θ' =>
    ae_of_ae_map (S.measurable_T θ').aemeasurable
      ((hDae θ').filter_mono (ae_mono (Measure.le_add_left le_rfl)))
  have e : bernsteinFunSq S.Pz (S.logRatioZ D θ₀ θ) =
      bernsteinFunSq S.Pz (fun z =>
        Real.log ((1 - S.oracle θ₀ (S.T θ₀ z)) / (1 - S.oracle θ (S.T θ z)))) := by
    refine lintegral_congr_ae ?_
    filter_upwards [hae θ₀, hae θ, S.one_sub_oracle_pos_ae θ₀, S.one_sub_oracle_pos_ae θ]
      with z h₀ h₁ p₀ p₁
    rw [logRatioZ, h₀, h₁, Real.log_div p₀.ne' p₁.ne']
  have hh : S.invertedHellSq θ₀ θ ≤ ENNReal.ofReal (S.invertedHellDist θ θ₀ ^ 2) := by
    rw [invertedHellSq_comm, invertedHellDist, Real.sq_sqrt ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal
      (ne_top_of_le_ne_top ENNReal.ofNat_ne_top (S.invertedHellSq_le_four _ _))]
  rw [bernsteinFun, e]
  exact rpow_half_le_two_mul (S.invertedHellDist_nonneg _ _)
    (S.bernsteinFunSq_log_one_sub_oracle_div_le θ₀ θ) hh

/-! ### The modulus -/

/-- For every `ω`, with `W(θ) = −𝕄_θ(D_θ) + M_θ(D_θ)`:
`√n (W(θ) − W(θ₀)) = 𝔾ₙ(log D_{θ₀} − log D_θ) + √(n/m) 𝔾̃ₘ(log(1 − D_{θ₀}) ∘ T_{θ₀} − …)`. -/
theorem sqrt_mul_modulus_eq {D : Θ → 𝒳 → ℝ} (hDm : ∀ θ, Measurable (D θ))
    (hDae : ∀ θ, D θ =ᵐ[S.P₀ + S.model θ] S.oracle θ) (θ₀ θ : Θ) {n : ℕ} (hn : 0 < n)
    (hmn : 0 < S.m n) (ω : Ω) :
    Real.sqrt n *
        ((-S.sampleCrit n θ (D θ) ω + popCrit S.P₀ (S.model θ) (S.oracle θ)) -
          (-S.sampleCrit n θ₀ (D θ₀) ω + popCrit S.P₀ (S.model θ₀) (S.oracle θ₀))) =
      empProc S.P₀ (S.logRatio D θ₀ θ) (fun i : Fin n => S.X i ω) +
        Real.sqrt ((n : ℝ) / S.m n) *
          empProc S.Pz (S.logRatioZ D θ₀ θ) (fun j : Fin (S.m n) => S.Z j ω) := by
  -- The versions' log terms are integrable, by `integrable_log_oracle`,
  -- `integrable_log_one_sub_oracle`, and the a.e. agreement.
  have hi : ∀ θ', Integrable (fun x => Real.log (D θ' x)) S.P₀ := fun θ' =>
    (S.integrable_log_oracle θ').congr
      (((hDae θ').filter_mono (ae_mono (Measure.le_add_right le_rfl))).mono fun x hx => by
        simp only [hx])
  have hj : ∀ θ', Integrable (fun z => Real.log (1 - D θ' (S.T θ' z))) S.Pz := by
    intro θ'
    have h : Integrable (fun x => Real.log (1 - D θ' x)) (S.model θ') :=
      (S.integrable_log_one_sub_oracle θ').congr
        (((hDae θ').filter_mono (ae_mono (Measure.le_add_left le_rfl))).mono fun x hx => by
          simp only [hx])
    exact h.comp_measurable (S.measurable_T θ')
  -- `M_θ(D_θ) = P₀ log D_θ + P̃₀ log(1 − D_θ ∘ T_θ)`, at the version.
  have hW : ∀ θ', popCrit S.P₀ (S.model θ') (S.oracle θ') =
      ∫ x, Real.log (D θ' x) ∂S.P₀ + ∫ z, Real.log (1 - D θ' (S.T θ' z)) ∂S.Pz := by
    intro θ'
    have hm : Measurable fun x => Real.log (1 - D θ' x) := (measurable_const.sub (hDm θ')).log
    rw [← popCrit_congr_ae (hDae θ'), popCrit, model,
      integral_map (S.measurable_T θ').aemeasurable hm.aestronglyMeasurable]
  have hI₁ : ∫ x, S.logRatio D θ₀ θ x ∂S.P₀ =
      ∫ x, Real.log (D θ₀ x) ∂S.P₀ - ∫ x, Real.log (D θ x) ∂S.P₀ :=
    integral_sub (hi θ₀) (hi θ)
  have hI₂ : ∫ z, S.logRatioZ D θ₀ θ z ∂S.Pz =
      ∫ z, Real.log (1 - D θ₀ (S.T θ₀ z)) ∂S.Pz - ∫ z, Real.log (1 - D θ (S.T θ z)) ∂S.Pz :=
    integral_sub (hj θ₀) (hj θ)
  have e := sqrt_mul_twoSampleMean_sub_eq hn hmn (fun i => S.logRatio D θ₀ θ (S.X i ω))
    (fun j => S.logRatioZ D θ₀ θ (S.Z j ω)) (∫ x, S.logRatio D θ₀ θ x ∂S.P₀)
    (∫ z, S.logRatioZ D θ₀ θ z ∂S.Pz)
  simp only [empProc]
  rw [← e, hI₁, hI₂, hW θ, hW θ₀]
  simp only [sampleCrit, empCrit, logRatio, logRatioZ, Finset.sum_sub_distrib]
  ring

/-- The modulus of Theorem 2′ (PDF p. 42), for fixed `n` and `δ`. -/
theorem outerLIntegral_modulus_le (θ₀ : Θ)
    {D : Θ → 𝒳 → ℝ} (hDm : ∀ θ, Measurable (D θ)) (_hD : ∀ θ x, D θ x ∈ Set.Icc 0 1)
    (hDae : ∀ θ, D θ =ᵐ[S.P₀ + S.model θ] S.oracle θ) {A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hJ : ∀ δ : ℝ, 0 < δ →
      bBracketingIntegral S.P₀ (2 * δ) (S.paramClass D θ₀ δ) ≤ ENNReal.ofReal (A * δ) ∧
      bBracketingIntegral S.Pz (2 * δ) (S.paramClassZ D θ₀ δ) ≤ ENNReal.ofReal (A * δ))
    (hCθ : ∀ θ, S.invertedHellDist θ θ₀ ≤ C * hellDist (S.model θ) (S.model θ₀))
    {n : ℕ} (hn : 0 < n) (hmn : 0 < S.m n) {δ : ℝ} (hδ : 0 < δ) :
    outerLIntegral S.μ (fun ω => ENNReal.ofReal (Real.sqrt n) *
      locSup (fun θ => -S.sampleCrit n θ (D θ) ω + popCrit S.P₀ (S.model θ) (S.oracle θ))
        (fun θ => hellDist (S.model θ) (S.model θ₀)) θ₀ δ) ≤
      ENNReal.ofReal ((80 * A + 20 * A ^ 2) *
        (1 + (C + 1) * Real.sqrt ((n : ℝ) / S.m n) + (C + 1) * ((n : ℝ) / S.m n)) *
          (δ + (Real.sqrt n)⁻¹)) := by
  have hsn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hn)
  have hsm : 0 < Real.sqrt (S.m n : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hmn)
  set δ' := (C + 1) * δ with hδ'_def
  have hδ' : 0 < δ' := by positivity
  set F₁ := S.paramClass D θ₀ δ with hF₁
  set F₂ := S.paramClassZ D θ₀ δ' with hF₂
  -- Pointwise: the modulus is at most `‖𝔾ₙ‖_{𝓜¹_δ} + √(n/m) ‖𝔾̃ₘ‖_{𝓜²_{(C+1)δ}}`.
  have hpt : ∀ ω, ENNReal.ofReal (Real.sqrt n) * locSup
      (fun θ => -S.sampleCrit n θ (D θ) ω + popCrit S.P₀ (S.model θ) (S.oracle θ))
      (fun θ => hellDist (S.model θ) (S.model θ₀)) θ₀ δ ≤
      empProcSup S.P₀ F₁ (fun i : Fin n => S.X i ω) +
        ENNReal.ofReal (Real.sqrt ((n : ℝ) / S.m n)) *
          empProcSup S.Pz F₂ (fun j : Fin (S.m n) => S.Z j ω) := by
    intro ω
    simp only [locSup, ENNReal.mul_iSup]
    refine iSup₂_le fun θ hθ => ?_
    have key := S.sqrt_mul_modulus_eq hDm hDae θ₀ θ hn hmn ω
    have hθ' : S.invertedHellDist θ θ₀ < δ' :=
      calc S.invertedHellDist θ θ₀ ≤ C * hellDist (S.model θ) (S.model θ₀) := hCθ θ
        _ ≤ C * δ := mul_le_mul_of_nonneg_left hθ.le hC
        _ < δ' := by rw [hδ'_def]; linarith
    calc ENNReal.ofReal (Real.sqrt n) * ENNReal.ofReal
          |(-S.sampleCrit n θ (D θ) ω + popCrit S.P₀ (S.model θ) (S.oracle θ)) -
            (-S.sampleCrit n θ₀ (D θ₀) ω + popCrit S.P₀ (S.model θ₀) (S.oracle θ₀))|
        = ENNReal.ofReal |Real.sqrt n *
            ((-S.sampleCrit n θ (D θ) ω + popCrit S.P₀ (S.model θ) (S.oracle θ)) -
              (-S.sampleCrit n θ₀ (D θ₀) ω + popCrit S.P₀ (S.model θ₀) (S.oracle θ₀)))| := by
          rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
      _ = ENNReal.ofReal |empProc S.P₀ (S.logRatio D θ₀ θ) (fun i : Fin n => S.X i ω) +
            Real.sqrt ((n : ℝ) / S.m n) *
              empProc S.Pz (S.logRatioZ D θ₀ θ) (fun j : Fin (S.m n) => S.Z j ω)| := by
          rw [key]
      _ ≤ ENNReal.ofReal
            (|empProc S.P₀ (S.logRatio D θ₀ θ) (fun i : Fin n => S.X i ω)| +
              Real.sqrt ((n : ℝ) / S.m n) *
                |empProc S.Pz (S.logRatioZ D θ₀ θ) (fun j : Fin (S.m n) => S.Z j ω)|) := by
          refine ENNReal.ofReal_le_ofReal ((abs_add_le _ _).trans_eq ?_)
          rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      _ = ENNReal.ofReal
            |empProc S.P₀ (S.logRatio D θ₀ θ) (fun i : Fin n => S.X i ω)| +
          ENNReal.ofReal (Real.sqrt ((n : ℝ) / S.m n)) * ENNReal.ofReal
            |empProc S.Pz (S.logRatioZ D θ₀ θ) (fun j : Fin (S.m n) => S.Z j ω)| := by
          rw [ENNReal.ofReal_add (abs_nonneg _) (by positivity),
            ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
      _ ≤ _ := by
          gcongr
          · exact le_iSup₂_of_le (f := fun f (_ : f ∈ F₁) => ENNReal.ofReal
              |empProc S.P₀ f (fun i : Fin n => S.X i ω)|) _
              (mem_image_of_mem _ hθ) le_rfl
          · exact le_iSup₂_of_le (f := fun f (_ : f ∈ F₂) => ENNReal.ofReal
              |empProc S.Pz f (fun j : Fin (S.m n) => S.Z j ω)|) _
              (mem_image_of_mem _ hθ') le_rfl
  -- Both classes lie in Bernstein balls: radius `2δ` and `2(C + 1)δ` (Lemma S.3).
  have hB₁ : ∀ f ∈ F₁, Measurable f ∧ bernsteinFun S.P₀ f ≤ ENNReal.ofReal (2 * δ) := by
    rintro f ⟨θ, hθ, rfl⟩
    have hθ' : hellDist (S.model θ) (S.model θ₀) < δ := hθ
    exact ⟨(hDm θ₀).log.sub (hDm θ).log, (S.bernsteinFun_logRatio_le hDae θ₀ θ).trans
      (ENNReal.ofReal_le_ofReal (by linarith))⟩
  have hB₂ : ∀ f ∈ F₂, Measurable f ∧ bernsteinFun S.Pz f ≤ ENNReal.ofReal (2 * δ') := by
    rintro f ⟨θ, hθ, rfl⟩
    have hθ' : S.invertedHellDist θ θ₀ < δ' := hθ
    exact ⟨(measurable_const.sub ((hDm θ₀).comp (S.measurable_T θ₀))).log.sub
      (measurable_const.sub ((hDm θ).comp (S.measurable_T θ))).log,
      (S.bernsteinFun_logRatioZ_le hDae θ₀ θ).trans (ENNReal.ofReal_le_ofReal (by linarith))⟩
  -- E4 on the actual and the latent sample.
  have hE₁ := EmpiricalProcess.outerLIntegral_sample_empProcSup_le S.measurable_X S.indep_X
    S.law_X F₁ hn (by positivity) hB₁
  have hE₂ := EmpiricalProcess.outerLIntegral_sample_empProcSup_le S.measurable_Z S.indep_Z
    S.law_Z F₂ hmn (by positivity) hB₂
  have hminv : (Real.sqrt (S.m n : ℝ))⁻¹ =
      Real.sqrt ((n : ℝ) / S.m n) * (Real.sqrt n)⁻¹ := by
    rw [Real.sqrt_div (Nat.cast_nonneg _)]
    field_simp
  calc outerLIntegral S.μ (fun ω => ENNReal.ofReal (Real.sqrt n) *
        locSup
          (fun θ => -S.sampleCrit n θ (D θ) ω + popCrit S.P₀ (S.model θ) (S.oracle θ))
          (fun θ => hellDist (S.model θ) (S.model θ₀)) θ₀ δ)
      ≤ outerLIntegral S.μ (fun ω =>
          empProcSup S.P₀ F₁ (fun i : Fin n => S.X i ω) +
          ENNReal.ofReal (Real.sqrt ((n : ℝ) / S.m n)) *
            empProcSup S.Pz F₂ (fun j : Fin (S.m n) => S.Z j ω)) :=
        outerLIntegral_mono hpt
    _ ≤ outerLIntegral S.μ (fun ω =>
          empProcSup S.P₀ F₁ (fun i : Fin n => S.X i ω)) +
        outerLIntegral S.μ (fun ω => ENNReal.ofReal (Real.sqrt ((n : ℝ) / S.m n)) *
          empProcSup S.Pz F₂ (fun j : Fin (S.m n) => S.Z j ω)) :=
        outerLIntegral_add_le _ _
    _ ≤ outerLIntegral S.μ (fun ω =>
          empProcSup S.P₀ F₁ (fun i : Fin n => S.X i ω)) +
        ENNReal.ofReal (Real.sqrt ((n : ℝ) / S.m n)) * outerLIntegral S.μ (fun ω =>
          empProcSup S.Pz F₂ (fun j : Fin (S.m n) => S.Z j ω)) :=
        add_le_add le_rfl (outerLIntegral_const_mul_le _ _)
    _ ≤ ENNReal.ofReal (80 * A * δ + 20 * A ^ 2 * (Real.sqrt n)⁻¹) +
        ENNReal.ofReal (Real.sqrt ((n : ℝ) / S.m n)) *
          ENNReal.ofReal (80 * A * δ' + 20 * A ^ 2 * (Real.sqrt (S.m n : ℝ))⁻¹) := by
        gcongr
        · exact hE₁.trans (maximal_bound_le hA hδ hsn (hJ δ hδ).1)
        · exact hE₂.trans (maximal_bound_le hA hδ' hsm (hJ δ' hδ').2)
    _ = ENNReal.ofReal (80 * A * δ + 20 * A ^ 2 * (Real.sqrt n)⁻¹ +
          Real.sqrt ((n : ℝ) / S.m n) * (80 * A * ((C + 1) * δ) +
            20 * A ^ 2 * (Real.sqrt ((n : ℝ) / S.m n) * (Real.sqrt n)⁻¹))) := by
        rw [hminv, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (modulus_scalar_le hA hC hδ (Real.sqrt_nonneg _)
          (by positivity) (Real.sq_sqrt (by positivity)))

end Setting

end Adversarial
