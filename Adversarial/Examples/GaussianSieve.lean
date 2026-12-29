/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/

import Adversarial.Examples.GaussianLogistic
import Adversarial.Examples.GaussianRate
import Adversarial.LogisticSieve
import Adversarial.DiscriminatorRate

/-!
# Theorem S.1 for the logit sieve in the Gaussian location model

Theorem S.1 (`Setting.discriminator_rate`) applied to `GaussianLocation.setting` with the feasible
sieve `logitSieve = {Λ(w₀ + w₁x) : |w₀|, |w₁| ≤ 1}`, the same at every stage, and its exact sample
maximizer `logitHat`.

* `GaussianLocation.disc_mem_logitSieve`: the oracle version `disc θ = Λ(θ²/2 − θx)` lies in the
  sieve;
* `GaussianLocation.sieveEntropy_logitSieve`: Assumption S.1 at `δ_n = √(log n / n)`, from
  `bracketingNumber_logitCube_le` and `sieveEntropy_of_bracketingNumber_le` with `s = 2`;
* `GaussianLocation.logitSieve_discriminator_rate`: `d_θ(D̂_θ, D_θ) = O*_P(√(log n / n))` by E3, E4,
  and E5.
-/

namespace Adversarial.GaussianLocation

open MeasureTheory ProbabilityTheory Filter
open scoped Topology
open EmpiricalProcess.MEstimators (BoundedOuterProb)

/-- the logit sieve `{Λ(w₀ + w₁x) : |w₀|, |w₁| ≤ 1}`, the same at every stage. -/
noncomputable def logitSieve : Set (ℝ → ℝ) := logitCube (augment ∘ score) 1

/-- A maximizer of the sample criterion over the logit sieve exists (compact cube, continuity). -/
private theorem logitHat_spec (n : ℕ) (ω : Ω) (θ : Param) :
    ∃ D ∈ logitSieve, ∀ D' ∈ logitSieve,
      empCrit D' (fun i : Fin n => setting.X i ω)
          (fun j : Fin (setting.m n) => setting.T θ (setting.Z j ω)) ≤
        empCrit D (fun i : Fin n => setting.X i ω)
          (fun j : Fin (setting.m n) => setting.T θ (setting.Z j ω)) :=
  exists_isMaxOn_logitCube (augment ∘ score) (fun i : Fin n => setting.X i ω)
    (fun j : Fin (setting.m n) => setting.T θ (setting.Z j ω)) zero_le_one

/-- `D̂_θ`: a maximizer of `𝕄̂_θ` over `logitSieve`, chosen with `Classical.choose` (item 40 of
`docs/Deviations.md`). It depends on `ω` only through `X_1, …, X_n` and `Z_1, …, Z_{m n}` (the
arguments of `empCrit`), and need not be measurable. -/
noncomputable def logitHat (n : ℕ) (ω : Ω) (θ : Param) : ℝ → ℝ :=
  Classical.choose (logitHat_spec n ω θ)

/-- `δ_n = √(log n / n)` (`= 0` for `n ≤ 1`; only large `n` matter). -/
noncomputable def logitRate (n : ℕ) : ℝ := Real.sqrt (Real.log n / n)

/-- `(1, x)` in coordinates. -/
private theorem augment_score_ofLp (x : ℝ) : (augment (score x)).ofLp = ![1, x] := by
  ext i
  fin_cases i <;> simp [augment, score]

/-- The features `x ↦ (1, x)` are measurable. -/
private theorem measurable_augment_score : Measurable (augment ∘ score) := by
  have h : augment ∘ score = fun x => WithLp.toLp 2 ![(1 : ℝ), x] := by
    funext x
    rw [Function.comp_apply, ← augment_score_ofLp, WithLp.toLp_ofLp]
  rw [h]
  refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.2 fun i => ?_)
  fin_cases i
  · exact measurable_const
  · exact measurable_id

/-- The oracle version `disc θ` lies in the logit sieve, at `w = (θ²/2, −θ)`. -/
theorem disc_mem_logitSieve (θ : Param) : disc θ ∈ logitSieve := by
  have hθ : |(θ : ℝ)| ≤ 1 := abs_le.2 θ.2
  have hsq : (θ : ℝ) ^ 2 ≤ 1 := sq_le_one_iff_abs_le_one _ |>.2 hθ
  refine ⟨![(θ : ℝ) ^ 2 / 2, -(θ : ℝ)], ?_, logitDisc_oracleCoeff_eq θ⟩
  intro i
  fin_cases i
  · change |(θ : ℝ) ^ 2 / 2| ≤ 1
    rw [abs_of_nonneg (by positivity)]
    linarith
  · change |-(θ : ℝ)| ≤ 1
    rwa [abs_neg]

/-- `D̂_θ` lies in the logit sieve. -/
theorem logitHat_mem (n : ℕ) (ω : Ω) (θ : Param) : logitHat n ω θ ∈ logitSieve :=
  (Classical.choose_spec (logitHat_spec n ω θ)).1

/-- `D̂_θ` maximizes the sample criterion over the logit sieve. -/
theorem sampleCrit_le_logitHat (n : ℕ) (ω : Ω) (θ : Param) {D : ℝ → ℝ} (hD : D ∈ logitSieve) :
    setting.sampleCrit n θ D ω ≤ setting.sampleCrit n θ (logitHat n ω θ) ω :=
  (Classical.choose_spec (logitHat_spec n ω θ)).2 D hD

/-- `δ_n > 0` for `n ≥ 2`. -/
theorem logitRate_pos {n : ℕ} (hn : 2 ≤ n) : 0 < logitRate n := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  exact Real.sqrt_pos.2 (div_pos (Real.log_pos (by linarith)) (by linarith))

/-- `δ_n → 0`. -/
theorem tendsto_logitRate : Tendsto logitRate atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => Real.log n / n) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have := (Real.continuous_sqrt.tendsto 0).comp h
  rwa [Real.sqrt_zero] at this

/-- **Assumption S.1** for the logit sieve at `δ_n = √(log n / n)`. -/
theorem sieveEntropy_logitSieve (θ : Param) :
    setting.SieveEntropy DiscBracketAdm (fun _ => logitSieve) θ logitRate := by
  set Q := setting.P₀ + setting.model θ
  have hXf := measurable_augment_score
  have hsum : ∀ x, ∑ i, |((augment ∘ score) x).ofLp i| = 1 + |x| := by
    intro x
    rw [Function.comp_apply, augment_score_ofLp, Fin.sum_univ_two]
    simp
  have hint1 : ∀ c : ℝ, Integrable (fun x : ℝ => 1 + |x|) (gaussianReal c 1) := fun c =>
    (integrable_const 1).add ((memLp_id_gaussianReal 1).integrable le_rfl).abs
  have hG : Integrable (fun x => ∑ i, |((augment ∘ score) x).ofLp i|) Q := by
    simp_rw [hsum]
    exact (hint1 0).add_measure (by rw [model_eq]; exact hint1 _)
  set a := 2 * ∫ x, ∑ i, |((augment ∘ score) x).ofLp i| ∂Q
  have ha : 0 ≤ a := mul_nonneg zero_le_two
    (integral_nonneg fun x => Finset.sum_nonneg fun i _ => abs_nonneg _)
  set K := 3 + 2 * Real.log (a + 2)
  refine setting.sieveEntropy_of_bracketingNumber_le (s := fun _ => 2) (a := fun _ => a)
    (fun _ => ha) (Eventually.of_forall fun n η hη => ?_) (C := Real.sqrt K + 2) ?_
  · have h := bracketingNumber_logitCube_le Q hXf hG zero_le_one hη
    rwa [mul_one] at h
  · filter_upwards [eventually_ge_atTop 1,
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1]
      with n hn hL
    have hn3 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    set L := Real.log n
    set δ := logitRate n
    replace hL : 1 ≤ L := hL
    have hδsq : δ ^ 2 = L / n := Real.sq_sqrt (div_nonneg (by linarith) (by linarith))
    have hδ0 : 0 ≤ δ := Real.sqrt_nonneg _
    have hla : 0 ≤ Real.log (a + 2) := Real.log_nonneg (by linarith)
    have h1 : a / δ ^ 2 + 2 ≤ (a + 2) * n := by
      have h := div_le_self (mul_nonneg ha (by linarith : (0 : ℝ) ≤ n)) hL
      have hexp : (a + 2) * n = a * n + 2 * n := by ring
      rw [hδsq, div_div_eq_mul_div, hexp]
      linarith
    have h2 : Real.log (a / δ ^ 2 + 2) ≤ Real.log (a + 2) + L := by
      have hpos : 0 < a / δ ^ 2 + 2 := by positivity
      rw [← Real.log_mul (by linarith) (by linarith)]
      exact Real.log_le_log hpos h1
    have h3 : 1 + 2 * Real.log (a / δ ^ 2 + 2) ≤ K * L := by
      have h := mul_le_mul_of_nonneg_left hL hla
      have hK : K * L = 3 * L + 2 * (Real.log (a + 2) * L) := by ring
      rw [hK]
      linarith
    have h4 : Real.sqrt (1 + 2 * Real.log (a / δ ^ 2 + 2)) ≤ Real.sqrt K * Real.sqrt L := by
      rw [← Real.sqrt_mul (by linarith)]
      exact Real.sqrt_le_sqrt h3
    have h5 : Real.sqrt (2 * 2) ≤ 2 * Real.sqrt L := by
      rw [Real.sqrt_mul_self zero_le_two]
      have := Real.one_le_sqrt.2 hL
      linarith
    have h6 : δ * Real.sqrt L = δ ^ 2 * Real.sqrt n := by
      have hn0 : (0 : ℝ) < n := by linarith
      have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 hn0
      have hδ : δ = Real.sqrt L / Real.sqrt n := Real.sqrt_div' _ hn0.le
      have hL0 : 0 ≤ L := by linarith
      rw [hδ]
      field_simp
    calc entropyMajorant ((fun _ => 2 : ℕ → ℕ) n : ℝ) a δ
        = δ * (Real.sqrt (1 + 2 * Real.log (a / δ ^ 2 + 2)) + Real.sqrt (2 * 2)) := by
          simp [entropyMajorant]
      _ ≤ δ * (Real.sqrt K * Real.sqrt L + 2 * Real.sqrt L) := by gcongr
      _ = (Real.sqrt K + 2) * (δ * Real.sqrt L) := by ring
      _ = (Real.sqrt K + 2) * δ ^ 2 * Real.sqrt n := by rw [h6]; ring

/-- **Theorem S.1 for the logit sieve in the Gaussian location model.** By E3, E4, and E5, the
sample maximizer `D̂_θ` over `logitSieve` converges to the oracle at the rate
`δ_n = √(log n / n)`: `d_θ(D̂_θ, D_θ) / δ_n = O*_P(1)`. The claim is for each `θ`, with no
uniformity in `θ`. The factor `√log n` comes from the entropy majorant `J̄`, through the
polynomial count `(⌈a/η²⌉₊ + 1)^p` of L1 brackets, not from the model, which is parametric.
Removing it needs Hellinger-Lipschitz brackets and a count local to the `δ`-ball (as in
`GaussianRate`), which `sieveEntropy_of_bracketingNumber_le` cannot express; it is not claimed to be
sharp. -/
theorem logitSieve_discriminator_rate (θ : Param) :
    BoundedOuterProb (fun _ => setting.μ) fun n ω =>
      Real.sqrt (discDistSq (setting.P₀ + setting.model θ) (logitHat n ω θ)
        (setting.oracle θ)).toReal / logitRate n := by
  have h𝒟 : ∀ n : ℕ, ∀ D ∈ (fun _ => logitSieve) n, IsDisc D := by
    rintro n _ ⟨w, -, rfl⟩
    exact isDisc_logitDisc measurable_augment_score _
  have hS2 : BoundedOuterProb (fun _ => setting.μ) fun n ω =>
      max 0 ((setting.sampleCrit n θ (disc θ) ω - setting.sampleCrit n θ (logitHat n ω θ) ω) /
        logitRate n ^ 2) := by
    intro ε _
    refine ⟨0, Eventually.of_forall fun n => ?_⟩
    have hempty : {ω | (0 : ℝ) < |max 0 ((setting.sampleCrit n θ (disc θ) ω -
        setting.sampleCrit n θ (logitHat n ω θ) ω) / logitRate n ^ 2)|} = ∅ := by
      ext ω
      have hle := sampleCrit_le_logitHat n ω θ (disc_mem_logitSieve θ)
      have h0 : max 0 ((setting.sampleCrit n θ (disc θ) ω -
          setting.sampleCrit n θ (logitHat n ω θ) ω) / logitRate n ^ 2) = 0 :=
        max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _))
      simp only [Set.mem_ofPred_eq, h0, abs_zero, lt_irrefl, Set.mem_empty_iff_false]
    rw [hempty, measure_empty]
    exact bot_le
  exact setting.discriminator_rate growingSynthetic θ (isDisc_disc θ).1
    (fun x => ⟨((isDisc_disc θ).2 x).1.le, ((isDisc_disc θ).2 x).2.le⟩) (disc_ae_eq θ) h𝒟
    (Dhat := fun n ω => logitHat n ω θ) (fun n ω => logitHat_mem n ω θ)
    ((eventually_ge_atTop 2).mono fun _ hn => logitRate_pos hn) (sieveEntropy_logitSieve θ) hS2

end Adversarial.GaussianLocation
