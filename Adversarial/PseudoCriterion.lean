/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/

import Adversarial.TailBernstein
import Adversarial.LogRatio
import Adversarial.Setting
import EmpiricalProcess.Statistics.MaximumLikelihood.HellingerBounds
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# The pseudo-criterion and Lemma S.5 (first part)

Online Appendix, proof of Theorem S.1 and Lemma S.5. With `q` a version of the oracle
discriminator `D_θ` (values in `[0, 1]`, equal to `D_θ` `(P₀ + P_θ)`-a.e.), the paper's pseudo
log ratio is `m^D_q = log((D + q)/(2q))` (`mixLogRatio`), and the pseudo-criterion is
`M̃_θ(D) = P₀ m^D_q + P_θ m^{1−D}_{1−q}` (`pseudoPopCrit`), with sample version
`𝕄̃_θ(D) = ℙ₀ m^D_q + ℙ_θ m^{1−D}_{1−q}` (`Setting.pseudoSampleCrit`).

* Link lemmas between `hellingerFunSq` and `discHellSq`, and a.e. congruence and
  finiteness of `discHellSq`, `discDistSq`.
* `pseudoPopCrit_le_neg_discDistSq`: `M̃_θ(D) ≤ −d_θ(D, D_θ)²/16` (Lemma S.5, first inequality;
  the constant `16` of E5 replaces `(1 + √2)²`). Pointwise, with `D' = (D + q)/2`,
  `q log(D'/q) ≤ −(√D' − √q)² + (D' − q)` and the same for `1 − D'`, `1 − q`; the `(D' − q)`
  terms cancel. Then E5 (lower) bounds `h_θ(D, q)²` by `16 h_θ(D', q)²`.
* `bernsteinFunSq_mixLogRatio_le` and its `1 − D` counterpart: `m ≥ −log 2`, so
  `‖m‖²_{P₀,B} ≤ 8 P₀ (e^{m/2} − 1)² = 8 h_θ(D', q)² ≤ 4 h_θ(D, q)²` by E5 (upper).
* `Setting.half_sub_le_pseudoSampleCrit`: `(𝕄_θ(D) − 𝕄_θ(q))/2 ≤ 𝕄̃_θ(D)`, termwise from
  `(log d − log q)/2 ≤ log((d + q)/(2q))` (AM–GM).
-/

universe u v

namespace Adversarial

open MeasureTheory
open scoped ENNReal NNReal
open EmpiricalProcess (bernsteinKernel bernsteinFunSq)
open EmpiricalProcess.MaximumLikelihood (hellingerFunSq mixDensity)

variable {𝒳 : Type v} [MeasurableSpace 𝒳] {Q : Measure 𝒳} {D₁ D₂ q D : 𝒳 → ℝ}

/-! ### Link lemmas -/

/-- `hellingerFunSq` of the nonnegative parts is `discHellSq`. -/
theorem hellingerFunSq_eq_discHellSq (Q : Measure 𝒳) (h₁ : ∀ x, 0 ≤ D₁ x) (h₂ : ∀ x, 0 ≤ D₂ x) :
    hellingerFunSq Q (fun x => (D₁ x).toNNReal) (fun x => (D₂ x).toNNReal) =
      discHellSq Q D₁ D₂ := by
  simp only [hellingerFunSq, discHellSq]
  refine lintegral_congr fun x => ?_
  rw [Real.coe_toNNReal _ (h₁ x), Real.coe_toNNReal _ (h₂ x)]

/-- `h_θ(D, ·)²` depends on its second argument only up to `Q`-null sets. -/
theorem discHellSq_congr_ae (h₁ : D₁ =ᵐ[Q] D₂) (D : 𝒳 → ℝ) :
    discHellSq Q D D₁ = discHellSq Q D D₂ := by
  unfold discHellSq
  exact lintegral_congr_ae (h₁.mono fun x hx => by simp only [hx])

/-- `d_θ(D, ·)²` depends on its second argument only up to `Q`-null sets. -/
theorem discDistSq_congr_ae (h₁ : D₁ =ᵐ[Q] D₂) (D : 𝒳 → ℝ) :
    discDistSq Q D D₁ = discDistSq Q D D₂ := by
  have h₁' : (fun x => 1 - D₁ x) =ᵐ[Q] fun x => 1 - D₂ x := h₁.mono fun x hx => by simp only [hx]
  rw [discDistSq, discDistSq, discHellSq_congr_ae h₁, discHellSq_congr_ae h₁']

/-- `(√a − √b)² ≤ 1` for `a, b ∈ [0, 1]`. -/
private theorem sq_sqrt_sub_sqrt_le_one {a b : ℝ} (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1) :
    (Real.sqrt a - Real.sqrt b) ^ 2 ≤ 1 := by
  have hs1 : Real.sqrt a ≤ 1 := (Real.sqrt_le_sqrt ha.2).trans_eq Real.sqrt_one
  have ht1 : Real.sqrt b ≤ 1 := (Real.sqrt_le_sqrt hb.2).trans_eq Real.sqrt_one
  have hs0 := Real.sqrt_nonneg a
  have ht0 := Real.sqrt_nonneg b
  nlinarith [mul_nonneg hs0 ht0, mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 ht1),
    mul_nonneg hs0 (sub_nonneg.2 hs1), mul_nonneg ht0 (sub_nonneg.2 ht1)]

/-- `h_θ(D₁, D₂)²` is finite for `[0, 1]`-valued `D₁`, `D₂` and a finite `Q`. -/
theorem discHellSq_ne_top [IsFiniteMeasure Q] (h₁ : ∀ x, D₁ x ∈ Set.Icc 0 1)
    (h₂ : ∀ x, D₂ x ∈ Set.Icc 0 1) : discHellSq Q D₁ D₂ ≠ ⊤ := by
  refine ne_top_of_le_ne_top (measure_ne_top Q Set.univ) ?_
  calc discHellSq Q D₁ D₂ ≤ ∫⁻ _, 1 ∂Q :=
        lintegral_mono fun x => ENNReal.ofReal_le_one.2 (sq_sqrt_sub_sqrt_le_one (h₁ x) (h₂ x))
    _ = Q Set.univ := lintegral_one

/-- `1 − t ∈ [0, 1]` for `t ∈ [0, 1]`. -/
private theorem one_sub_mem_Icc {t : ℝ} (h : t ∈ Set.Icc (0 : ℝ) 1) : 1 - t ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨by linarith [h.2], by linarith [h.1]⟩

/-- `d_θ(D₁, D₂)²` is finite for `[0, 1]`-valued `D₁`, `D₂` and a finite `Q`. -/
theorem discDistSq_ne_top [IsFiniteMeasure Q] (h₁ : ∀ x, D₁ x ∈ Set.Icc 0 1)
    (h₂ : ∀ x, D₂ x ∈ Set.Icc 0 1) : discDistSq Q D₁ D₂ ≠ ⊤ :=
  ENNReal.add_ne_top.2 ⟨discHellSq_ne_top h₁ h₂,
    discHellSq_ne_top (fun x => one_sub_mem_Icc (h₁ x)) (fun x => one_sub_mem_Icc (h₂ x))⟩

/-! ### The pseudo log ratio and the pseudo-criterion -/

/-- `m^D_q = log((D + q)/(2q))` (PDF p. 51). -/
noncomputable def mixLogRatio (D q : 𝒳 → ℝ) (x : 𝒳) : ℝ := Real.log ((D x + q x) / (2 * q x))

/-- The pseudo-criterion `M̃_θ(D) = P₀ m^D_{D_θ} + P_θ m^{1−D}_{1−D_θ}`, with `q` for `D_θ`. -/
noncomputable def pseudoPopCrit (P₀ P : Measure 𝒳) (q D : 𝒳 → ℝ) : ℝ :=
  ∫ x, mixLogRatio D q x ∂P₀ + ∫ x, mixLogRatio (fun y => 1 - D y) (fun y => 1 - q y) x ∂P

omit [MeasurableSpace 𝒳] in
/-- `m^q_q = 0` everywhere: `(q + q)/(2q) = 1`, or `0/0 = 0` and `log 0 = 0`. -/
private theorem mixLogRatio_self (q : 𝒳 → ℝ) (x : 𝒳) : mixLogRatio q q x = 0 := by
  rw [mixLogRatio, ← two_mul]
  rcases eq_or_ne (2 * q x) 0 with h | h
  · rw [h, div_zero, Real.log_zero]
  · rw [div_self h, Real.log_one]

/-- `m^D_q` is measurable for measurable `D` and `q`. -/
theorem measurable_mixLogRatio (hD : Measurable D) (hq : Measurable q) :
    Measurable (mixLogRatio D q) :=
  show Measurable fun x => Real.log ((D x + q x) / (2 * q x)) from
    ((hD.add hq).div (measurable_const.mul hq)).log

/-- `M̃_θ(D_θ) = 0`. -/
theorem pseudoPopCrit_self (P₀ P : Measure 𝒳) (q : 𝒳 → ℝ) : pseudoPopCrit P₀ P q q = 0 := by
  simp [pseudoPopCrit, mixLogRatio_self]

/-! ### Scalar inequalities -/

/-- With `a = (f + p)/2`: `p log(a/p) ≤ −(√a − √p)² + (a − p)`. -/
private theorem mul_log_mix_le {f p : ℝ} (hf : 0 < f) (hp : 0 ≤ p) :
    p * Real.log ((f + p) / (2 * p)) ≤
      -(Real.sqrt ((f + p) / 2) - Real.sqrt p) ^ 2 + ((f + p) / 2 - p) := by
  rcases hp.eq_or_lt with rfl | hp
  · simp only [zero_mul, add_zero, Real.sqrt_zero, sub_zero]
    rw [Real.sq_sqrt (by positivity)]
    linarith
  have ha : 0 < (f + p) / 2 := by positivity
  rw [← div_div, Real.log_div ha.ne' hp.ne']
  have key := mul_neg_log_add_sq_le hp.le ha
  linarith

/-- `|p log((f + p)/(2p))| ≤ 1` for `f ∈ (0, 1]`, `p ∈ [0, 1]`. -/
private theorem abs_mul_log_mix_le {f p : ℝ} (hf : 0 < f) (hf1 : f ≤ 1) (hp : 0 ≤ p)
    (hp1 : p ≤ 1) : |p * Real.log ((f + p) / (2 * p))| ≤ 1 := by
  rcases hp.eq_or_lt with rfl | hp
  · simp
  have hr0 : 0 < (f + p) / (2 * p) := by positivity
  have hr : (2 : ℝ)⁻¹ ≤ (f + p) / (2 * p) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hlo : -1 ≤ Real.log ((f + p) / (2 * p)) := by
    have h1 := Real.log_le_log (by norm_num) hr
    have h2 := Real.log_le_sub_one_of_pos (two_pos : (0 : ℝ) < 2)
    rw [Real.log_inv] at h1
    linarith
  have hhi := Real.log_le_sub_one_of_pos hr0
  have hpr : p * ((f + p) / (2 * p)) = (f + p) / 2 := by
    field_simp
  rw [abs_le]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hlo hp.le]
  · nlinarith [mul_le_mul_of_nonneg_left hhi hp.le]

/-- AM–GM in log form: `(log d − log p)/2 ≤ log((d + p)/(2p))` for `d ∈ (0, 1]`, `p ≥ 0` (at
`p = 0` the right side is `log 0 = 0` and the left side is `log d / 2 ≤ 0`). -/
private theorem half_log_sub_le {d p : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) (hp : 0 ≤ p) :
    (Real.log d - Real.log p) / 2 ≤ Real.log ((d + p) / (2 * p)) := by
  rcases hp.eq_or_lt with rfl | hp
  · simp only [Real.log_zero, mul_zero, div_zero, sub_zero]
    linarith [Real.log_nonpos hd.le hd1]
  have h : d / p ≤ ((d + p) / (2 * p)) ^ 2 := by
    rw [div_pow, div_le_div_iff₀ hp (by positivity)]
    nlinarith [mul_nonneg hp.le (sq_nonneg (d - p))]
  have h' := Real.log_le_log (div_pos hd hp) h
  rw [Real.log_div hd.ne' hp.ne', Real.log_pow] at h'
  push_cast at h'
  linarith

/-- `bernsteinKernel 1 t ≤ 8 (e^{t/2} − 1)²` for `t ≥ −log 2`. -/
private theorem bernsteinKernel_le_of_neg_log_two_le {t : ℝ} (ht : -Real.log 2 ≤ t) :
    bernsteinKernel 1 t ≤ 8 * (Real.exp (t / 2) - 1) ^ 2 := by
  have h := bernsteinKernel_one_le t
  rcases le_or_gt 0 t with h0 | h0
  · rw [abs_of_nonneg h0] at h
    nlinarith [sq_nonneg (Real.exp (t / 2) - 1)]
  · rw [abs_of_neg h0] at h
    have hinv : Real.exp (-t / 2) = (Real.exp (t / 2))⁻¹ := by rw [neg_div, Real.exp_neg]
    have hy2 : 1 / 2 ≤ Real.exp (t / 2) ^ 2 := by
      rw [sq, ← Real.exp_add, add_halves]
      calc (1 : ℝ) / 2 = Real.exp (-Real.log 2) := by
            rw [Real.exp_neg, Real.exp_log two_pos, one_div]
        _ ≤ Real.exp t := Real.exp_le_exp.2 ht
    have hy : 0 < Real.exp (t / 2) := Real.exp_pos _
    rw [hinv] at h
    set y := Real.exp (t / 2)
    have hz : (y⁻¹ - 1) * y = 1 - y := by field_simp
    have e : (y - 1) ^ 2 = (y⁻¹ - 1) ^ 2 * y ^ 2 := by rw [← mul_pow, hz]; ring
    have hk : 0 ≤ (y⁻¹ - 1) ^ 2 * (2 * y ^ 2 - 1) := mul_nonneg (sq_nonneg _) (by linarith)
    rw [e]
    nlinarith [hk]

/-- Pointwise Bernstein bound: `p · bernsteinKernel 1 (log((f + p)/(2p))) ≤ 8 (√a − √p)²`, with
`a = (f + p)/2`. -/
private theorem mul_bernsteinKernel_mix_le {f p : ℝ} (hf : 0 ≤ f) (hp : 0 ≤ p) :
    p * bernsteinKernel 1 (Real.log ((f + p) / (2 * p))) ≤
      8 * (Real.sqrt ((f + p) / 2) - Real.sqrt p) ^ 2 := by
  rcases hp.eq_or_lt with rfl | hp
  · rw [zero_mul]
    positivity
  have ha : 0 ≤ (f + p) / 2 := by positivity
  have hr0 : 0 < (f + p) / 2 / p := by positivity
  have hr : (2 : ℝ)⁻¹ ≤ (f + p) / 2 / p := by
    rw [le_div_iff₀ hp]
    linarith
  have hlog : -Real.log 2 ≤ Real.log ((f + p) / 2 / p) := by
    have := Real.log_le_log (by norm_num) hr
    rwa [Real.log_inv] at this
  have hexp : Real.exp (Real.log ((f + p) / 2 / p) / 2) = Real.sqrt ((f + p) / 2 / p) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hr0]
    ring_nf
  rw [← div_div]
  calc p * bernsteinKernel 1 (Real.log ((f + p) / 2 / p))
      ≤ p * (8 * (Real.exp (Real.log ((f + p) / 2 / p) / 2) - 1) ^ 2) :=
        mul_le_mul_of_nonneg_left (bernsteinKernel_le_of_neg_log_two_le hlog) hp.le
    _ = 8 * (p * (Real.sqrt ((f + p) / 2 / p) - 1) ^ 2) := by
        rw [hexp]
        ring
    _ = 8 * (Real.sqrt ((f + p) / 2) - Real.sqrt p) ^ 2 := by
        rw [mul_sq_sqrt_div_sub_one ha hp]

/-! ### Densities -/

/-- Under `μ = p · Q` with `p ≥ 0`, `∫ g dμ = ∫ p g dQ`, with no integrability assumption. -/
private theorem integral_eq_integral_mul_density {μ Q : Measure 𝒳} {p : 𝒳 → ℝ}
    (hp : Measurable p) (hp0 : ∀ x, 0 ≤ p x)
    (e : Q.withDensity (fun x => ENNReal.ofReal (p x)) = μ) (g : 𝒳 → ℝ) :
    ∫ x, g x ∂μ = ∫ x, p x * g x ∂Q := by
  rw [← e]
  calc ∫ x, g x ∂Q.withDensity (fun x => ENNReal.ofReal (p x))
      = ∫ x, (p x).toNNReal • g x ∂Q := integral_withDensity_eq_integral_smul hp.real_toNNReal g
    _ = ∫ x, p x * g x ∂Q := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        simp only [NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ (hp0 x)]

/-- A measurable function bounded by `1` in absolute value is integrable under a finite measure. -/
private theorem integrable_of_abs_le_one {μ : Measure 𝒳} [IsFiniteMeasure μ] {g : 𝒳 → ℝ}
    (hg : AEStronglyMeasurable g μ) (h : ∀ x, |g x| ≤ 1) : Integrable g μ :=
  (integrable_const (1 : ℝ)).mono' hg
    (Filter.Eventually.of_forall fun x => (Real.norm_eq_abs _).trans_le (h x))

omit [MeasurableSpace 𝒳] in
/-- The mixture of the nonnegative parts is the nonnegative part of the mixture. -/
private theorem mixDensity_toNNReal {f p : 𝒳 → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hp0 : ∀ x, 0 ≤ p x) :
    mixDensity (fun x => (p x).toNNReal) (fun x => (f x).toNNReal) =
      fun x => ((f x + p x) / 2).toNNReal := by
  funext x
  apply NNReal.eq
  have h : 0 ≤ (f x + p x) / 2 := by linarith [hf0 x, hp0 x]
  simp only [mixDensity, NNReal.coe_div, NNReal.coe_add, Real.coe_toNNReal _ (hp0 x),
    Real.coe_toNNReal _ (hf0 x), Real.coe_toNNReal _ h, NNReal.coe_ofNat]
  ring

/-! ### Lemma S.5, first inequality -/

/-- **Lemma S.5**, first inequality, with the constant `16` of E5 in place of `(1 + √2)²`. -/
theorem pseudoPopCrit_le_neg_discDistSq
    {P₀ P : Measure 𝒳} [IsProbabilityMeasure P₀] [IsProbabilityMeasure P] (hqm : Measurable q)
    (hq : ∀ x, q x ∈ Set.Icc 0 1) (hqae : q =ᵐ[P₀ + P] oracleDisc P₀ P) (hD : IsDisc D) :
    pseudoPopCrit P₀ P q D ≤ -(discDistSq (P₀ + P) D q).toReal / 16 := by
  have hDm := hD.1
  have hp0 : ∀ x, 0 ≤ q x := fun x => (hq x).1
  have hp1 : ∀ x, 0 ≤ 1 - q x := fun x => sub_nonneg.2 (hq x).2
  have hf0 : ∀ x, 0 ≤ D x := fun x => (hD.2 x).1.le
  have hf1 : ∀ x, 0 ≤ 1 - D x := fun x => sub_nonneg.2 (hD.2 x).2.le
  have hq' : ∀ x, 1 - q x ∈ Set.Icc (0 : ℝ) 1 := fun x => one_sub_mem_Icc (hq x)
  have hD' : ∀ x, (D x + q x) / 2 ∈ Set.Icc (0 : ℝ) 1 := fun x =>
    ⟨by linarith [hf0 x, hp0 x], by linarith [(hD.2 x).2, (hq x).2]⟩
  have hD'' : ∀ x, (1 - D x + (1 - q x)) / 2 ∈ Set.Icc (0 : ℝ) 1 := fun x =>
    ⟨by linarith [hf1 x, hp1 x], by linarith [(hD.2 x).1, (hq x).1]⟩
  -- Integrals against `P₀` and `P` as integrals against `P₀ + P`.
  have i₀ := integral_eq_integral_mul_density hqm hp0 (withDensity_of_ae_eq_oracleDisc hqae)
    (mixLogRatio D q)
  have i₁ := integral_eq_integral_mul_density (p := fun x => 1 - q x) (measurable_const.sub hqm) hp1
    (withDensity_one_sub_of_ae_eq_oracleDisc hqae)
    (mixLogRatio (fun y => 1 - D y) (fun y => 1 - q y))
  have int₀ : Integrable (fun x => q x * mixLogRatio D q x) (P₀ + P) :=
    integrable_of_abs_le_one (hqm.mul (measurable_mixLogRatio hDm hqm)).aestronglyMeasurable
      fun x => abs_mul_log_mix_le (hD.2 x).1 (hD.2 x).2.le (hq x).1 (hq x).2
  have int₁ : Integrable (fun x => (1 - q x) *
      mixLogRatio (fun y => 1 - D y) (fun y => 1 - q y) x) (P₀ + P) :=
    integrable_of_abs_le_one ((measurable_const.sub hqm).mul (measurable_mixLogRatio
      (measurable_const.sub hDm) (measurable_const.sub hqm))).aestronglyMeasurable
      fun x => abs_mul_log_mix_le (sub_pos.2 (hD.2 x).2) (by linarith [(hD.2 x).1]) (hq' x).1
        (hq' x).2
  have hB₁ : Integrable (fun x => (Real.sqrt ((D x + q x) / 2) - Real.sqrt (q x)) ^ 2) (P₀ + P) :=
    integrable_of_abs_le_one
      ((((hDm.add hqm).div_const 2).sqrt.sub hqm.sqrt).pow_const 2).aestronglyMeasurable
      fun x => by
        rw [abs_of_nonneg (sq_nonneg _)]
        exact sq_sqrt_sub_sqrt_le_one (hD' x) (hq x)
  have hB₂ : Integrable (fun x =>
      (Real.sqrt ((1 - D x + (1 - q x)) / 2) - Real.sqrt (1 - q x)) ^ 2) (P₀ + P) :=
    integrable_of_abs_le_one
      (((((measurable_const.sub hDm).add (measurable_const.sub hqm)).div_const 2).sqrt.sub
        (measurable_const.sub hqm).sqrt).pow_const 2).aestronglyMeasurable
      fun x => by
        rw [abs_of_nonneg (sq_nonneg _)]
        exact sq_sqrt_sub_sqrt_le_one (hD'' x) (hq' x)
  -- Pointwise: the `(D' − q)` terms cancel.
  have hpt : ∀ x, q x * mixLogRatio D q x +
      (1 - q x) * mixLogRatio (fun y => 1 - D y) (fun y => 1 - q y) x ≤
      -((Real.sqrt ((D x + q x) / 2) - Real.sqrt (q x)) ^ 2 +
        (Real.sqrt ((1 - D x + (1 - q x)) / 2) - Real.sqrt (1 - q x)) ^ 2) := by
    intro x
    have a := mul_log_mix_le (hD.2 x).1 (hp0 x)
    have b := mul_log_mix_le (sub_pos.2 (hD.2 x).2) (hp1 x)
    simp only [mixLogRatio]
    linarith
  have hInt : pseudoPopCrit P₀ P q D ≤
      -(∫ x, (Real.sqrt ((D x + q x) / 2) - Real.sqrt (q x)) ^ 2 ∂(P₀ + P) +
        ∫ x, (Real.sqrt ((1 - D x + (1 - q x)) / 2) - Real.sqrt (1 - q x)) ^ 2 ∂(P₀ + P)) := by
    rw [pseudoPopCrit, i₀, i₁, ← integral_add int₀ int₁, ← integral_add hB₁ hB₂,
      ← integral_neg]
    exact integral_mono (int₀.add int₁) (hB₁.add hB₂).neg hpt
  have eB₁ : ∫ x, (Real.sqrt ((D x + q x) / 2) - Real.sqrt (q x)) ^ 2 ∂(P₀ + P) =
      (discHellSq (P₀ + P) (fun x => (D x + q x) / 2) q).toReal :=
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun x => sq_nonneg _)
      hB₁.aestronglyMeasurable
  have eB₂ : ∫ x, (Real.sqrt ((1 - D x + (1 - q x)) / 2) - Real.sqrt (1 - q x)) ^ 2 ∂(P₀ + P) =
      (discHellSq (P₀ + P) (fun x => (1 - D x + (1 - q x)) / 2) (fun x => 1 - q x)).toReal :=
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun x => sq_nonneg _)
      hB₂.aestronglyMeasurable
  -- E5 (lower) on both sides.
  have h5a := EmpiricalProcess.MaximumLikelihood.hellingerFunSq_le_sixteen_mix (P₀ + P)
    (fun x => (q x).toNNReal) (fun x => (D x).toNNReal)
  rw [mixDensity_toNNReal hf0 hp0, hellingerFunSq_eq_discHellSq _ hp0 hf0,
    hellingerFunSq_eq_discHellSq (D₂ := fun x => (D x + q x) / 2) _ hp0 fun x => (hD' x).1,
    discHellSq_comm _ q, discHellSq_comm _ q] at h5a
  have h5b := EmpiricalProcess.MaximumLikelihood.hellingerFunSq_le_sixteen_mix (P₀ + P)
    (fun x => (1 - q x).toNNReal) (fun x => (1 - D x).toNNReal)
  rw [mixDensity_toNNReal (f := fun x => 1 - D x) (p := fun x => 1 - q x) hf1 hp1,
    hellingerFunSq_eq_discHellSq (D₁ := fun x => 1 - q x) (D₂ := fun x => 1 - D x) _ hp1 hf1,
    hellingerFunSq_eq_discHellSq (D₁ := fun x => 1 - q x)
      (D₂ := fun x => (1 - D x + (1 - q x)) / 2) _ hp1 fun x => (hD'' x).1,
    discHellSq_comm _ (fun x => 1 - q x), discHellSq_comm _ (fun x => 1 - q x)] at h5b
  have hH₁ := discHellSq_ne_top (Q := P₀ + P) hD' hq
  have hH₂ := discHellSq_ne_top (Q := P₀ + P) hD'' hq'
  have hsum : discDistSq (P₀ + P) D q ≤ 16 *
      (discHellSq (P₀ + P) (fun x => (D x + q x) / 2) q +
        discHellSq (P₀ + P) (fun x => (1 - D x + (1 - q x)) / 2) (fun x => 1 - q x)) := by
    rw [discDistSq, mul_add]
    exact add_le_add h5a h5b
  have ht := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.add_ne_top.2 ⟨hH₁, hH₂⟩)) hsum
  rw [ENNReal.toReal_mul, ENNReal.toReal_add hH₁ hH₂, ENNReal.toReal_ofNat] at ht
  rw [eB₁, eB₂] at hInt
  linarith

/-! ### Bernstein bounds of the pseudo log ratio -/

/-- Generic form: under `μ = p · Q` with `p ≥ 0` and `f ≥ 0`,
`‖m^f_p‖²_{μ,B} ≤ 8 h(a, p)² ≤ 4 h(f, p)²`, `a = (f + p)/2`. -/
private theorem bernsteinFunSq_mixLogRatio_le_generic
    {μ Q : Measure 𝒳} {f p : 𝒳 → ℝ} (hp : Measurable p) (hp0 : ∀ x, 0 ≤ p x)
    (hf0 : ∀ x, 0 ≤ f x) (e : Q.withDensity (fun x => ENNReal.ofReal (p x)) = μ) :
    bernsteinFunSq μ (mixLogRatio f p) ≤ 4 * discHellSq Q f p := by
  have ha0 : ∀ x, 0 ≤ (f x + p x) / 2 := fun x => by linarith [hf0 x, hp0 x]
  have h5 := EmpiricalProcess.MaximumLikelihood.hellingerFunSq_mix_le Q (fun x => (p x).toNNReal)
    (fun x => (f x).toNNReal)
  rw [mixDensity_toNNReal hf0 hp0,
    hellingerFunSq_eq_discHellSq (D₂ := fun x => (f x + p x) / 2) _ hp0 ha0,
    hellingerFunSq_eq_discHellSq _ hp0 hf0, discHellSq_comm _ p, discHellSq_comm _ p] at h5
  calc bernsteinFunSq μ (mixLogRatio f p)
      = ∫⁻ x, ENNReal.ofReal (p x) *
          ENNReal.ofReal (bernsteinKernel 1 (mixLogRatio f p x)) ∂Q := by
        rw [bernsteinFunSq, ← e, lintegral_withDensity_eq_lintegral_mul_non_measurable _
          hp.ennreal_ofReal (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
        rfl
    _ ≤ ∫⁻ x, 8 * ENNReal.ofReal ((Real.sqrt ((f x + p x) / 2) - Real.sqrt (p x)) ^ 2) ∂Q := by
        refine lintegral_mono fun x => ?_
        rw [← ENNReal.ofReal_mul (hp0 x), ← ENNReal.ofReal_ofNat 8,
          ← ENNReal.ofReal_mul (by norm_num)]
        exact ENNReal.ofReal_le_ofReal (mul_bernsteinKernel_mix_le (hf0 x) (hp0 x))
    _ = 8 * discHellSq Q (fun x => (f x + p x) / 2) p := by
        rw [lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
        rfl
    _ ≤ 8 * (2⁻¹ * discHellSq Q f p) := by gcongr
    _ = 4 * discHellSq Q f p := by
        rw [← mul_assoc, show (8 : ℝ≥0∞) = 4 * 2 by norm_num, mul_assoc (4 : ℝ≥0∞),
          ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, mul_one]

-- `hDm` is kept in the statement; the proof needs no measurability of `D`.
set_option linter.unusedVariables false in
/-- `‖m^D_{D_θ}‖²_{P₀,B} ≤ 4 h_θ(D, D_θ)²` (proof of Lemma S.5). -/
theorem bernsteinFunSq_mixLogRatio_le
    {P₀ P : Measure 𝒳} [IsFiniteMeasure P₀] [IsFiniteMeasure P] (hqm : Measurable q)
    (hq : ∀ x, q x ∈ Set.Icc 0 1) (hqae : q =ᵐ[P₀ + P] oracleDisc P₀ P) (hDm : Measurable D)
    (hD0 : ∀ x, 0 ≤ D x) :
    bernsteinFunSq P₀ (mixLogRatio D q) ≤ 4 * discHellSq (P₀ + P) D q :=
  bernsteinFunSq_mixLogRatio_le_generic hqm (fun x => (hq x).1) hD0
    (withDensity_of_ae_eq_oracleDisc hqae)

-- `hDm` is kept in the statement; the proof needs no measurability of `D`.
set_option linter.unusedVariables false in
/-- `‖m^{1−D}_{1−D_θ}‖²_{P_θ,B} ≤ 4 h_θ(1 − D, 1 − D_θ)²`. -/
theorem bernsteinFunSq_mixLogRatio_one_sub_le
    {P₀ P : Measure 𝒳} [IsFiniteMeasure P₀] [IsFiniteMeasure P] (hqm : Measurable q)
    (hq : ∀ x, q x ∈ Set.Icc 0 1) (hqae : q =ᵐ[P₀ + P] oracleDisc P₀ P) (hDm : Measurable D)
    (hD1 : ∀ x, D x ≤ 1) :
    bernsteinFunSq P (mixLogRatio (fun y => 1 - D y) (fun y => 1 - q y)) ≤
      4 * discHellSq (P₀ + P) (fun y => 1 - D y) (fun y => 1 - q y) :=
  bernsteinFunSq_mixLogRatio_le_generic (measurable_const.sub hqm)
    (fun x => sub_nonneg.2 (hq x).2) (fun x => sub_nonneg.2 (hD1 x))
    (withDensity_one_sub_of_ae_eq_oracleDisc hqae)

/-! ### The sample pseudo-criterion -/

namespace Setting

variable {Ω : Type u} {𝒵 Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒵]
  (S : Setting Ω 𝒳 𝒵 Θ)

/-- The sample pseudo-criterion `𝕄̃_θ(D) = ℙ₀ m^D_{D_θ} + ℙ_θ m^{1−D}_{1−D_θ}`. -/
noncomputable def pseudoSampleCrit (n : ℕ) (θ : Θ) (q D : 𝒳 → ℝ) (ω : Ω) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, mixLogRatio D q (S.X i ω) +
    (S.m n : ℝ)⁻¹ * ∑ j : Fin (S.m n),
      mixLogRatio (fun y => 1 - D y) (fun y => 1 - q y) (S.T θ (S.Z j ω))

/-- `𝕄̃_θ(D_θ) = 0`. -/
theorem pseudoSampleCrit_self (n : ℕ) (θ : Θ) (q : 𝒳 → ℝ) (ω : Ω) :
    S.pseudoSampleCrit n θ q q ω = 0 := by
  simp [pseudoSampleCrit, mixLogRatio_self]

/-- Concavity of the logarithm (proof of Theorem S.1): `𝕄̃_θ(D) ≥ (𝕄_θ(D) − 𝕄_θ(D_θ))/2`, for
every `ω`. -/
theorem half_sub_le_pseudoSampleCrit (n : ℕ) (θ : Θ) (hq : ∀ x, q x ∈ Set.Icc 0 1)
    (hD : IsDisc D) (ω : Ω) :
    (S.sampleCrit n θ D ω - S.sampleCrit n θ q ω) / 2 ≤ S.pseudoSampleCrit n θ q D ω := by
  have s₁ : ∑ i : Fin n, (Real.log (D (S.X i ω)) - Real.log (q (S.X i ω))) / 2 ≤
      ∑ i : Fin n, mixLogRatio D q (S.X i ω) :=
    Finset.sum_le_sum fun i _ => half_log_sub_le (hD.2 _).1 (hD.2 _).2.le (hq _).1
  have s₂ : ∑ j : Fin (S.m n), (Real.log (1 - D (S.T θ (S.Z j ω))) -
        Real.log (1 - q (S.T θ (S.Z j ω)))) / 2 ≤
      ∑ j : Fin (S.m n),
        mixLogRatio (fun y => 1 - D y) (fun y => 1 - q y) (S.T θ (S.Z j ω)) :=
    Finset.sum_le_sum fun j _ => half_log_sub_le (sub_pos.2 (hD.2 _).2)
      (by linarith [(hD.2 (S.T θ (S.Z j ω))).1]) (sub_nonneg.2 (hq _).2)
  rw [← Finset.sum_div, Finset.sum_sub_distrib] at s₁ s₂
  have k₁ := mul_le_mul_of_nonneg_left s₁ (by positivity : (0 : ℝ) ≤ (n : ℝ)⁻¹)
  have k₂ := mul_le_mul_of_nonneg_left s₂ (by positivity : (0 : ℝ) ≤ (S.m n : ℝ)⁻¹)
  simp only [sampleCrit, empCrit, pseudoSampleCrit]
  linarith

end Setting

end Adversarial
