/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/

import Adversarial.Examples.GaussianConsistency
import Adversarial.GeneratorRate

/-!
# Theorem 2 in the Gaussian location model

Theorem 2 (`Setting.generator_rate`) applied to `GaussianLocation.setting` with the oracle version
`D = disc`, the infeasible sieve `D̂ = D`, and the exact minimizer `θ̂_n` of
`GaussianConsistency.lean`.

* `GaussianLocation.growingSynthetic`: Assumption 2, `n / m_n → 1`;
* `GaussianLocation.paramEntropy`: Assumption 1, `J̃_[](2δ) ≤ A δ` for both log ratio classes;
* `GaussianLocation.nearMinOrth`: Assumption 3, with `η_n = 1` and remainder `0`;
* `GaussianLocation.generator_rate`: `√n h(P_{θ̂_n}, P₀) = O*_P(1)`, by E2 and E4.

For Assumption 1, both log ratios at `θ₀ = 0` have the form
`y ↦ log Λ(0) − log Λ(θ²/2 + s θ y)` with `s = ∓1`. On `|θ| ≤ R ≤ 1` they lie below `R G` for
`G(y) = |y| + 2` and are `G`-Lipschitz in `θ`. Both index sets lie in `{|θ| < 3δ}`
(`abs_le_three_mul_hellDist`, `invertedHellDist_eq`), so `R = min(3δ, 1)` works. The explicit
Bernstein bracketing bound then gives `N_[](η) ≤ ⌈a/η²⌉₊ + 1` with `a ≤ 32 R² B ≤ 288 B δ²`, where
`B = ∫ G² e^{4G} dN(0, 1)`, and `entropyMajorant 1 (288 B δ²) (2δ) = A δ` with
`A = 2(√(1 + log(72 B + 2)) + √2)`, which does not depend on `δ`.
-/

namespace Adversarial.GaussianLocation

open MeasureTheory ProbabilityTheory Filter
open scoped Topology
open EmpiricalProcess (bracketingNumber BernsteinAdmissible bernsteinBracketSize
    bBracketingIntegral)
open EmpiricalProcess.MEstimators (BoundedOuterProb)

/-- **Assumption 2** in the model: `m_n = n`, so `n / m_n → 1`. -/
theorem growingSynthetic : GrowingSynthetic setting.m 1 := by
  refine ⟨zero_le_one, eventually_gt_atTop 0, ?_⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  change (1 : ℝ) = n / n
  rw [div_self (Nat.cast_pos.2 hn).ne']

/-! ### Assumption 1 -/

/-- `B = ∫ G² e^{4G} dN(0, 1)` for the envelope `G(x) = |x| + 2`. -/
private noncomputable def momB : ℝ :=
  ∫ x, (|x| + 2) ^ 2 * Real.exp (4 * (|x| + 2)) ∂gaussianReal 0 1

/-- The constant `A = 2(√(1 + log(72 B + 2)) + √2)` of Assumption 1 in the model. -/
private noncomputable def entA : ℝ :=
  2 * (Real.sqrt (1 + Real.log (72 * momB + 2)) + Real.sqrt 2)

/-- For `|s| ≤ 1` and `U ⊆ {|θ| < 3δ}`, the class
`{y ↦ log Λ(0) − log Λ(θ²/2 + s θ y) : θ ∈ U}` has `J̃_[](2δ) ≤ A δ` in the Bernstein norm of
`N(0, 1)`. -/
private theorem bBracketingIntegral_le {s : ℝ} (hs : |s| ≤ 1) {δ : ℝ} (hδ : 0 < δ)
    {U : Set Param} (hU : ∀ θ ∈ U, |(θ : ℝ)| < 3 * δ) :
    bBracketingIntegral (gaussianReal 0 1) (2 * δ)
      ((fun (θ : Param) y => Real.log (Real.sigmoid 0) -
        Real.log (Real.sigmoid ((θ : ℝ) ^ 2 / 2 + s * θ * y))) '' U) ≤
      ENNReal.ofReal (entA * δ) := by
  set R := min (3 * δ) 1
  have hR0 : 0 ≤ R := le_min (by linarith) zero_le_one
  have hR1 : R ≤ 1 := min_le_right _ _
  have hR3 : R ≤ 3 * δ := min_le_left _ _
  have hGm : Measurable fun y : ℝ => |y| + 2 := (continuous_abs.add continuous_const).measurable
  have hG : ∀ y : ℝ, 0 ≤ |y| + 2 := fun y => by positivity
  -- the class, indexed by `E = ℝ¹` through `θ ↦ single 0 θ`
  let F : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ := fun h y =>
    Real.log (Real.sigmoid 0) - Real.log (Real.sigmoid (h 0 ^ 2 / 2 + s * h 0 * y))
  let K : Set (EuclideanSpace ℝ (Fin 1)) :=
    (fun θ : Param => EuclideanSpace.single 0 (θ : ℝ)) '' U
  have hθR : ∀ θ ∈ U, |(θ : ℝ)| ≤ R := fun θ hθ => le_min (hU θ hθ).le (abs_le.2 θ.2)
  have hK0 : ∀ h ∈ K, |h 0| ≤ R := by
    rintro _ ⟨θ, hθ, rfl⟩
    simpa using hθR θ hθ
  have hK1 : ∀ h ∈ K, |h 0| ≤ 1 := fun h hh => (hK0 h hh).trans hR1
  have hK : K ⊆ Metric.closedBall 0 R := by
    rintro _ ⟨θ, hθ, rfl⟩
    simpa using hθR θ hθ
  have himg : (fun (θ : Param) y => Real.log (Real.sigmoid 0) -
      Real.log (Real.sigmoid ((θ : ℝ) ^ 2 / 2 + s * θ * y))) '' U = F '' K := by
    rw [Set.image_image]
    rfl
  have hFm : ∀ h, Measurable (F h) := fun h => measurable_const.sub
    (by fun_prop : Continuous fun y => Real.sigmoid (h 0 ^ 2 / 2 + s * h 0 * y)).measurable.log
  have hbd : ∀ h ∈ K, ∀ y, |F h y| ≤ R * (|y| + 2) := fun h hh y => by
    have h1 := abs_log_sigmoid_quad_sub_le hs (t := 0) (by simp) (hK1 h hh) y
    rw [show (0 : ℝ) ^ 2 / 2 + s * 0 * y = 0 by ring, zero_sub, abs_neg] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (hK0 h hh) (hG y))
  have hlip : ∀ h ∈ K, ∀ h' ∈ K, ∀ y, |F h y - F h' y| ≤ ‖h - h'‖ * (|y| + 2) :=
    fun h hh h' hh' y => by
      have e : F h y - F h' y = Real.log (Real.sigmoid (h' 0 ^ 2 / 2 + s * h' 0 * y)) -
          Real.log (Real.sigmoid (h 0 ^ 2 / 2 + s * h 0 * y)) := by
        simp only [F]
        ring
      rw [e]
      refine (abs_log_sigmoid_quad_sub_le hs (hK1 h' hh') (hK1 h hh) y).trans
        (mul_le_mul_of_nonneg_right ?_ (hG y))
      have := PiLp.norm_apply_le (h - h') 0
      rwa [PiLp.sub_apply, Real.norm_eq_abs, abs_sub_comm] at this
  have hN := bracketingNumber_le_of_lipschitz_envelope (k := 1) (gaussianReal 0 1)
    hR0 hK hGm hG integrable_exp_mul_abs_add_two F hFm hbd hlip
  -- `a ≤ 32 R² B ≤ 288 B δ²`
  have hBi : Integrable (fun x : ℝ => (|x| + 2) ^ 2 * Real.exp (4 * (|x| + 2)))
      (gaussianReal 0 1) :=
    integrable_sq_mul_exp (G := fun x : ℝ => |x| + 2) hGm hG integrable_exp_mul_abs_add_two 4
  have hB0 : 0 ≤ momB := integral_nonneg fun x => by have := hG x; positivity
  set I := ∫ x, (|x| + 2) ^ 2 * Real.exp (4 * Real.sqrt ((1 : ℕ) : ℝ) * R * (|x| + 2))
      ∂gaussianReal 0 1
  have hI0 : 0 ≤ I := integral_nonneg fun x => by have := hG x; positivity
  have hIB : I ≤ momB := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun x => by have := hG x; positivity)
      hBi (Eventually.of_forall fun x => ?_)
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (sq_nonneg _)
    rw [Nat.cast_one, Real.sqrt_one, mul_one]
    nlinarith [hG x]
  have hR2 : R ^ 2 ≤ 9 * δ ^ 2 := by nlinarith
  have ha : 32 * ((1 : ℕ) : ℝ) * R ^ 2 * I ≤ 288 * momB * δ ^ 2 := by
    rw [Nat.cast_one]
    nlinarith [mul_le_mul hR2 hIB hI0 (by positivity)]
  have hN' : ∀ η : ℝ, 0 < η → bracketingNumber
      (BernsteinAdmissible (gaussianReal 0 1))
      (bernsteinBracketSize (gaussianReal 0 1)) (ENNReal.ofReal η) (F '' K) ≤
      ((⌈288 * momB * δ ^ 2 / η ^ 2⌉₊ + 1) ^ 1 : ℕ) := fun η hη => by
    exact (hN η hη).trans (Nat.cast_le.2 (Nat.pow_le_pow_left (Nat.add_le_add_right
      (Nat.ceil_le_ceil (div_le_div_of_nonneg_right ha (sq_nonneg η))) 1) 1))
  rw [himg]
  refine (bracketingIntegral_le_entropyMajorant _ _ (by positivity) hN' (by positivity)).trans
    (le_of_eq (congrArg ENNReal.ofReal ?_))
  have e : 288 * momB * δ ^ 2 / (2 * δ) ^ 2 = 72 * momB := by
    field_simp
    ring
  simp only [entropyMajorant, e, Nat.cast_one, one_mul, mul_one, entA]
  ring

/-- **Assumption 1** in the model, with `A = 2(√(1 + log(72 B + 2)) + √2)` and
`B = ∫ (|x| + 2)² e^{4(|x| + 2)} dN(0, 1)`. -/
theorem paramEntropy : setting.ParamEntropy disc θ₀ := by
  refine ⟨entA, fun δ hδ => ⟨?_, ?_⟩⟩
  · have h : setting.paramClass disc θ₀ δ =
        (fun (θ : Param) y => Real.log (Real.sigmoid 0) -
          Real.log (Real.sigmoid ((θ : ℝ) ^ 2 / 2 + -1 * θ * y))) ''
          {θ | hellDist (setting.model θ) (setting.model θ₀) < δ} := by
      rw [Setting.paramClass]
      congr 1
      funext θ x
      change Real.log (Real.sigmoid ((0 : ℝ) ^ 2 / 2 - 0 * x)) -
        Real.log (Real.sigmoid ((θ : ℝ) ^ 2 / 2 - θ * x)) = _
      rw [show (0 : ℝ) ^ 2 / 2 - 0 * x = 0 by ring,
        show (θ : ℝ) ^ 2 / 2 - θ * x = (θ : ℝ) ^ 2 / 2 + -1 * θ * x by ring]
    rw [h]
    exact bBracketingIntegral_le (by norm_num) hδ fun θ hθ =>
      (abs_le_three_mul_hellDist θ).trans_lt (by
        have : hellDist (setting.model θ) (setting.model θ₀) < δ := hθ
        linarith)
  · have h : setting.paramClassZ disc θ₀ δ =
        (fun (θ : Param) y => Real.log (Real.sigmoid 0) -
          Real.log (Real.sigmoid ((θ : ℝ) ^ 2 / 2 + 1 * θ * y))) ''
          {θ | setting.invertedHellDist θ θ₀ < δ} := by
      rw [Setting.paramClassZ]
      congr 1
      funext θ z
      change Real.log (1 - Real.sigmoid ((0 : ℝ) ^ 2 / 2 - 0 * (z + 0))) -
        Real.log (1 - Real.sigmoid ((θ : ℝ) ^ 2 / 2 - θ * (z + θ))) = _
      rw [← Real.sigmoid_neg, ← Real.sigmoid_neg,
        show -((0 : ℝ) ^ 2 / 2 - 0 * (z + 0)) = 0 by ring,
        show -((θ : ℝ) ^ 2 / 2 - θ * (z + θ)) = (θ : ℝ) ^ 2 / 2 + 1 * θ * z by ring]
    rw [h]
    exact bBracketingIntegral_le (by norm_num) hδ fun θ hθ => by
      have h1 : setting.invertedHellDist θ θ₀ < δ := hθ
      rw [invertedHellDist_eq] at h1
      linarith [abs_le_three_mul_hellDist θ]

/-! ### Assumption 3 and Theorem 2 -/

/-- **Assumption 3** in the model, with `η_n = 1` and `R_n = 0`: `θ̂_n` minimizes the criterion
exactly, and `D̂ = D` makes the orthogonality term vanish. -/
theorem nearMinOrth : setting.NearMinOrth θ₀ disc (fun _ _ => disc) θhat := by
  refine ⟨fun _ => 1, ?_, fun _ _ => 0, fun ε hε => ?_, fun n ω θ _ => ⟨?_, ?_⟩⟩
  · simp only [one_mul]
    exact Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  · have h : ∀ n : ℕ, {ω : Ω | ε < |(n : ℝ) * 0|} = ∅ := fun n =>
      Set.eq_empty_of_forall_notMem fun ω hω => by
        have h1 : ε < |(n : ℝ) * 0| := hω
        rw [mul_zero, abs_zero] at h1
        linarith
    simp_rw [h, measure_empty]
    exact tendsto_const_nhds
  · rw [add_zero]
    exact sampleCrit_θhat_le n ω θ
  · rw [sub_self, neg_zero]

/-- **Theorem 2 in the Gaussian location model.** By E2 and E4, the exact minimizer `θ̂_n` of
`θ ↦ 𝕄_θ(D_θ)` converges at the parametric rate: `√n h(P_{θ̂_n}, P₀) = O*_P(1)`. -/
theorem generator_rate :
    BoundedOuterProb (fun _ => setting.μ) fun n ω =>
      Real.sqrt n * hellDist (setting.model (θhat n ω)) (setting.model θ₀) :=
  setting.generator_rate growingSynthetic θ₀ (D := disc) (Dhat := fun _ _ => disc)
    (fun θ => (isDisc_disc θ).1)
    (fun θ x => ⟨((isDisc_disc θ).2 x).1.le, ((isDisc_disc θ).2 x).2.le⟩) disc_ae_eq
    paramEntropy (C := 1) (fun θ => (invertedHellDist_eq θ).trans_le (one_mul _).symm.le)
    one_half_pos (setting.half_mul_hellDist_sq_le_popCrit_sub θ₀ model_θ₀) (fun _ _ => isDisc_disc)
    nearMinOrth

end Adversarial.GaussianLocation
