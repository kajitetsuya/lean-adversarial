/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/

import Adversarial.LocalExpansion
import Adversarial.IntegralTaylor

/-!
# The population expansion under smooth densities

With densities `p₀ = dP₀/dν` and `p_θ = dP_θ/dν` against a dominating measure `ν`:

* `Setting.oracle_ae_eq_div`: the oracle is `D_θ = p₀/(p₀ + p_θ)`, `(P₀ + P_θ)`-a.e.
* `Setting.oracleCrit_eq_integral`: `M_θ(D_θ) = ∫ φ(p₀, p_θ) dν` with
  `φ(a, b) = a log(a/(a+b)) + b log(b/(a+b))` (`crossEnt`), and the integrand is `ν`-integrable.

Suppose moreover that on a ball around `θ₀`, `p_θ ≥ 0` vanishes exactly where `p_{θ₀}` does, and
`θ ↦ p_θ(x)` is twice differentiable, with `∇²p_θ(x)` continuous at `θ₀`, `∇p_{θ₀} = p_{θ₀} ℓ̇`,
and `∇²p_{θ₀} = p_{θ₀}(ℓ̈ + ℓ̇ℓ̇')` `ν`-a.e. Suppose the Hessian
`p₀/(p_θ(p₀ + p_θ)) ∇p_θ∇p_θ' + log(p_θ/(p₀ + p_θ)) ∇²p_θ` of `ψ(θ, x) = φ(p₀(x), p_θ(x))` is
dominated entrywise on the ball by a `ν`-integrable `G`. So the support of `p_θ` does not move
with `θ` near `θ₀`; `P₀` may put mass where `p_θ` vanishes. There `∇p_θ` and `∇²p_θ` vanish too,
and `ψ(·, x) = φ(p₀(x), 0) = 0` on the ball. Then:

* `Setting.integrable_adversarialInfoIntegrand_of_smooth`: the integrand of `Ĩ` is
  `P_{θ₀}`-integrable, as `LocalRegularity.integrable_adversarialInfoIntegrand` requires.
* `Setting.popExpansion_of_smooth`: if `θ₀` is a local minimizer of `M(θ) = M_θ(D_θ)`, then
  `M(θ₀ + g) − M(θ₀) = g'Ĩg/4 + o(‖g‖²)` (`PopExpansion`). The first-order term vanishes by
  local minimality; no first-order condition is assumed.
* `Setting.normality_of_smooth`: Theorem 3 with these conditions and local minimality in place
  of `PopExpansion`.
-/

universe u v

namespace Adversarial

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal
open EmpiricalProcess (DistTendstoOuterProb WeakConv)
open EmpiricalProcess.MEstimators (BoundedOuterProb)

/-- `φ(a, b) = a log(a/(a+b)) + b log(b/(a+b))`, so that `M_θ(D_θ) = ∫ φ(p₀, p_θ) dν`. -/
noncomputable def crossEnt (a b : ℝ) : ℝ :=
  a * Real.log (a / (a + b)) + b * Real.log (b / (a + b))

variable {k : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin k)

/-- `∂_b φ(a, b) = log(b/(a + b))` for `a ≥ 0`, `b > 0`. -/
theorem hasDerivAt_crossEnt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    HasDerivAt (crossEnt a) (Real.log (b / (a + b))) b := by
  have hab : 0 < a + b := by linarith
  -- near `b`, `φ(a, y) = a log a + (y log y − (a + y) log(a + y))`
  have h := ((Real.hasDerivAt_mul_log hb.ne').sub ((Real.hasDerivAt_mul_log hab.ne').comp b
    ((hasDerivAt_id' b).const_add a))).const_add (a * Real.log a)
  refine (h.congr_deriv ?_).congr_of_eventuallyEq ?_
  · rw [Real.log_div hb.ne' hab.ne']
    ring
  · filter_upwards [lt_mem_nhds hb] with y hy
    have hay : 0 < a + y := by linarith
    simp only [crossEnt, Pi.sub_apply, Function.comp_apply]
    rw [Real.log_div hy.ne' hay.ne']
    rcases ha.eq_or_lt with rfl | ha'
    · simp
    · rw [Real.log_div ha'.ne' hay.ne']
      ring

/-- `∂_b log(b/(a + b)) = a/(b(a + b))` for `a ≥ 0`, `b > 0`. -/
theorem hasDerivAt_log_div_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    HasDerivAt (fun y => Real.log (y / (a + y))) (a / (b * (a + b))) b := by
  have hab : 0 < a + b := by linarith
  refine (((hasDerivAt_id' b).div ((hasDerivAt_id' b).const_add a) hab.ne').log
    (div_pos hb hab).ne').congr_deriv ?_
  simp only [Pi.div_apply]
  field_simp
  ring

/-- The Hessian of `θ ↦ φ(a, b(θ))` at `b = b(θ)`, `b' = ∇b(θ)`, `b'' = ∇²b(θ)`:
`a/(b(a + b)) b'b'ᵀ + log(b/(a + b)) b''`. -/
private noncomputable def crossEntHess (a b : ℝ) (b' : E) (b'' : Matrix (Fin k) (Fin k) ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j =>
    a / (b * (a + b)) * (b'.ofLp i * b'.ofLp j) + Real.log (b / (a + b)) * b'' i j

/-- The gradient of `θ ↦ φ(a, b(θ))` is `log(b/(a + b)) ∇b`. -/
private theorem hasGradientAt_crossEnt {a : ℝ} (ha : 0 ≤ a) {b : E → ℝ} {b' θ : E}
    (hb : 0 < b θ) (hd : HasGradientAt b b' θ) :
    HasGradientAt (fun θ' => crossEnt a (b θ')) (Real.log (b θ / (a + b θ)) • b') θ := by
  rw [hasGradientAt_iff_hasFDerivAt, map_smulₛₗ, RCLike.conj_to_real]
  exact (hasDerivAt_crossEnt ha hb).comp_hasFDerivAt θ hd.hasFDerivAt

/-- The derivative of the gradient `θ ↦ log(b(θ)/(a + b(θ))) ∇b(θ)` is `crossEntHess`. -/
private theorem hasFDerivAt_crossEntGrad {a : ℝ} (ha : 0 ≤ a) {b : E → ℝ} {b' : E → E}
    {b'' : Matrix (Fin k) (Fin k) ℝ} {θ : E} (hb : 0 < b θ) (hd1 : HasGradientAt b (b' θ) θ)
    (hd2 : HasFDerivAt b' (Matrix.toEuclideanCLM (𝕜 := ℝ) b'') θ) :
    HasFDerivAt (fun θ' => Real.log (b θ' / (a + b θ')) • b' θ')
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (crossEntHess a (b θ) (b' θ) b'')) θ := by
  refine (((hasDerivAt_log_div_add ha hb).comp_hasFDerivAt θ hd1.hasFDerivAt).smul
    hd2).congr_fderiv ?_
  ext v i
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply, Pi.smul_apply,
    InnerProductSpace.toDual_apply_apply, Function.comp_apply, WithLp.ofLp_add,
    WithLp.ofLp_smul, Matrix.ofLp_toEuclideanCLM, Pi.add_apply, smul_eq_mul, crossEntHess,
    Matrix.mulVec, dotProduct, Matrix.of_apply, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- `θ ↦ crossEntHess a (b θ) (b' θ) (b'' θ)` is continuous where its ingredients are. -/
private theorem continuousAt_crossEntHess {a : ℝ} (ha : 0 ≤ a) {b : E → ℝ} {b' : E → E}
    {b'' : E → Matrix (Fin k) (Fin k) ℝ} {θ₀ : E} (hb : 0 < b θ₀) (h1 : ContinuousAt b θ₀)
    (h2 : ContinuousAt b' θ₀) (h3 : ContinuousAt b'' θ₀) :
    ContinuousAt (fun θ => crossEntHess a (b θ) (b' θ) (b'' θ)) θ₀ := by
  have hab : 0 < a + b θ₀ := by linarith
  have hc : ∀ i, ContinuousAt (fun θ => (b' θ).ofLp i) θ₀ := fun i =>
    (PiLp.continuous_apply 2 _ i).continuousAt.comp h2
  refine continuousAt_pi.2 fun i => continuousAt_pi.2 fun j => ?_
  exact ((continuousAt_const.div (h1.mul (continuousAt_const.add h1))
    (mul_pos hb hab).ne').mul ((hc i).mul (hc j))).add
    (((h1.div (continuousAt_const.add h1) hab.ne').log (div_pos hb hab).ne').mul
      ((continuous_id.matrix_elem i j).continuousAt.comp h3))

/-- For fixed `x`, `ψ(θ) = φ(a, b(θ))` meets the pointwise hypotheses of
`integral_taylor_two_of_isLocalMin` on a ball where `b ≥ 0` vanishes either nowhere or
everywhere. In the second case `b`, `∇b`, and `∇²b` vanish on the ball, so `ψ` is constant there
and its gradient and Hessian are `0`. -/
private theorem crossEnt_smooth {a : ℝ} (ha : 0 ≤ a) {b : E → ℝ} {b' : E → E}
    {b'' : E → Matrix (Fin k) (Fin k) ℝ} {θ₀ : E} {δ : ℝ} (hδ : 0 < δ)
    (hnn : ∀ θ ∈ Metric.ball θ₀ δ, 0 ≤ b θ)
    (hsupp : ∀ θ ∈ Metric.ball θ₀ δ, 0 < b θ ↔ 0 < b θ₀)
    (hd1 : ∀ θ ∈ Metric.ball θ₀ δ, HasGradientAt b (b' θ) θ)
    (hd2 : ∀ θ ∈ Metric.ball θ₀ δ, HasFDerivAt b' (Matrix.toEuclideanCLM (𝕜 := ℝ) (b'' θ)) θ)
    (hcont : ContinuousAt b'' θ₀) :
    (∀ θ ∈ Metric.ball θ₀ δ,
      HasGradientAt (fun θ' => crossEnt a (b θ')) (Real.log (b θ / (a + b θ)) • b' θ) θ) ∧
    (∀ θ ∈ Metric.ball θ₀ δ, HasFDerivAt (fun θ' => Real.log (b θ' / (a + b θ')) • b' θ')
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (crossEntHess a (b θ) (b' θ) (b'' θ))) θ) ∧
    ContinuousAt (fun θ => crossEntHess a (b θ) (b' θ) (b'' θ)) θ₀ := by
  have h0 : θ₀ ∈ Metric.ball θ₀ δ := Metric.mem_ball_self hδ
  rcases (hnn θ₀ h0).eq_or_lt with hz | hp
  · have hU : ∀ θ ∈ Metric.ball θ₀ δ, Metric.ball θ₀ δ ∈ nhds θ := fun θ hθ =>
      Metric.isOpen_ball.mem_nhds hθ
    have hb : ∀ θ ∈ Metric.ball θ₀ δ, b θ = 0 := fun θ hθ =>
      le_antisymm (not_lt.1 fun h => ((hsupp θ hθ).1 h).ne hz) (hnn θ hθ)
    have hb' : ∀ θ ∈ Metric.ball θ₀ δ, b' θ = 0 := fun θ hθ =>
      (hd1 θ hθ).unique ((hasGradientAt_const θ (0 : ℝ)).congr_of_eventuallyEq
        (eventually_of_mem (hU θ hθ) hb))
    have hb'' : ∀ θ ∈ Metric.ball θ₀ δ, b'' θ = 0 := fun θ hθ =>
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin k)).injective (((hd2 θ hθ).unique
        ((hasFDerivAt_const (0 : E) θ).congr_of_eventuallyEq
          (eventually_of_mem (hU θ hθ) hb'))).trans (map_zero _).symm)
    have hgrad : ∀ θ ∈ Metric.ball θ₀ δ, Real.log (b θ / (a + b θ)) • b' θ = 0 := fun θ hθ => by
      rw [hb' θ hθ, smul_zero]
    have hhess : ∀ θ ∈ Metric.ball θ₀ δ, crossEntHess a (b θ) (b' θ) (b'' θ) = 0 :=
      fun θ hθ => by
        ext i j
        simp [crossEntHess, hb' θ hθ, hb'' θ hθ]
    refine ⟨fun θ hθ => ?_, fun θ hθ => ?_, ?_⟩
    · rw [hgrad θ hθ]
      exact (hasGradientAt_const θ (crossEnt a 0)).congr_of_eventuallyEq
        (eventually_of_mem (hU θ hθ) fun θ' hθ' => by simp only [hb θ' hθ'])
    · rw [hhess θ hθ, map_zero]
      exact (hasFDerivAt_const (0 : E) θ).congr_of_eventuallyEq (eventually_of_mem (hU θ hθ) hgrad)
    · exact continuousAt_const.congr (eventually_of_mem (hU θ₀ h0) fun θ hθ => (hhess θ hθ).symm)
  · have hpos : ∀ θ ∈ Metric.ball θ₀ δ, 0 < b θ := fun θ hθ => (hsupp θ hθ).2 hp
    exact ⟨fun θ hθ => hasGradientAt_crossEnt ha (hpos θ hθ) (hd1 θ hθ),
      fun θ hθ => hasFDerivAt_crossEntGrad ha (hpos θ hθ) (hd1 θ hθ) (hd2 θ hθ),
      continuousAt_crossEntHess ha hp (hd1 θ₀ h0).continuousAt (hd2 θ₀ h0).continuousAt hcont⟩

namespace Setting

variable {Ω : Type u} {𝒳 𝒵 : Type v} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
  [MeasurableSpace 𝒵] (S : Setting Ω 𝒳 𝒵 (EuclideanSpace ℝ (Fin k)))

/-- The oracle in density form. -/
theorem oracle_ae_eq_div {ν : Measure 𝒳} [SigmaFinite ν] {p₀ q : 𝒳 → ℝ}
    (hp₀m : Measurable p₀) (hp₀ : ∀ x, 0 ≤ p₀ x)
    (hP₀ : S.P₀ = ν.withDensity fun x => ENNReal.ofReal (p₀ x)) {θ : E} (hqm : Measurable q)
    (hq : ∀ x, 0 ≤ q x) (hPθ : S.model θ = ν.withDensity fun x => ENNReal.ofReal (q x)) :
    S.oracle θ =ᵐ[S.P₀ + S.model θ] fun x => p₀ x / (p₀ x + q x) := by
  have hrm : Measurable fun x => p₀ x / (p₀ x + q x) := hp₀m.div (hp₀m.add hqm)
  have hsm : Measurable fun x => ENNReal.ofReal (p₀ x + q x) := (hp₀m.add hqm).ennreal_ofReal
  have hsum : S.P₀ + S.model θ = ν.withDensity fun x => ENNReal.ofReal (p₀ x + q x) := by
    rw [hP₀, hPθ, ← withDensity_add_left hp₀m.ennreal_ofReal]
    congr 1
    funext x
    exact (ENNReal.ofReal_add (hp₀ x) (hq x)).symm
  -- `P₀ = (P₀ + P_θ).withDensity (p₀/(p₀ + q))`, since `(p₀ + q) · p₀/(p₀ + q) = p₀` everywhere.
  have hdens : S.P₀ = (S.P₀ + S.model θ).withDensity
      fun x => ENNReal.ofReal (p₀ x / (p₀ x + q x)) := by
    rw [hsum, ← withDensity_mul _ hsm hrm.ennreal_ofReal, hP₀]
    congr 1
    funext x
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul (add_nonneg (hp₀ x) (hq x))]
    rcases (add_nonneg (hp₀ x) (hq x)).eq_or_lt with h | h
    · rw [← h, zero_mul, show p₀ x = 0 by linarith [hp₀ x, hq x]]
    · rw [mul_div_cancel₀ _ h.ne']
  have h := Measure.rnDeriv_withDensity (S.P₀ + S.model θ) hrm.ennreal_ofReal
  rw [← hdens] at h
  filter_upwards [h] with x hx
  rw [oracle, oracleDisc, hx,
    ENNReal.toReal_ofReal (div_nonneg (hp₀ x) (add_nonneg (hp₀ x) (hq x)))]

/-- `M_θ(D_θ) = ∫ φ(p₀, p_θ) dν`, with a `ν`-integrable integrand. -/
theorem oracleCrit_eq_integral {ν : Measure 𝒳} [SigmaFinite ν] {p₀ q : 𝒳 → ℝ}
    (hp₀m : Measurable p₀) (hp₀ : ∀ x, 0 ≤ p₀ x)
    (hP₀ : S.P₀ = ν.withDensity fun x => ENNReal.ofReal (p₀ x)) {θ : E} (hqm : Measurable q)
    (hq : ∀ x, 0 ≤ q x) (hPθ : S.model θ = ν.withDensity fun x => ENNReal.ofReal (q x)) :
    Integrable (fun x => crossEnt (p₀ x) (q x)) ν ∧
      S.oracleCrit θ = ∫ x, crossEnt (p₀ x) (q x) ∂ν := by
  have hae := S.oracle_ae_eq_div hp₀m hp₀ hP₀ hqm hq hPθ
  have hac₀ : S.P₀ ≪ S.P₀ + S.model θ :=
    Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)
  have hac : S.model θ ≪ S.P₀ + S.model θ :=
    Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)
  -- Both log terms are in `L¹`, since the oracle's loss is finite.
  have hi₀ : Integrable (fun x => Real.log (p₀ x / (p₀ x + q x))) S.P₀ :=
    (S.integrable_log_oracle θ).congr ((hac₀.ae_eq hae).mono fun x hx => congrArg Real.log hx)
  have hi₁ : Integrable (fun x => Real.log (1 - p₀ x / (p₀ x + q x))) (S.model θ) :=
    (S.integrable_log_one_sub_oracle θ).congr
      ((hac.ae_eq hae).mono fun x hx => congrArg (fun t => Real.log (1 - t)) hx)
  -- Integrals and integrability against `P₀`, `P_θ` move to `ν`.
  have hsmul : ∀ {r : 𝒳 → ℝ}, (∀ x, 0 ≤ r x) → ∀ (x : 𝒳) (y : ℝ),
      (r x).toNNReal • y = r x * y := fun hr x y => by
    rw [NNReal.smul_def, Real.coe_toNNReal _ (hr x), smul_eq_mul]
  have hP₀' : S.P₀ = ν.withDensity fun x => ((p₀ x).toNNReal : ℝ≥0∞) := hP₀
  have hPθ' : S.model θ = ν.withDensity fun x => ((q x).toNNReal : ℝ≥0∞) := hPθ
  have hB : ∀ x, q x * Real.log (1 - p₀ x / (p₀ x + q x)) =
      q x * Real.log (q x / (p₀ x + q x)) := fun x => by
    rcases (add_nonneg (hp₀ x) (hq x)).eq_or_lt with h | h
    · rw [show q x = 0 by linarith [hp₀ x, hq x], zero_mul, zero_mul]
    · rw [one_sub_div h.ne', add_sub_cancel_left]
  have hI₀ : Integrable (fun x => p₀ x * Real.log (p₀ x / (p₀ x + q x))) ν := by
    rw [hP₀', integrable_withDensity_iff_integrable_smul hp₀m.real_toNNReal] at hi₀
    simpa only [hsmul hp₀] using hi₀
  have hI₁ : Integrable (fun x => q x * Real.log (q x / (p₀ x + q x))) ν := by
    rw [hPθ', integrable_withDensity_iff_integrable_smul hqm.real_toNNReal] at hi₁
    simpa only [hsmul hq, hB] using hi₁
  refine ⟨hI₀.add hI₁, ?_⟩
  rw [oracleCrit, popCrit_congr_ae hae, popCrit, hP₀', hPθ',
    integral_withDensity_eq_integral_smul hp₀m.real_toNNReal,
    integral_withDensity_eq_integral_smul hqm.real_toNNReal, ← integral_add]
  · simp only [hsmul hp₀, hsmul hq, hB, crossEnt]
  · simpa only [hsmul hp₀] using hI₀
  · simpa only [hsmul hq, hB] using hI₁

/-- `x ↦ crossEntHess (a x) (b x) (b' x) (b'' x) i j` is measurable. -/
private theorem measurable_crossEntHess {a b : 𝒳 → ℝ} {b' : 𝒳 → E}
    {b'' : 𝒳 → Matrix (Fin k) (Fin k) ℝ} (ha : Measurable a) (hb : Measurable b)
    (hb' : Measurable b') (hb'' : ∀ i j, Measurable fun x => b'' x i j) (i j : Fin k) :
    Measurable fun x => crossEntHess (a x) (b x) (b' x) (b'' x) i j := by
  have hc : ∀ i, Measurable fun x => (b' x).ofLp i := fun i =>
    (PiLp.continuous_apply 2 _ i).measurable.comp hb'
  exact ((ha.div (hb.mul (ha.add hb))).mul ((hc i).mul (hc j))).add
    ((hb.div (ha.add hb)).log.mul (hb'' i j))

/-- At `θ₀`, `ψ'' = p_{θ₀} · (the integrand of Ĩ)`, `ν`-a.e. -/
private theorem crossEntHess_ae_eq {ν : Measure 𝒳} [SigmaFinite ν] {p₀ q : 𝒳 → ℝ}
    (hp₀m : Measurable p₀) (hp₀ : ∀ x, 0 ≤ p₀ x)
    (hP₀ : S.P₀ = ν.withDensity fun x => ENNReal.ofReal (p₀ x)) {θ₀ : E} (hqm : Measurable q)
    (hq : ∀ x, 0 ≤ q x) (hPθ : S.model θ₀ = ν.withDensity fun x => ENNReal.ofReal (q x))
    {q' : 𝒳 → E} {q'' : 𝒳 → Matrix (Fin k) (Fin k) ℝ} {ℓ : 𝒳 → E}
    {ℓ₂ : 𝒳 → Matrix (Fin k) (Fin k) ℝ} (hℓ : ∀ᵐ x ∂ν, q' x = q x • ℓ x)
    (hℓ₂ : ∀ᵐ x ∂ν, ∀ i j, q'' x i j = q x * (ℓ₂ x i j + (ℓ x).ofLp i * (ℓ x).ofLp j))
    (i j : Fin k) :
    (fun x => crossEntHess (p₀ x) (q x) (q' x) (q'' x) i j) =ᵐ[ν]
      fun x => q x * S.adversarialInfoIntegrand θ₀ ℓ ℓ₂ i j x := by
  -- `D_{θ₀} = p₀/(p₀ + q)` `P_{θ₀}`-a.e., so `ν`-a.e. where `q > 0`; where `q = 0`, both sides
  -- vanish, since `q' = q ℓ̇` and `q'' = q(ℓ̈ + ℓ̇ℓ̇')` vanish there
  have hD : ∀ᵐ x ∂ν, q x ≠ 0 → S.oracle θ₀ x = p₀ x / (p₀ x + q x) := by
    have h : ∀ᵐ x ∂S.model θ₀, S.oracle θ₀ x = p₀ x / (p₀ x + q x) :=
      (Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)).ae_le
        (S.oracle_ae_eq_div hp₀m hp₀ hP₀ hqm hq hPθ)
    rw [hPθ, ae_withDensity_iff hqm.ennreal_ofReal] at h
    filter_upwards [h] with x hx hx0
    exact hx (ENNReal.ofReal_pos.2 ((hq x).lt_of_ne' hx0)).ne'
  filter_upwards [hD, hℓ, hℓ₂] with x hx h1 h2
  rw [crossEntHess, Matrix.of_apply, h1, h2 i j]
  rcases (hq x).eq_or_lt with h0 | h0
  · simp [← h0]
  have hab : 0 < p₀ x + q x := by linarith [hp₀ x]
  rw [adversarialInfoIntegrand, hx h0.ne', one_sub_div hab.ne', add_sub_cancel_left]
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  field_simp

/-- `Ĩ`'s integrand is integrable (this discharges
`LocalRegularity.integrable_adversarialInfoIntegrand`). -/
theorem integrable_adversarialInfoIntegrand_of_smooth
    {ν : Measure 𝒳} [SigmaFinite ν] {p₀ : 𝒳 → ℝ} (hp₀m : Measurable p₀) (hp₀ : ∀ x, 0 ≤ p₀ x)
    (hP₀ : S.P₀ = ν.withDensity fun x => ENNReal.ofReal (p₀ x))
    {θ₀ : E} {δ : ℝ} (hδ : 0 < δ) {p : E → 𝒳 → ℝ} {p' : E → 𝒳 → E}
    {p'' : E → 𝒳 → Matrix (Fin k) (Fin k) ℝ}
    (hpm : ∀ θ ∈ Metric.ball θ₀ δ, Measurable (p θ))
    (hnn : ∀ θ ∈ Metric.ball θ₀ δ, ∀ x, 0 ≤ p θ x)
    (hmodel : ∀ θ ∈ Metric.ball θ₀ δ, S.model θ = ν.withDensity fun x => ENNReal.ofReal (p θ x))
    (hp'm : Measurable (p' θ₀)) (hp''m : ∀ i j, Measurable fun x => p'' θ₀ x i j)
    {G : 𝒳 → ℝ} (hG : Integrable G ν)
    (hbound : ∀ θ ∈ Metric.ball θ₀ δ, ∀ x i j,
      |p₀ x / (p θ x * (p₀ x + p θ x)) * ((p' θ x).ofLp i * (p' θ x).ofLp j) +
        Real.log (p θ x / (p₀ x + p θ x)) * p'' θ x i j| ≤ G x)
    {ℓ : 𝒳 → E} {ℓ₂ : 𝒳 → Matrix (Fin k) (Fin k) ℝ}
    (hℓ : ∀ᵐ x ∂ν, p' θ₀ x = p θ₀ x • ℓ x)
    (hℓ₂ : ∀ᵐ x ∂ν, ∀ i j, p'' θ₀ x i j = p θ₀ x * (ℓ₂ x i j + (ℓ x).ofLp i * (ℓ x).ofLp j))
    (i j : Fin k) :
    Integrable (S.adversarialInfoIntegrand θ₀ ℓ ℓ₂ i j) (S.model θ₀) := by
  have h0 : θ₀ ∈ Metric.ball θ₀ δ := Metric.mem_ball_self hδ
  have hψ : Integrable (fun x => crossEntHess (p₀ x) (p θ₀ x) (p' θ₀ x) (p'' θ₀ x) i j) ν :=
    hG.mono' (measurable_crossEntHess hp₀m (hpm θ₀ h0) hp'm hp''m i j).aestronglyMeasurable
      (ae_of_all _ fun x => (Real.norm_eq_abs _).trans_le (hbound θ₀ h0 x i j))
  have h := hψ.congr (S.crossEntHess_ae_eq hp₀m hp₀ hP₀ (hpm θ₀ h0) (hnn θ₀ h0)
    (hmodel θ₀ h0) hℓ hℓ₂ i j)
  -- move to `P_{θ₀} = ν.withDensity p_{θ₀}`
  rw [hmodel θ₀ h0]
  change Integrable _ (ν.withDensity fun x => ((p θ₀ x).toNNReal : ℝ≥0∞))
  rw [integrable_withDensity_iff_integrable_smul (hpm θ₀ h0).real_toNNReal]
  refine h.congr (ae_of_all _ fun x => ?_)
  dsimp only
  rw [NNReal.smul_def, Real.coe_toNNReal _ (hnn θ₀ h0 x), smul_eq_mul]

/-- **The population expansion under smoothness**
(item 13 of `docs/Deviations.md`; the paper's low-level
condition, PDF p. 30, made quantitative). The support of `p_θ` does not move with `θ` near `θ₀`;
`P₀` may put mass where `p_θ` vanishes. -/
theorem popExpansion_of_smooth
    {ν : Measure 𝒳} [SigmaFinite ν] {p₀ : 𝒳 → ℝ} (hp₀m : Measurable p₀) (hp₀ : ∀ x, 0 ≤ p₀ x)
    (hP₀ : S.P₀ = ν.withDensity fun x => ENNReal.ofReal (p₀ x))
    {θ₀ : E} {δ : ℝ} (hδ : 0 < δ) {p : E → 𝒳 → ℝ} {p' : E → 𝒳 → E}
    {p'' : E → 𝒳 → Matrix (Fin k) (Fin k) ℝ}
    (hpm : ∀ θ ∈ Metric.ball θ₀ δ, Measurable (p θ))
    (hnn : ∀ θ ∈ Metric.ball θ₀ δ, ∀ x, 0 ≤ p θ x)
    (hsupp : ∀ θ ∈ Metric.ball θ₀ δ, ∀ x, 0 < p θ x ↔ 0 < p θ₀ x)
    (hmodel : ∀ θ ∈ Metric.ball θ₀ δ, S.model θ = ν.withDensity fun x => ENNReal.ofReal (p θ x))
    (hd1 : ∀ θ ∈ Metric.ball θ₀ δ, ∀ x, HasGradientAt (fun θ' => p θ' x) (p' θ x) θ)
    (hd2 : ∀ θ ∈ Metric.ball θ₀ δ, ∀ x,
      HasFDerivAt (fun θ' => p' θ' x) (Matrix.toEuclideanCLM (𝕜 := ℝ) (p'' θ x)) θ)
    (hcont : ∀ x, ContinuousAt (fun θ => p'' θ x) θ₀)
    (hp'm : Measurable (p' θ₀)) (hp''m : ∀ i j, Measurable fun x => p'' θ₀ x i j)
    {G : 𝒳 → ℝ} (hG : Integrable G ν)
    (hbound : ∀ θ ∈ Metric.ball θ₀ δ, ∀ x i j,
      |p₀ x / (p θ x * (p₀ x + p θ x)) * ((p' θ x).ofLp i * (p' θ x).ofLp j) +
        Real.log (p θ x / (p₀ x + p θ x)) * p'' θ x i j| ≤ G x)
    {ℓ : 𝒳 → E} {ℓ₂ : 𝒳 → Matrix (Fin k) (Fin k) ℝ}
    (hℓ : ∀ᵐ x ∂ν, p' θ₀ x = p θ₀ x • ℓ x)
    (hℓ₂ : ∀ᵐ x ∂ν, ∀ i j, p'' θ₀ x i j = p θ₀ x * (ℓ₂ x i j + (ℓ x).ofLp i * (ℓ x).ofLp j))
    (hmin : IsLocalMin S.oracleCrit θ₀) :
    S.PopExpansion θ₀ (S.adversarialInfo θ₀ ℓ ℓ₂) := by
  have h0 : θ₀ ∈ Metric.ball θ₀ δ := Metric.mem_ball_self hδ
  -- `M(θ) = ∫ ψ(θ, ·) dν` on the ball, with `ψ(θ, x) = φ(p₀(x), p_θ(x))`
  have hcrit : ∀ θ ∈ Metric.ball θ₀ δ, Integrable (fun x => crossEnt (p₀ x) (p θ x)) ν ∧
      S.oracleCrit θ = ∫ x, crossEnt (p₀ x) (p θ x) ∂ν := fun θ hθ =>
    S.oracleCrit_eq_integral hp₀m hp₀ hP₀ (hpm θ hθ) (hnn θ hθ) (hmodel θ hθ)
  -- for each `x`, `ψ(·, x)` is twice differentiable on the ball (constant where `p_{θ₀}(x) = 0`)
  have hψ := fun x => crossEnt_smooth (hp₀ x) hδ (fun θ hθ => hnn θ hθ x)
    (fun θ hθ => hsupp θ hθ x) (fun θ hθ => hd1 θ hθ x) (fun θ hθ => hd2 θ hθ x) (hcont x)
  set M := Matrix.of fun i j => ∫ x, crossEntHess (p₀ x) (p θ₀ x) (p' θ₀ x) (p'' θ₀ x) i j ∂ν
    with hM
  -- the first-order term vanishes inside `integral_taylor_two_of_isLocalMin`
  have htaylor := integral_taylor_two_of_isLocalMin (ν := ν)
    (ψ := fun θ x => crossEnt (p₀ x) (p θ x))
    (ψ' := fun θ x => Real.log (p θ x / (p₀ x + p θ x)) • p' θ x)
    (ψ'' := fun θ x => crossEntHess (p₀ x) (p θ x) (p' θ x) (p'' θ x)) hδ
    (fun θ hθ => (hcrit θ hθ).1)
    (((hpm θ₀ h0).div (hp₀m.add (hpm θ₀ h0))).log.smul hp'm).aestronglyMeasurable
    (fun i j => (measurable_crossEntHess hp₀m (hpm θ₀ h0) hp'm hp''m i j).aestronglyMeasurable)
    (fun θ hθ x => (hψ x).1 θ hθ) (fun θ hθ x => (hψ x).2.1 θ hθ) (fun x => (hψ x).2.2)
    hG hbound
    (hmin.congr (eventually_of_mem (Metric.ball_mem_nhds θ₀ hδ) fun θ hθ => (hcrit θ hθ).2))
  -- `Ĩ = 2M`
  have hI : S.adversarialInfo θ₀ ℓ ℓ₂ = (2 : ℝ) • M := by
    ext i j
    rw [adversarialInfo, Matrix.of_apply, Matrix.smul_apply, hM, Matrix.of_apply, smul_eq_mul,
      hmodel θ₀ h0]
    change 2 * ∫ x, _ ∂(ν.withDensity fun x => ((p θ₀ x).toNNReal : ℝ≥0∞)) = _
    rw [integral_withDensity_eq_integral_smul (hpm θ₀ h0).real_toNNReal]
    refine congrArg (2 * ·) (integral_congr_ae ((S.crossEntHess_ae_eq hp₀m hp₀ hP₀ (hpm θ₀ h0)
      (hnn θ₀ h0) (hmodel θ₀ h0) hℓ hℓ₂ i j).mono fun x hx => ?_))
    dsimp only
    rw [NNReal.smul_def, Real.coe_toNNReal _ (hnn θ₀ h0 x), smul_eq_mul]
    exact hx.symm
  intro ε hε
  obtain ⟨η, hη, h⟩ := htaylor ε hε
  refine ⟨min η δ, lt_min hη hδ, fun g hg => ?_⟩
  have hgδ : θ₀ + g ∈ Metric.ball θ₀ δ := by
    rw [mem_ball_iff_norm, add_sub_cancel_left]
    exact hg.trans_le (min_le_right _ _)
  have hq : quadForm (S.adversarialInfo θ₀ ℓ ℓ₂) g / 4 = quadForm M g / 2 := by
    simp only [hI, quadForm, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    ring
  rw [(hcrit _ hgδ).2, (hcrit _ h0).2, hq]
  exact h g (hg.trans_le (min_le_left _ _))

/-- **Theorem 3** (PDF p. 31) with the population expansion derived from smooth densities and
local minimality (`popExpansion_of_smooth`): `normality_of_popExpansion` with `hpop` replaced.
Only the population part is primitive; `hX`, `hZ`, `hA3`, and `hrate` stay high level.
One `ν`, `θ₀`, `ℓ`, `ℓ₂` serve `hA5`, the smooth hypotheses, and `Ĩ`. -/
theorem normality_of_smooth {κ : ℝ}
    (hm : GrowingSynthetic S.m κ) (θ₀ : E) {D : E → 𝒳 → ℝ} (hDm : ∀ θ, Measurable (D θ))
    (hD : ∀ θ x, D θ x ∈ Set.Icc 0 1) (hDae : ∀ θ, D θ =ᵐ[S.P₀ + S.model θ] S.oracle θ)
    {ν : Measure 𝒳} {ℓ : 𝒳 → E} {ℓ₂ : 𝒳 → Matrix (Fin k) (Fin k) ℝ}
    (hA5 : S.LocalRegularity ν θ₀ ℓ ℓ₂) {τ : 𝒵 → E} (hτm : Measurable τ) (hτ : MemLp τ 2 S.Pz)
    (hτ0 : ∫ z, τ z ∂S.Pz = 0)
    {p₀ : 𝒳 → ℝ} (hp₀m : Measurable p₀) (hp₀ : ∀ x, 0 ≤ p₀ x)
    (hP₀ : S.P₀ = ν.withDensity fun x => ENNReal.ofReal (p₀ x))
    {δ : ℝ} (hδ : 0 < δ) {p : E → 𝒳 → ℝ} {p' : E → 𝒳 → E}
    {p'' : E → 𝒳 → Matrix (Fin k) (Fin k) ℝ}
    (hpm : ∀ θ ∈ Metric.ball θ₀ δ, Measurable (p θ))
    (hnn : ∀ θ ∈ Metric.ball θ₀ δ, ∀ x, 0 ≤ p θ x)
    (hsupp : ∀ θ ∈ Metric.ball θ₀ δ, ∀ x, 0 < p θ x ↔ 0 < p θ₀ x)
    (hmodel : ∀ θ ∈ Metric.ball θ₀ δ, S.model θ = ν.withDensity fun x => ENNReal.ofReal (p θ x))
    (hd1 : ∀ θ ∈ Metric.ball θ₀ δ, ∀ x, HasGradientAt (fun θ' => p θ' x) (p' θ x) θ)
    (hd2 : ∀ θ ∈ Metric.ball θ₀ δ, ∀ x,
      HasFDerivAt (fun θ' => p' θ' x) (Matrix.toEuclideanCLM (𝕜 := ℝ) (p'' θ x)) θ)
    (hcont : ∀ x, ContinuousAt (fun θ => p'' θ x) θ₀)
    (hp'm : Measurable (p' θ₀)) (hp''m : ∀ i j, Measurable fun x => p'' θ₀ x i j)
    {G : 𝒳 → ℝ} (hG : Integrable G ν)
    (hbound : ∀ θ ∈ Metric.ball θ₀ δ, ∀ x i j,
      |p₀ x / (p θ x * (p₀ x + p θ x)) * ((p' θ x).ofLp i * (p' θ x).ofLp j) +
        Real.log (p θ x / (p₀ x + p θ x)) * p'' θ x i j| ≤ G x)
    (hℓ : ∀ᵐ x ∂ν, p' θ₀ x = p θ₀ x • ℓ x)
    (hℓ₂ : ∀ᵐ x ∂ν, ∀ i j, p'' θ₀ x i j = p θ₀ x * (ℓ₂ x i j + (ℓ x).ofLp i * (ℓ x).ofLp j))
    (hmin : IsLocalMin S.oracleCrit θ₀)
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
  have := hA5.sigmaFinite
  exact S.normality_of_popExpansion hm θ₀ hDm hD hDae hA5 hτm hτ hτ0
    (S.popExpansion_of_smooth hp₀m hp₀ hP₀ hδ hpm hnn hsupp hmodel hd1 hd2 hcont hp'm hp''m hG
      hbound hℓ hℓ₂ hmin) hX hZ hDhat hA3 hrate

end Setting

end Adversarial
