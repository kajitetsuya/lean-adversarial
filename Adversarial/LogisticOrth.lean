/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/

import Adversarial.GeneratorRate
import Adversarial.LocalAsymptotics
import Adversarial.Discriminator
import EmpiricalProcess.Bootstrap.ExchangeableMultiplier
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Section 4.2.1: orthogonality for the logistic discriminator

The logistic discriminator `Λ(b'X(x))` on features `X : 𝒳 → ℝᵖ`.

* `isDisc_logitDisc`: it is a discriminator (values in `(0, 1)`).
* `empCrit_logit_sub_of_isMax`: if `a` maximizes the sample criterion over `b`, the criterion
  excess is the exact quadratic form `𝕄(a) − 𝕄(b) = ½ (b − a)'H̄(b − a)`, with `H̄` the sample
  logistic Hessian averaged along the segment from `a` to `b` (Taylor's theorem with integral
  remainder; the first-order term vanishes at the maximum).
* `abs_dotProduct_logitHess_le`: `|u'H̄v| ≤ ¼ (Pₙ‖X‖² + Qₘ‖X‖²) ‖u‖‖v‖`, from `Λ(1 − Λ) ≤ ¼`.
* `Setting.nearMinOrth_logit`: Assumption 3 (`Setting.NearMinOrth`) for the logistic
  discriminator, conditional on an exact maximizer `λ̂_θ` with probability tending to one,
  consistency, near-minimization on a ball `G_n` with `η_n√n → ∞`, a feature
  moment bound, the rate of `λ̂_θ`, and the stochastic equicontinuity of `λ̂_θ − λ_θ` and `H̄`.
-/

namespace Adversarial

open MeasureTheory Matrix

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {p : ℕ}

/-- `w = Λ(1 − Λ) = −(log Λ)'' = −(log(1 − Λ))''`. -/
noncomputable def logitWeight (s : ℝ) : ℝ := Real.sigmoid s * (1 - Real.sigmoid s)

/-- the logistic discriminator `Λ(b'X(x))`. -/
noncomputable def logitDisc (Xf : 𝒳 → EuclideanSpace ℝ (Fin p))
    (b : EuclideanSpace ℝ (Fin p)) : 𝒳 → ℝ :=
  fun x => Real.sigmoid (b.ofLp ⬝ᵥ (Xf x).ofLp)

/-- `H̄`: the sample logistic Hessian (actual data `x`, synthetic data `y`) averaged along the
segment from `a` to `b` with weight `2(1 − t)`. -/
noncomputable def logitHess {n m : ℕ} (Xf : 𝒳 → EuclideanSpace ℝ (Fin p)) (x : Fin n → 𝒳)
    (y : Fin m → 𝒳) (a b : EuclideanSpace ℝ (Fin p)) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun k l => ∫ t in (0 : ℝ)..1, 2 * (1 - t) *
    ((n : ℝ)⁻¹ * ∑ i, logitWeight ((a + t • (b - a)).ofLp ⬝ᵥ (Xf (x i)).ofLp) *
        (Xf (x i)).ofLp k * (Xf (x i)).ofLp l +
      (m : ℝ)⁻¹ * ∑ j, logitWeight ((a + t • (b - a)).ofLp ⬝ᵥ (Xf (y j)).ofLp) *
        (Xf (y j)).ofLp k * (Xf (y j)).ofLp l)

/-- `(log Λ)' = 1 − Λ`. -/
private theorem hasDerivAt_log_sigmoid (s : ℝ) :
    HasDerivAt (fun s => Real.log (Real.sigmoid s)) (1 - Real.sigmoid s) s := by
  refine (HasDerivAt.log (Real.hasDerivAt_sigmoid s) (Real.sigmoid_pos s).ne').congr_deriv ?_
  rw [mul_div_cancel_left₀ _ (Real.sigmoid_pos s).ne']

/-- `(log(1 − Λ))' = −Λ`. -/
private theorem hasDerivAt_log_one_sub_sigmoid (s : ℝ) :
    HasDerivAt (fun s => Real.log (1 - Real.sigmoid s)) (-Real.sigmoid s) s := by
  have h1 : 0 < 1 - Real.sigmoid s := sub_pos.2 (Real.sigmoid_lt_one s)
  refine (HasDerivAt.log (HasDerivAt.const_sub 1 (Real.hasDerivAt_sigmoid s)) h1.ne').congr_deriv ?_
  rw [neg_div, mul_div_cancel_right₀ _ h1.ne']

private theorem continuous_logitWeight : Continuous logitWeight :=
  continuous_sigmoid.mul (continuous_const.sub continuous_sigmoid)

private theorem logitWeight_nonneg (s : ℝ) : 0 ≤ logitWeight s :=
  mul_nonneg (Real.sigmoid_pos s).le (sub_pos.2 (Real.sigmoid_lt_one s)).le

private theorem logitWeight_le (s : ℝ) : logitWeight s ≤ 1 / 4 := by
  have h := sq_nonneg (Real.sigmoid s - 1 / 2)
  unfold logitWeight
  linarith

/-- The derivative of `t ↦ c ∑ᵢ g(αᵢ + t βᵢ) eᵢ`. -/
private theorem hasDerivAt_sum_line {ι : Type*} [Fintype ι] {g g' : ℝ → ℝ}
    (hg : ∀ s, HasDerivAt g (g' s) s) (c : ℝ) (α β e : ι → ℝ) (t : ℝ) :
    HasDerivAt (fun t => c * ∑ i, g (α i + t * β i) * e i)
      (c * ∑ i, g' (α i + t * β i) * β i * e i) t :=
  HasDerivAt.const_mul c (HasDerivAt.fun_sum fun i _ =>
    ((hg (α i + t * β i)).comp t ((hasDerivAt_mul_const (β i)).const_add (α i))).mul_const
      (e i))

/-- Taylor's theorem with integral remainder on `[0, 1]`. -/
private theorem taylor_unit {f f' f'' : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (f' t) t)
    (hf' : ∀ t, HasDerivAt f' (f'' t) t) (hc : Continuous f'') :
    f 1 - f 0 - f' 0 = ∫ t in (0 : ℝ)..1, (1 - t) * f'' t := by
  have hg : ∀ t, HasDerivAt (fun t => f t + (1 - t) * f' t) ((1 - t) * f'' t) t := fun t =>
    (HasDerivAt.add (hf t) (HasDerivAt.mul (HasDerivAt.const_sub 1 (hasDerivAt_id' t))
      (hf' t))).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hg t)
    ((by fun_prop : Continuous fun t => (1 - t) * f'' t).intervalIntegrable 0 1)]
  ring

/-- `|u·z| ≤ ‖u‖‖z‖`. -/
private theorem abs_dotProduct_le (u z : EuclideanSpace ℝ (Fin p)) :
    |u.ofLp ⬝ᵥ z.ofLp| ≤ ‖u‖ * ‖z‖ := by
  have h : u.ofLp ⬝ᵥ z.ofLp = inner ℝ z u := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  rw [h, mul_comm]
  exact abs_real_inner_le_norm z u

/-- `u'(∫ F)v = ∫ u'Fv` for a matrix function with continuous entries. -/
private theorem dotProduct_integral_mulVec {F : ℝ → Fin p → Fin p → ℝ}
    (hF : ∀ k l, Continuous fun t => F t k l) (u v : Fin p → ℝ) :
    u ⬝ᵥ (Matrix.of fun k l => ∫ t in (0 : ℝ)..1, F t k l) *ᵥ v =
      ∫ t in (0 : ℝ)..1, u ⬝ᵥ Matrix.of (F t) *ᵥ v := by
  have hl : ∀ k, Continuous fun t => ∑ l, F t k l * v l := fun k =>
    continuous_finsetSum _ fun l _ => (hF k l).mul continuous_const
  simp only [dotProduct, mulVec, of_apply]
  rw [intervalIntegral.integral_finsetSum fun k _ =>
    (show Continuous fun t => u k * ∑ l, F t k l * v l from
      continuous_const.mul (hl k)).intervalIntegrable 0 1]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum fun l _ =>
    (show Continuous fun t => F t k l * v l from
      (hF k l).mul continuous_const).intervalIntegrable 0 1]
  simp only [intervalIntegral.integral_mul_const]

/-- `u'(∑ᵢ cᵢ zᵢzᵢ')v = ∑ᵢ cᵢ (u·zᵢ)(v·zᵢ)`. -/
private theorem dotProduct_sum_outer_mulVec {ι : Type*} [Fintype ι] (c : ι → ℝ)
    (z : ι → Fin p → ℝ) (u v : Fin p → ℝ) :
    u ⬝ᵥ (Matrix.of fun k l => ∑ i, c i * z i k * z i l) *ᵥ v =
      ∑ i, c i * (u ⬝ᵥ z i) * (v ⬝ᵥ z i) := by
  simp only [dotProduct, mulVec, of_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_congr rfl fun k _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

/-- `u'(s (c ∑ᵢ wᵢ XᵢXᵢ' + d ∑ⱼ w'ⱼ YⱼYⱼ'))v = s (c ∑ᵢ wᵢ (u·Xᵢ)(v·Xᵢ) + d ∑ⱼ w'ⱼ (u·Yⱼ)(v·Yⱼ))`. -/
private theorem dotProduct_two_outer_mulVec {ι κ : Type*} [Fintype ι] [Fintype κ]
    (s c d : ℝ) (wx : ι → ℝ) (X : ι → Fin p → ℝ) (wy : κ → ℝ) (Y : κ → Fin p → ℝ)
    (u v : Fin p → ℝ) :
    u ⬝ᵥ (Matrix.of fun k l => s * (c * ∑ i, wx i * X i k * X i l +
        d * ∑ j, wy j * Y j k * Y j l)) *ᵥ v =
      s * (c * ∑ i, wx i * (u ⬝ᵥ X i) * (v ⬝ᵥ X i) +
        d * ∑ j, wy j * (u ⬝ᵥ Y j) * (v ⬝ᵥ Y j)) := by
  have h : (Matrix.of fun k l => s * (c * ∑ i, wx i * X i k * X i l +
      d * ∑ j, wy j * Y j k * Y j l)) =
      Matrix.of (fun k l => ∑ i, s * c * wx i * X i k * X i l) +
        Matrix.of (fun k l => ∑ j, s * d * wy j * Y j k * Y j l) := by
    ext k l
    simp only [of_apply, Matrix.add_apply, mul_add, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring
  rw [h, add_mulVec, dotProduct_add, dotProduct_sum_outer_mulVec,
    dotProduct_sum_outer_mulVec, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring

omit [MeasurableSpace 𝒳] in
/-- `u'H̄v` as an integral along the segment. -/
private theorem dotProduct_logitHess {n m : ℕ} (Xf : 𝒳 → EuclideanSpace ℝ (Fin p))
    (x : Fin n → 𝒳) (y : Fin m → 𝒳) (a b u v : EuclideanSpace ℝ (Fin p)) :
    u.ofLp ⬝ᵥ logitHess Xf x y a b *ᵥ v.ofLp = ∫ t in (0 : ℝ)..1, 2 * (1 - t) *
      ((n : ℝ)⁻¹ * ∑ i, logitWeight ((a + t • (b - a)).ofLp ⬝ᵥ (Xf (x i)).ofLp) *
          (u.ofLp ⬝ᵥ (Xf (x i)).ofLp) * (v.ofLp ⬝ᵥ (Xf (x i)).ofLp) +
        (m : ℝ)⁻¹ * ∑ j, logitWeight ((a + t • (b - a)).ofLp ⬝ᵥ (Xf (y j)).ofLp) *
          (u.ofLp ⬝ᵥ (Xf (y j)).ofLp) * (v.ofLp ⬝ᵥ (Xf (y j)).ofLp)) := by
  have hw := continuous_logitWeight
  have hs : ∀ z : Fin p → ℝ, Continuous fun t : ℝ => (a + t • (b - a)).ofLp ⬝ᵥ z := fun z => by
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, add_dotProduct, smul_dotProduct, smul_eq_mul]
    fun_prop
  rw [logitHess, dotProduct_integral_mulVec]
  · refine intervalIntegral.integral_congr fun t _ => ?_
    exact dotProduct_two_outer_mulVec _ _ _ _ _ _ _ _ _
  · intro k l
    have := fun z => hw.comp (hs z)
    simp only [Function.comp_def] at this
    fun_prop

/-- `|∑ᵢ w(sᵢ)(u·zᵢ)(v·zᵢ)| ≤ ¼ ∑ᵢ ‖zᵢ‖² ‖u‖‖v‖`, from `0 ≤ w ≤ ¼` and Cauchy–Schwarz. -/
private theorem abs_sum_logitWeight_le {ι : Type*} [Fintype ι] (s : ι → ℝ)
    (z : ι → EuclideanSpace ℝ (Fin p)) (u v : EuclideanSpace ℝ (Fin p)) :
    |∑ i, logitWeight (s i) * (u.ofLp ⬝ᵥ (z i).ofLp) * (v.ofLp ⬝ᵥ (z i).ofLp)| ≤
      (∑ i, ‖z i‖ ^ 2) / 4 * (‖u‖ * ‖v‖) := by
  rw [Finset.sum_div, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul, abs_mul, abs_of_nonneg (logitWeight_nonneg _)]
  calc logitWeight (s i) * |u.ofLp ⬝ᵥ (z i).ofLp| * |v.ofLp ⬝ᵥ (z i).ofLp|
      ≤ 1 / 4 * (‖u‖ * ‖z i‖) * (‖v‖ * ‖z i‖) :=
        mul_le_mul (mul_le_mul (logitWeight_le _) (abs_dotProduct_le u (z i)) (abs_nonneg _)
          (by norm_num)) (abs_dotProduct_le v (z i)) (abs_nonneg _)
          (mul_nonneg (by norm_num) (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
    _ = ‖z i‖ ^ 2 / 4 * (‖u‖ * ‖v‖) := by ring

/-- The logistic discriminator is a discriminator when the features are measurable. -/
theorem isDisc_logitDisc {Xf : 𝒳 → EuclideanSpace ℝ (Fin p)} (hXf : Measurable Xf)
    (b : EuclideanSpace ℝ (Fin p)) : IsDisc (logitDisc Xf b) := by
  have h : Continuous fun z : EuclideanSpace ℝ (Fin p) => b.ofLp ⬝ᵥ z.ofLp :=
    continuous_const.dotProduct (PiLp.continuous_ofLp 2 _)
  exact ⟨continuous_sigmoid.measurable.comp (h.measurable.comp hXf),
    fun _ => ⟨Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩⟩

omit [MeasurableSpace 𝒳] in
/-- At a maximizer `a` of the sample criterion over logistic discriminators, the criterion
excess of `b` is the exact quadratic form `½ (b − a)'H̄(b − a)`. -/
theorem empCrit_logit_sub_of_isMax {n m : ℕ} (Xf : 𝒳 → EuclideanSpace ℝ (Fin p))
    (x : Fin n → 𝒳) (y : Fin m → 𝒳) {a : EuclideanSpace ℝ (Fin p)}
    (ha : ∀ b, empCrit (logitDisc Xf b) x y ≤ empCrit (logitDisc Xf a) x y)
    (b : EuclideanSpace ℝ (Fin p)) :
    empCrit (logitDisc Xf a) x y - empCrit (logitDisc Xf b) x y =
      quadForm (logitHess Xf x y a b) (b - a) / 2 := by
  have hline : ∀ (t : ℝ) (z : Fin p → ℝ),
      (a + t • (b - a)).ofLp ⬝ᵥ z = a.ofLp ⬝ᵥ z + t * ((b - a).ofLp ⬝ᵥ z) := fun t z => by
    rw [WithLp.ofLp_add, WithLp.ofLp_smul, add_dotProduct, smul_dotProduct, smul_eq_mul]
  set α : Fin n → ℝ := fun i => a.ofLp ⬝ᵥ (Xf (x i)).ofLp
  set β : Fin n → ℝ := fun i => (b - a).ofLp ⬝ᵥ (Xf (x i)).ofLp
  set γ : Fin m → ℝ := fun j => a.ofLp ⬝ᵥ (Xf (y j)).ofLp
  set δ : Fin m → ℝ := fun j => (b - a).ofLp ⬝ᵥ (Xf (y j)).ofLp
  set c : ℝ := (n : ℝ)⁻¹
  set d : ℝ := (m : ℝ)⁻¹
  set F : ℝ → ℝ := fun t => c * ∑ i, Real.log (Real.sigmoid (α i + t * β i)) * 1 +
    d * ∑ j, Real.log (1 - Real.sigmoid (γ j + t * δ j)) * 1
  set F' : ℝ → ℝ := fun t => c * ∑ i, (1 - Real.sigmoid (α i + t * β i)) * β i +
    d * ∑ j, -Real.sigmoid (γ j + t * δ j) * δ j
  set F'' : ℝ → ℝ := fun t => c * ∑ i, -logitWeight (α i + t * β i) * β i * β i +
    d * ∑ j, -logitWeight (γ j + t * δ j) * δ j * δ j
  have hcrit : ∀ t, empCrit (logitDisc Xf (a + t • (b - a))) x y = F t := fun t => by
    simp only [empCrit, logitDisc, hline, mul_one, F, α, β, γ, δ, c, d]
  have hF : ∀ t, HasDerivAt F (F' t) t := fun t =>
    ((hasDerivAt_sum_line hasDerivAt_log_sigmoid c α β (fun _ => 1) t).add
      (hasDerivAt_sum_line hasDerivAt_log_one_sub_sigmoid d γ δ (fun _ => 1) t)).congr_deriv
      (by simp only [mul_one, F'])
  have hF' : ∀ t, HasDerivAt F' (F'' t) t := fun t =>
    (hasDerivAt_sum_line (g := fun s => 1 - Real.sigmoid s)
      (fun s => HasDerivAt.const_sub 1 (Real.hasDerivAt_sigmoid s)) c α β β t).add
      (hasDerivAt_sum_line (g := fun s => -Real.sigmoid s)
        (fun s => HasDerivAt.neg (Real.hasDerivAt_sigmoid s)) d γ δ δ t)
  have hw := continuous_logitWeight
  have hc : Continuous F'' := by fun_prop
  have hmax : IsLocalMax F 0 := Filter.Eventually.of_forall fun t => by
    rw [← hcrit t, ← hcrit 0, zero_smul, add_zero]
    exact ha _
  have h0 : F' 0 = 0 := hmax.hasDerivAt_eq_zero (hF 0)
  have hT := taylor_unit hF hF' hc
  have e0 : empCrit (logitDisc Xf a) x y = F 0 := by rw [← hcrit 0, zero_smul, add_zero]
  have e1 : empCrit (logitDisc Xf b) x y = F 1 := by rw [← hcrit 1, one_smul, add_sub_cancel]
  have hd : F 0 - F 1 = -∫ t in (0 : ℝ)..1, (1 - t) * F'' t := by linarith
  rw [e0, e1, hd, quadForm, dotProduct_logitHess, ← intervalIntegral.integral_neg,
    ← intervalIntegral.integral_div]
  refine intervalIntegral.integral_congr fun t _ => ?_
  simp only [hline, F'', neg_mul, Finset.sum_neg_distrib]
  ring

omit [MeasurableSpace 𝒳] in
/-- `|u'H̄v| ≤ ¼ (n⁻¹ ∑ ‖X(xᵢ)‖² + m⁻¹ ∑ ‖X(yⱼ)‖²) ‖u‖‖v‖`. -/
theorem abs_dotProduct_logitHess_le {n m : ℕ} (Xf : 𝒳 → EuclideanSpace ℝ (Fin p))
    (x : Fin n → 𝒳) (y : Fin m → 𝒳) (a b u v : EuclideanSpace ℝ (Fin p)) :
    |u.ofLp ⬝ᵥ logitHess Xf x y a b *ᵥ v.ofLp| ≤
      ((n : ℝ)⁻¹ * ∑ i, ‖Xf (x i)‖ ^ 2 + (m : ℝ)⁻¹ * ∑ j, ‖Xf (y j)‖ ^ 2) / 4 *
        (‖u‖ * ‖v‖) := by
  have hw := continuous_logitWeight
  have hs : ∀ z : Fin p → ℝ, Continuous fun t : ℝ => (a + t • (b - a)).ofLp ⬝ᵥ z := fun z => by
    simp only [WithLp.ofLp_add, WithLp.ofLp_smul, add_dotProduct, smul_dotProduct, smul_eq_mul]
    fun_prop
  have hws := fun z => hw.comp (hs z)
  simp only [Function.comp_def] at hws
  have hc : 0 ≤ (n : ℝ)⁻¹ := by positivity
  have hd : 0 ≤ (m : ℝ)⁻¹ := by positivity
  set K := ((n : ℝ)⁻¹ * ∑ i, ‖Xf (x i)‖ ^ 2 + (m : ℝ)⁻¹ * ∑ j, ‖Xf (y j)‖ ^ 2) / 4 *
    (‖u‖ * ‖v‖)
  have hK : ∫ t in (0 : ℝ)..1, 2 * (1 - t) * K = K := by
    have h1 : ∫ t in (0 : ℝ)..1, (1 - t) = 1 / 2 := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const
        (continuous_id'.intervalIntegrable 0 1), integral_id]
      norm_num
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul, h1]
    ring
  rw [dotProduct_logitHess]
  refine (intervalIntegral.abs_integral_le_integral_abs zero_le_one).trans
    (le_of_le_of_eq (intervalIntegral.integral_mono_on zero_le_one
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
      (Continuous.intervalIntegrable (by fun_prop) 0 1) fun t ht => ?_) hK)
  have h2 : 0 ≤ 2 * (1 - t) := by linarith [ht.2]
  rw [abs_mul, abs_of_nonneg h2]
  refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) h2
  rw [abs_mul, abs_mul, abs_of_nonneg hc, abs_of_nonneg hd]
  refine (add_le_add
    (mul_le_mul_of_nonneg_left (abs_sum_logitWeight_le _ (fun i => Xf (x i)) u v) hc)
    (mul_le_mul_of_nonneg_left (abs_sum_logitWeight_le _ (fun j => Xf (y j)) u v) hd)).trans_eq ?_
  ring

/-- `log Λ` is 1-Lipschitz (its derivative `1 − Λ` lies in `(0, 1)`). -/
private theorem abs_log_sigmoid_sub_le (s t : ℝ) :
    |Real.log (Real.sigmoid s) - Real.log (Real.sigmoid t)| ≤ |s - t| := by
  have h := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s => Real.log (Real.sigmoid s)) (C := 1)
    (fun x _ => (hasDerivAt_log_sigmoid x).hasDerivWithinAt) (fun x _ => by
      rw [Real.norm_eq_abs, abs_of_pos (sub_pos.2 (Real.sigmoid_lt_one x))]
      linarith [Real.sigmoid_pos x]) (Set.mem_univ t) (Set.mem_univ s)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul] at h
  exact h

/-- `log(1 − Λ)` is 1-Lipschitz (its derivative `−Λ` lies in `(−1, 0)`). -/
private theorem abs_log_one_sub_sigmoid_sub_le (s t : ℝ) :
    |Real.log (1 - Real.sigmoid s) - Real.log (1 - Real.sigmoid t)| ≤ |s - t| := by
  have h := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun s => Real.log (1 - Real.sigmoid s)) (C := 1)
    (fun x _ => (hasDerivAt_log_one_sub_sigmoid x).hasDerivWithinAt) (fun x _ => by
      rw [Real.norm_eq_abs, abs_neg, abs_of_pos (Real.sigmoid_pos x)]
      exact (Real.sigmoid_lt_one x).le) (Set.mem_univ t) (Set.mem_univ s)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul] at h
  exact h

omit [MeasurableSpace 𝒳] in
/-- `|𝕄(Λ(a'X)) − 𝕄(Λ(b'X))| ≤ ‖a − b‖ (n⁻¹ ∑ ‖X(xᵢ)‖ + m⁻¹ ∑ ‖X(yⱼ)‖)`, since `log Λ` and
`log(1 − Λ)` are 1-Lipschitz. It needs no maximization. -/
private theorem abs_empCrit_logit_sub_le {n m : ℕ} (Xf : 𝒳 → EuclideanSpace ℝ (Fin p))
    (x : Fin n → 𝒳) (y : Fin m → 𝒳) (a b : EuclideanSpace ℝ (Fin p)) :
    |empCrit (logitDisc Xf a) x y - empCrit (logitDisc Xf b) x y| ≤
      ‖a - b‖ * ((n : ℝ)⁻¹ * ∑ i, ‖Xf (x i)‖ + (m : ℝ)⁻¹ * ∑ j, ‖Xf (y j)‖) := by
  have hd : ∀ z : EuclideanSpace ℝ (Fin p),
      |a.ofLp ⬝ᵥ z.ofLp - b.ofLp ⬝ᵥ z.ofLp| ≤ ‖a - b‖ * ‖z‖ := fun z => by
    rw [← sub_dotProduct, ← WithLp.ofLp_sub]
    exact abs_dotProduct_le _ _
  have hc : 0 ≤ (n : ℝ)⁻¹ := by positivity
  have hc' : 0 ≤ (m : ℝ)⁻¹ := by positivity
  have h1 : |∑ i, (Real.log (Real.sigmoid (a.ofLp ⬝ᵥ (Xf (x i)).ofLp)) -
      Real.log (Real.sigmoid (b.ofLp ⬝ᵥ (Xf (x i)).ofLp)))| ≤ ‖a - b‖ * ∑ i, ‖Xf (x i)‖ := by
    rw [Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ => (abs_log_sigmoid_sub_le _ _).trans (hd _))
  have h2 : |∑ j, (Real.log (1 - Real.sigmoid (a.ofLp ⬝ᵥ (Xf (y j)).ofLp)) -
      Real.log (1 - Real.sigmoid (b.ofLp ⬝ᵥ (Xf (y j)).ofLp)))| ≤
        ‖a - b‖ * ∑ j, ‖Xf (y j)‖ := by
    rw [Finset.mul_sum]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun j _ => (abs_log_one_sub_sigmoid_sub_le _ _).trans (hd _))
  have e : empCrit (logitDisc Xf a) x y - empCrit (logitDisc Xf b) x y =
      (n : ℝ)⁻¹ * ∑ i, (Real.log (Real.sigmoid (a.ofLp ⬝ᵥ (Xf (x i)).ofLp)) -
        Real.log (Real.sigmoid (b.ofLp ⬝ᵥ (Xf (x i)).ofLp))) +
      (m : ℝ)⁻¹ * ∑ j, (Real.log (1 - Real.sigmoid (a.ofLp ⬝ᵥ (Xf (y j)).ofLp)) -
        Real.log (1 - Real.sigmoid (b.ofLp ⬝ᵥ (Xf (y j)).ofLp))) := by
    simp only [empCrit, logitDisc, Finset.sum_sub_distrib]
    ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hc, abs_of_nonneg hc']
  have := mul_le_mul_of_nonneg_left h1 hc
  have := mul_le_mul_of_nonneg_left h2 hc'
  linarith

/-- `c ∑ ‖zᵢ‖ ≤ ½ + (c ∑ ‖zᵢ‖²)/2` when `0 ≤ c` and `c · #ι ≤ 1`, from `‖z‖ ≤ (1 + ‖z‖²)/2`. -/
private theorem mul_sum_norm_le {ι : Type*} [Fintype ι] {c : ℝ} (hc : 0 ≤ c)
    (hcn : c * (Fintype.card ι : ℝ) ≤ 1) (z : ι → EuclideanSpace ℝ (Fin p)) :
    c * ∑ i, ‖z i‖ ≤ 1 / 2 + (c * ∑ i, ‖z i‖ ^ 2) / 2 := by
  have h : ∑ i, ‖z i‖ ≤ ∑ i, (1 + ‖z i‖ ^ 2) / 2 := Finset.sum_le_sum fun i _ => by
    nlinarith [sq_nonneg (‖z i‖ - 1)]
  rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one] at h
  calc c * ∑ i, ‖z i‖ ≤ c * (((Fintype.card ι : ℝ) + ∑ i, ‖z i‖ ^ 2) / 2) :=
        mul_le_mul_of_nonneg_left h hc
    _ = c * (Fintype.card ι : ℝ) / 2 + (c * ∑ i, ‖z i‖ ^ 2) / 2 := by ring
    _ ≤ 1 / 2 + (c * ∑ i, ‖z i‖ ^ 2) / 2 := by linarith

/-- `n⁻¹ n ≤ 1`, also at `n = 0`. -/
private theorem inv_mul_natCast_le_one (n : ℕ) : (n : ℝ)⁻¹ * (Fintype.card (Fin n) : ℝ) ≤ 1 := by
  rw [Fintype.card_fin]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [inv_mul_cancel₀ (Nat.cast_ne_zero.2 hn.ne')]

omit [MeasurableSpace 𝒳] in
/-- With no maximization: if `n⁻¹ ∑ ‖X(xᵢ)‖² + m⁻¹ ∑ ‖X(yⱼ)‖² ≤ K` and `√n ‖a − b‖ ≤ U`, then
`n |𝕄(Λ(a'X)) − 𝕄(Λ(b'X))| ≤ √n U (1 + K/2)`. -/
private theorem natCast_mul_abs_empCrit_logit_sub_le {n m : ℕ}
    (Xf : 𝒳 → EuclideanSpace ℝ (Fin p)) (x : Fin n → 𝒳) (y : Fin m → 𝒳)
    {a b : EuclideanSpace ℝ (Fin p)} {K U : ℝ}
    (hK : (n : ℝ)⁻¹ * ∑ i, ‖Xf (x i)‖ ^ 2 + (m : ℝ)⁻¹ * ∑ j, ‖Xf (y j)‖ ^ 2 ≤ K)
    (hU : Real.sqrt n * ‖a - b‖ ≤ U) :
    (n : ℝ) * |empCrit (logitDisc Xf a) x y - empCrit (logitDisc Xf b) x y| ≤
      Real.sqrt n * (U * (1 + K / 2)) := by
  have hA := mul_sum_norm_le (inv_nonneg.2 (Nat.cast_nonneg n)) (inv_mul_natCast_le_one n)
    fun i => Xf (x i)
  have hB := mul_sum_norm_le (inv_nonneg.2 (Nat.cast_nonneg m)) (inv_mul_natCast_le_one m)
    fun j => Xf (y j)
  have hL : (n : ℝ)⁻¹ * ∑ i, ‖Xf (x i)‖ + (m : ℝ)⁻¹ * ∑ j, ‖Xf (y j)‖ ≤ 1 + K / 2 := by
    linarith
  have hL0 : 0 ≤ (n : ℝ)⁻¹ * ∑ i, ‖Xf (x i)‖ + (m : ℝ)⁻¹ * ∑ j, ‖Xf (y j)‖ := by positivity
  have hs := Real.sqrt_nonneg (n : ℝ)
  have hU0 : 0 ≤ U := (mul_nonneg hs (norm_nonneg _)).trans hU
  calc (n : ℝ) * |empCrit (logitDisc Xf a) x y - empCrit (logitDisc Xf b) x y|
      ≤ n * (‖a - b‖ * ((n : ℝ)⁻¹ * ∑ i, ‖Xf (x i)‖ + (m : ℝ)⁻¹ * ∑ j, ‖Xf (y j)‖)) :=
        mul_le_mul_of_nonneg_left (abs_empCrit_logit_sub_le Xf x y a b) (Nat.cast_nonneg n)
    _ = (Real.sqrt n * Real.sqrt n) *
          (‖a - b‖ * ((n : ℝ)⁻¹ * ∑ i, ‖Xf (x i)‖ + (m : ℝ)⁻¹ * ∑ j, ‖Xf (y j)‖)) := by
        rw [Real.mul_self_sqrt (Nat.cast_nonneg _)]
    _ = Real.sqrt n * ((Real.sqrt n * ‖a - b‖) *
          ((n : ℝ)⁻¹ * ∑ i, ‖Xf (x i)‖ + (m : ℝ)⁻¹ * ∑ j, ‖Xf (y j)‖)) := by ring
    _ ≤ Real.sqrt n * (U * (1 + K / 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hU hL hL0 hU0) hs

/-- On the event where `θ̂` lies in the ball: with `x = λ_θ − λ̂_θ`, `y = λ_θ̂ − λ̂_θ̂`,
`|u'Hv| ≤ K/4 ‖u‖‖v‖`, `s‖x‖, s‖y‖ ≤ U`, `s‖x − y‖ ≤ W_e`, and `|y'(H − H')y| ≤ W_H ‖y‖²`,
`s² (x'Hx − y'H'y)/2 ≤ K U W_e⁺/4 + U² W_H⁺/2`. -/
private theorem orth_good {H H' : Matrix (Fin p) (Fin p) ℝ} {x y : EuclideanSpace ℝ (Fin p)}
    {s K U We WH : ℝ} (hs : 0 ≤ s) (hK : 0 ≤ K)
    (hH : ∀ u v : EuclideanSpace ℝ (Fin p), |u.ofLp ⬝ᵥ H *ᵥ v.ofLp| ≤ K / 4 * (‖u‖ * ‖v‖))
    (hx : s * ‖x‖ ≤ U) (hy : s * ‖y‖ ≤ U) (hxy : s * ‖x - y‖ ≤ We)
    (hHH : |quadForm H y - quadForm H' y| ≤ WH * ‖y‖ ^ 2) :
    s ^ 2 * (quadForm H x / 2 - quadForm H' y / 2) ≤
      K * (U * (max We 0 / 4)) + U * (U * (max WH 0 / 2)) := by
  have hdec : quadForm H x - quadForm H y =
      (x - y).ofLp ⬝ᵥ H *ᵥ x.ofLp + y.ofLp ⬝ᵥ H *ᵥ (x - y).ofLp := by
    simp only [quadForm, WithLp.ofLp_sub, sub_dotProduct, mulVec_sub, dotProduct_sub]
    ring
  have ha0 : 0 ≤ s * ‖x - y‖ := mul_nonneg hs (norm_nonneg _)
  have hb0 : 0 ≤ s * ‖x‖ := mul_nonneg hs (norm_nonneg _)
  have hc0 : 0 ≤ s * ‖y‖ := mul_nonneg hs (norm_nonneg _)
  have hU0 : 0 ≤ U := hb0.trans hx
  have hWe : s * ‖x - y‖ ≤ max We 0 := hxy.trans (le_max_left _ _)
  have hWe0 := le_max_right We 0
  have hWH0 := le_max_right WH 0
  have hK4 : 0 ≤ K / 4 := by linarith
  have hs2 : 0 ≤ s ^ 2 := sq_nonneg s
  have e1 : s ^ 2 * |(x - y).ofLp ⬝ᵥ H *ᵥ x.ofLp| ≤ K / 4 * (max We 0 * U) :=
    calc _ ≤ s ^ 2 * (K / 4 * (‖x - y‖ * ‖x‖)) := mul_le_mul_of_nonneg_left (hH _ _) hs2
      _ = K / 4 * ((s * ‖x - y‖) * (s * ‖x‖)) := by ring
      _ ≤ K / 4 * (max We 0 * U) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hWe hx hb0 hWe0) hK4
  have e2 : s ^ 2 * |y.ofLp ⬝ᵥ H *ᵥ (x - y).ofLp| ≤ K / 4 * (U * max We 0) :=
    calc _ ≤ s ^ 2 * (K / 4 * (‖y‖ * ‖x - y‖)) := mul_le_mul_of_nonneg_left (hH _ _) hs2
      _ = K / 4 * ((s * ‖y‖) * (s * ‖x - y‖)) := by ring
      _ ≤ K / 4 * (U * max We 0) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hy hWe ha0 hU0) hK4
  have e3 : s ^ 2 * |quadForm H y - quadForm H' y| ≤ max WH 0 * (U * U) :=
    calc _ ≤ s ^ 2 * (WH * ‖y‖ ^ 2) := mul_le_mul_of_nonneg_left hHH hs2
      _ = WH * ((s * ‖y‖) * (s * ‖y‖)) := by ring
      _ ≤ max WH 0 * ((s * ‖y‖) * (s * ‖y‖)) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg hc0 hc0)
      _ ≤ max WH 0 * (U * U) := mul_le_mul_of_nonneg_left (mul_le_mul hy hy hc0 hU0) hWH0
  have f1 := mul_le_mul_of_nonneg_left (le_abs_self ((x - y).ofLp ⬝ᵥ H *ᵥ x.ofLp)) hs2
  have f2 := mul_le_mul_of_nonneg_left (le_abs_self (y.ofLp ⬝ᵥ H *ᵥ (x - y).ofLp)) hs2
  have f3 := mul_le_mul_of_nonneg_left (le_abs_self (quadForm H y - quadForm H' y)) hs2
  have hq : s ^ 2 * (quadForm H x / 2 - quadForm H' y / 2) =
      (s ^ 2 * ((x - y).ofLp ⬝ᵥ H *ᵥ x.ofLp) + s ^ 2 * (y.ofLp ⬝ᵥ H *ᵥ (x - y).ofLp) +
        s ^ 2 * (quadForm H y - quadForm H' y)) / 2 := by
    linear_combination (s ^ 2 / 2) * hdec
  rw [hq]
  linarith

/-- Off that event: `|u'Hv| ≤ K/4 ‖u‖‖v‖`, `s‖x‖ ≤ U`, and `y'H'y ≥ 0` give
`s² (x'Hx − y'H'y)/2 ≤ K U²/8`. -/
private theorem orth_bad {H H' : Matrix (Fin p) (Fin p) ℝ} {x y : EuclideanSpace ℝ (Fin p)}
    {s K U : ℝ} (hs : 0 ≤ s) (hK : 0 ≤ K)
    (hH : ∀ u v : EuclideanSpace ℝ (Fin p), |u.ofLp ⬝ᵥ H *ᵥ v.ofLp| ≤ K / 4 * (‖u‖ * ‖v‖))
    (hx : s * ‖x‖ ≤ U) (hQ : 0 ≤ quadForm H' y) :
    s ^ 2 * (quadForm H x / 2 - quadForm H' y / 2) ≤ K * U ^ 2 / 8 := by
  have hb0 : 0 ≤ s * ‖x‖ := mul_nonneg hs (norm_nonneg _)
  have h1 : quadForm H x ≤ K / 4 * (‖x‖ * ‖x‖) := (le_abs_self _).trans (hH x x)
  have hs2 : 0 ≤ s ^ 2 := sq_nonneg s
  calc s ^ 2 * (quadForm H x / 2 - quadForm H' y / 2)
      ≤ s ^ 2 * (K / 4 * (‖x‖ * ‖x‖) / 2) := mul_le_mul_of_nonneg_left (by linarith) hs2
    _ = K / 4 * ((s * ‖x‖) * (s * ‖x‖)) / 2 := by ring
    _ ≤ K / 4 * (U * U) / 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul hx hx hb0 (hb0.trans hx)) (by linarith)) (by norm_num)
    _ = K * U ^ 2 / 8 := by ring

/-- `|max r 0 / c| ≤ |r|` for `c ≥ 1`. -/
private theorem abs_max_zero_div_le (r : ℝ) {c : ℝ} (hc : 1 ≤ c) : |max r 0 / c| ≤ |r| := by
  rw [abs_div, abs_of_pos (zero_lt_one.trans_le hc)]
  exact (div_le_self (abs_nonneg _) hc).trans (EmpiricalProcess.abs_max_zero_le r)

end Adversarial

universe u v w

namespace Adversarial

open MeasureTheory Set Filter Topology Matrix
open EmpiricalProcess.MEstimators (BoundedOuterProb TendstoZeroOuterProb)

section OuterAlgebra

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}

/-- `|Xₙ| ≤ |Yₙ|` eventually and `Yₙ = o*_P(1)` give `Xₙ = o*_P(1)`. -/
private theorem tendstoZeroOuterProb_of_abs_le {X Y : ∀ n, Ω n → ℝ}
    (hY : TendstoZeroOuterProb μ Y) (h : ∀ᶠ n in atTop, ∀ ω, |X n ω| ≤ |Y n ω|) :
    TendstoZeroOuterProb μ X := fun ε hε =>
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hY ε hε)
    (Eventually.of_forall fun _ => zero_le)
    (h.mono fun n hn => measure_mono fun ω hω =>
      (show ε < |Y n ω| from (show ε < |X n ω| from hω).trans_le (hn ω)))

/-- `o*_P(1) + o*_P(1) = o*_P(1)`. -/
private theorem tendstoZeroOuterProb_add {X Y : ∀ n, Ω n → ℝ}
    (hX : TendstoZeroOuterProb μ X) (hY : TendstoZeroOuterProb μ Y) :
    TendstoZeroOuterProb μ fun n ω => X n ω + Y n ω := fun ε hε => by
  have hs : ∀ n, {ω | ε < |X n ω + Y n ω|} ⊆ {ω | ε / 2 < |X n ω|} ∪ {ω | ε / 2 < |Y n ω|} :=
    fun n ω hω => by
      have hω : ε < |X n ω + Y n ω| := hω
      by_contra h
      simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at h
      linarith [abs_add_le (X n ω) (Y n ω)]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using (hX _ (half_pos hε)).add (hY _ (half_pos hε))) (fun _ => zero_le)
    fun n => (measure_mono (hs n)).trans (measure_union_le _ _)

/-- `O*_P(1) · o*_P(1) = o*_P(1)`. -/
private theorem tendstoZeroOuterProb_mul {X Y : ∀ n, Ω n → ℝ}
    (hX : BoundedOuterProb μ X) (hY : TendstoZeroOuterProb μ Y) :
    TendstoZeroOuterProb μ fun n ω => X n ω * Y n ω := fun ε hε => by
  refine ENNReal.tendsto_nhds_zero.2 fun e he => ?_
  obtain ⟨r, -, hr0, hre⟩ := ENNReal.lt_iff_exists_real_btwn.1 he
  obtain ⟨K, hK⟩ := hX r (ENNReal.ofReal_pos.1 hr0)
  have hK1 : 0 < |K| + 1 := by positivity
  have hY' := (hY (ε / (|K| + 1)) (div_pos hε hK1)).eventually_lt_const (tsub_pos_of_lt hre)
  filter_upwards [hK, hY'] with n hn hn'
  have hs : {ω | ε < |X n ω * Y n ω|} ⊆
      {ω | K < |X n ω|} ∪ {ω | ε / (|K| + 1) < |Y n ω|} := fun ω hω => by
    have hω : ε < |X n ω * Y n ω| := hω
    by_contra h
    simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at h
    rw [abs_mul] at hω
    have h1 : |X n ω| * |Y n ω| ≤ |K| * (ε / (|K| + 1)) :=
      mul_le_mul (h.1.trans (le_abs_self K)) h.2 (abs_nonneg _) (abs_nonneg _)
    have h2 : |K| * (ε / (|K| + 1)) < ε :=
      calc |K| * (ε / (|K| + 1)) = ε * (|K| / (|K| + 1)) := by ring
        _ < ε * 1 := mul_lt_mul_of_pos_left ((div_lt_one hK1).2 (by linarith)) hε
        _ = ε := mul_one ε
    linarith
  calc μ n {ω | ε < |X n ω * Y n ω|}
      ≤ μ n {ω | K < |X n ω|} + μ n {ω | ε / (|K| + 1) < |Y n ω|} :=
        (measure_mono hs).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal r + (e - ENNReal.ofReal r) := add_le_add hn hn'.le
    _ = e := add_tsub_cancel_of_le hre.le

/-- `Xₙ 1_{Aₙ} = o*_P(1)` when `P*(Aₙ) → 0`, whatever `Xₙ`. -/
private theorem tendstoZeroOuterProb_indicator {A : ∀ n, Set (Ω n)}
    (hA : Tendsto (fun n => μ n (A n)) atTop (𝓝 0)) (X : ∀ n, Ω n → ℝ) :
    TendstoZeroOuterProb μ fun n => (A n).indicator (X n) := fun ε hε =>
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hA (fun _ => zero_le) fun n =>
    measure_mono fun ω hω => by
      by_contra h
      have hω : ε < |(A n).indicator (X n) ω| := hω
      rw [Set.indicator_of_notMem h, abs_zero] at hω
      linarith

end OuterAlgebra

/-- The diagonal step: if `P*(fₙ > ε) → 0` for every `ε > 0`, then `P*(fₙ ≥ ηₙ) → 0` for some
deterministic `ηₙ → 0`. With `P*(fₙ > 1/(k+1)) ≤ 1/(k+1)` for `n ≥ N k`, take
`ηₙ = 2/(kₙ+1)` with `kₙ` the largest `k ≤ n` with `N k ≤ n`. -/
private theorem exists_tendsto_measure_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {f : ℕ → Ω → ℝ} (hf : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ {ω | ε < f n ω}) atTop (𝓝 0)) :
    ∃ η : ℕ → ℝ, Tendsto η atTop (𝓝 0) ∧
      Tendsto (fun n => μ {ω | η n ≤ f n ω}) atTop (𝓝 0) := by
  have hN : ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N,
      μ {ω | 1 / ((k : ℝ) + 1) < f n ω} ≤ ENNReal.ofReal (1 / ((k : ℝ) + 1)) := fun k =>
    eventually_atTop.1 (((hf _ Nat.one_div_pos_of_nat).eventually_lt_const
      (ENNReal.ofReal_pos.2 Nat.one_div_pos_of_nat)).mono fun _ h => h.le)
  choose N hN using hN
  set k : ℕ → ℕ := fun n => Nat.findGreatest (fun j => N j ≤ n) n
  have hk : Tendsto k atTop atTop := tendsto_atTop.2 fun j => eventually_atTop.2
    ⟨max j (N j), fun n hn => Nat.le_findGreatest (le_of_max_le_left hn) (le_of_max_le_right hn)⟩
  have hspec : ∀ n ≥ N 0, N (k n) ≤ n := fun n hn =>
    Nat.findGreatest_spec (P := fun j => N j ≤ n) (Nat.zero_le n) hn
  have hinv : Tendsto (fun n => 1 / ((k n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hk
  refine ⟨fun n => 2 * (1 / ((k n : ℝ) + 1)), by simpa using hinv.const_mul 2, ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (h := fun n => ENNReal.ofReal (1 / ((k n : ℝ) + 1)))
    (by simpa using ENNReal.tendsto_ofReal hinv)
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_ge_atTop (N 0)] with n hn
  refine le_trans (measure_mono fun ω hω => ?_) (hN (k n) n (hspec n hn))
  have hω : 2 * (1 / ((k n : ℝ) + 1)) ≤ f n ω := hω
  have h0 : 0 < 1 / ((k n : ℝ) + 1) := Nat.one_div_pos_of_nat
  show 1 / ((k n : ℝ) + 1) < f n ω
  linarith

namespace Setting

variable {Ω : Type u} {𝒳 𝒵 : Type v} {Θ : Type w} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
  [MeasurableSpace 𝒵] (S : Setting Ω 𝒳 𝒵 Θ)

/-- `H̄` on the first `n` actual and `m n` synthetic observations at `θ`, as `sampleCrit`. -/
noncomputable def sampleLogitHess {p : ℕ} (Xf : 𝒳 → EuclideanSpace ℝ (Fin p)) (n : ℕ) (θ : Θ)
    (a b : EuclideanSpace ℝ (Fin p)) (ω : Ω) : Matrix (Fin p) (Fin p) ℝ :=
  logitHess Xf (fun i : Fin n => S.X i ω) (fun j : Fin (S.m n) => S.T θ (S.Z j ω)) a b

/-- **Assumption 3 for the logistic discriminator** (Section 4.2.1), conditional on: `hmax`,
`λ̂_θ` is an exact maximizer of the sample criterion off an event of vanishing probability (the
paper's condition 4 read with probability tending to one; it fails on separable samples);
consistency; near-minimization on a ball `G_n` with `η_n√n → ∞`; a second-moment bound on the
features; the rate `√n (λ̂_θ − λ_θ) = O*_P(1)` uniformly in `θ`; and the stochastic equicontinuity
of `√n (λ̂_θ − λ_θ)` and of `H̄` over shrinking balls.

`hmax`, `hmom`, and `hrate` quantify over every `θ ∈ Θ`, as the paper's `sup_θ` does, so the theorem
is non-vacuous only when `Θ` (or the range of `T`) is effectively bounded. With `Θ = ℝ` and a
location-type `T θ z = z + θ`, some `θ` separates the samples at every `ω` (so `B n = Ω`) and
`hmom`'s constant fails. The examples here (`Θ = [−1, 1]`, a clamped `T`) are unaffected.
Localizing the three hypotheses to a fixed Hellinger ball is possible (the `θ̂` terms on `A n` and
`B n` depend only on `(n, ω)`) and is not done here. -/
theorem nearMinOrth_logit {p : ℕ} {Xf : 𝒳 → EuclideanSpace ℝ (Fin p)} (θ₀ : Θ)
    {lam : Θ → EuclideanSpace ℝ (Fin p)} {lamhat : ℕ → Ω → Θ → EuclideanSpace ℝ (Fin p)}
    {θhat : ℕ → Ω → Θ}
    (hmax : ∃ B : ℕ → Set Ω, Tendsto (fun n => S.μ (B n)) atTop (𝓝 0) ∧
      ∀ n ω, ω ∉ B n → ∀ θ b, S.sampleCrit n θ (logitDisc Xf b) ω ≤
        S.sampleCrit n θ (logitDisc Xf (lamhat n ω θ)) ω)
    (hcons : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => S.μ {ω | ε <
      hellDist (S.model (θhat n ω)) (S.model θ₀)}) atTop (𝓝 0))
    (hnear : ∃ η : ℕ → ℝ, Tendsto (fun n => η n * Real.sqrt n) atTop atTop ∧
      ∃ R : ℕ → Ω → ℝ, TendstoZeroOuterProb (fun _ => S.μ) (fun n ω => n * R n ω) ∧
        ∀ n ω θ, hellDist (S.model θ) (S.model θ₀) < η n →
          S.sampleCrit n (θhat n ω) (logitDisc Xf (lamhat n ω (θhat n ω))) ω ≤
            S.sampleCrit n θ (logitDisc Xf (lamhat n ω θ)) ω + R n ω)
    (hmom : ∃ K : ℕ → Ω → ℝ, BoundedOuterProb (fun _ => S.μ) K ∧ ∀ (n : ℕ) ω θ,
      (n : ℝ)⁻¹ * ∑ i : Fin n, ‖Xf (S.X i ω)‖ ^ 2 +
        (S.m n : ℝ)⁻¹ * ∑ j : Fin (S.m n), ‖Xf (S.T θ (S.Z j ω))‖ ^ 2 ≤ K n ω)
    (hrate : ∃ U : ℕ → Ω → ℝ, BoundedOuterProb (fun _ => S.μ) U ∧
      ∀ (n : ℕ) ω θ, Real.sqrt n * ‖lamhat n ω θ - lam θ‖ ≤ U n ω)
    (hequi : ∀ η : ℕ → ℝ, Tendsto η atTop (𝓝 0) → ∃ W : ℕ → Ω → ℝ,
      TendstoZeroOuterProb (fun _ => S.μ) W ∧ ∀ n ω θ θ',
        hellDist (S.model θ) (S.model θ₀) < η n → hellDist (S.model θ') (S.model θ₀) < η n →
          Real.sqrt n * ‖(lamhat n ω θ - lam θ) - (lamhat n ω θ' - lam θ')‖ ≤ W n ω)
    (hhess : ∀ η : ℕ → ℝ, Tendsto η atTop (𝓝 0) → ∃ W : ℕ → Ω → ℝ,
      TendstoZeroOuterProb (fun _ => S.μ) W ∧ ∀ n ω θ θ' v,
        hellDist (S.model θ) (S.model θ₀) < η n → hellDist (S.model θ') (S.model θ₀) < η n →
          |quadForm (S.sampleLogitHess Xf n θ (lamhat n ω θ) (lam θ) ω) v -
            quadForm (S.sampleLogitHess Xf n θ' (lamhat n ω θ') (lam θ') ω) v| ≤
              W n ω * ‖v‖ ^ 2) :
    S.NearMinOrth θ₀ (fun θ => logitDisc Xf (lam θ)) (fun n ω θ => logitDisc Xf (lamhat n ω θ))
      θhat := by
  obtain ⟨η₀, hη₀, R₀, hR₀, hnear₀⟩ := hnear
  obtain ⟨K, hK, hKle⟩ := hmom
  obtain ⟨U, hU, hUle⟩ := hrate
  obtain ⟨B, hB, hmaxB⟩ := hmax
  obtain ⟨ηc, hηc, hbad⟩ := exists_tendsto_measure_le S.μ hcons
  -- `η_e = max(η_c, n^{−1/4})`: `η_e → 0`, and `θ̂ ∈ ball(η_e)` with probability `→ 1`.
  have hq : Tendsto (fun n : ℕ => (Real.sqrt (Real.sqrt n))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
  obtain ⟨ηe, hηe, hηc_le, hq_le⟩ : ∃ ηe : ℕ → ℝ, Tendsto ηe atTop (𝓝 0) ∧
      (∀ n, ηc n ≤ ηe n) ∧ ∀ n : ℕ, (Real.sqrt (Real.sqrt n))⁻¹ ≤ ηe n :=
    ⟨fun n => max (ηc n) (Real.sqrt (Real.sqrt n))⁻¹, by simpa using hηc.max hq,
      fun _ => le_max_left _ _, fun _ => le_max_right _ _⟩
  obtain ⟨We, hWe, hWele⟩ := hequi ηe hηe
  obtain ⟨WH, hWH, hWHle⟩ := hhess ηe hηe
  obtain ⟨A, hA_def⟩ : ∃ A : ℕ → Set Ω,
      A = fun n => {ω | ηe n ≤ hellDist (S.model (θhat n ω)) (S.model θ₀)} := ⟨_, rfl⟩
  have hA : Tendsto (fun n => S.μ (A n)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbad
      (fun _ => zero_le) fun n => measure_mono fun ω hω => ?_
    rw [hA_def] at hω
    exact (hηc_le n).trans hω
  -- `n R_orth`: the two terms on `θ̂ ∈ ball(η_e)`, the one off it, and the one on `B n`.
  obtain ⟨X, hX_def⟩ : ∃ X : ℕ → Ω → ℝ, X = fun n ω =>
      K n ω * (U n ω * (max (We n ω) 0 / 4)) + U n ω * (U n ω * (max (WH n ω) 0 / 2)) +
        (A n).indicator (fun ω => K n ω * U n ω ^ 2 / 8) ω +
        (B n).indicator (fun ω => 2 * (Real.sqrt n * (U n ω * (1 + K n ω / 2)))) ω := ⟨_, rfl⟩
  have hX : TendstoZeroOuterProb (fun _ => S.μ) X := by
    have hWe' : TendstoZeroOuterProb (fun _ => S.μ) fun n ω => max (We n ω) 0 / 4 :=
      tendstoZeroOuterProb_of_abs_le hWe
        (Eventually.of_forall fun _ _ => abs_max_zero_div_le _ (by norm_num))
    have hWH' : TendstoZeroOuterProb (fun _ => S.μ) fun n ω => max (WH n ω) 0 / 2 :=
      tendstoZeroOuterProb_of_abs_le hWH
        (Eventually.of_forall fun _ _ => abs_max_zero_div_le _ (by norm_num))
    rw [hX_def]
    exact tendstoZeroOuterProb_add (tendstoZeroOuterProb_add (tendstoZeroOuterProb_add
      (tendstoZeroOuterProb_mul hK (tendstoZeroOuterProb_mul hU hWe'))
      (tendstoZeroOuterProb_mul hU (tendstoZeroOuterProb_mul hU hWH')))
      (tendstoZeroOuterProb_indicator hA fun n ω => K n ω * U n ω ^ 2 / 8))
      (tendstoZeroOuterProb_indicator hB fun n ω => 2 * (Real.sqrt n * (U n ω * (1 + K n ω / 2))))
  -- `η = min(η₀, η_e)`, and `η 0 = 0` (an empty ball).
  obtain ⟨η, hη0, hηn⟩ : ∃ η : ℕ → ℝ, η 0 = 0 ∧ ∀ n, n ≠ 0 → η n = min (η₀ n) (ηe n) :=
    ⟨fun n => if n = 0 then 0 else min (η₀ n) (ηe n), by simp, fun _ hn => by simp [hn]⟩
  refine ⟨η, ?_, fun n ω => max (R₀ n ω) 0 + (n : ℝ)⁻¹ * X n ω, ?_, fun n ω θ hθ => ?_⟩
  · -- `η √n → ∞`, since `n^{−1/4} √n = n^{1/4}`.
    have h1 : Tendsto (fun n : ℕ => Real.sqrt (Real.sqrt n)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [hη₀.eventually_ge_atTop b, h1.eventually_ge_atTop b, eventually_gt_atTop 0]
      with n hn1 hn2 hn0
    have hs : 0 < Real.sqrt (Real.sqrt n) :=
      Real.sqrt_pos.2 (Real.sqrt_pos.2 (Nat.cast_pos.2 hn0))
    have h2 : Real.sqrt (Real.sqrt n) ≤ ηe n * Real.sqrt n :=
      calc Real.sqrt (Real.sqrt n)
          = (Real.sqrt (Real.sqrt n))⁻¹ * (Real.sqrt (Real.sqrt n) * Real.sqrt (Real.sqrt n)) := by
            rw [← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul]
        _ = (Real.sqrt (Real.sqrt n))⁻¹ * Real.sqrt n := by
            rw [Real.mul_self_sqrt (Real.sqrt_nonneg _)]
        _ ≤ ηe n * Real.sqrt n := mul_le_mul_of_nonneg_right (hq_le n) (Real.sqrt_nonneg _)
    rw [hηn n hn0.ne', min_mul_of_nonneg _ _ (Real.sqrt_nonneg _)]
    exact le_min hn1 (hn2.trans h2)
  · -- `n R = n max(R₀, 0) + n R_orth` for `n ≥ 1`.
    have hR' : TendstoZeroOuterProb (fun _ => S.μ) fun n ω =>
        (n : ℝ) * max (R₀ n ω) 0 :=
      tendstoZeroOuterProb_of_abs_le hR₀ (Eventually.of_forall fun n ω => by
        rw [abs_mul, abs_mul]
        exact mul_le_mul_of_nonneg_left (EmpiricalProcess.abs_max_zero_le _) (abs_nonneg _))
    refine tendstoZeroOuterProb_of_abs_le (tendstoZeroOuterProb_add hR' hX) ?_
    filter_upwards [eventually_gt_atTop 0] with n hn ω
    rw [mul_add, mul_inv_cancel_left₀ (Nat.cast_ne_zero.2 hn.ne')]
  · have hn0 : n ≠ 0 := by
      rintro rfl
      rw [hη0] at hθ
      exact (hellDist_nonneg _ _).not_gt hθ
    rw [hηn n hn0, lt_min_iff] at hθ
    obtain ⟨hθ₀, hθe⟩ := hθ
    have hK0 : 0 ≤ K n ω := (by positivity : (0 : ℝ) ≤ (n : ℝ)⁻¹ * ∑ i : Fin n,
      ‖Xf (S.X i ω)‖ ^ 2 + (S.m n : ℝ)⁻¹ * ∑ j : Fin (S.m n),
        ‖Xf (S.T θ (S.Z j ω))‖ ^ 2).trans (hKle n ω θ)
    have hU0 : 0 ≤ U n ω :=
      (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)).trans (hUle n ω θ)
    have hg0 : 0 ≤ K n ω * (U n ω * (max (We n ω) 0 / 4)) + U n ω * (U n ω *
        (max (WH n ω) 0 / 2)) :=
      add_nonneg (mul_nonneg hK0 (mul_nonneg hU0 (div_nonneg (le_max_right _ _) (by norm_num))))
        (mul_nonneg hU0 (mul_nonneg hU0 (div_nonneg (le_max_right _ _) (by norm_num))))
    have hb0 : 0 ≤ K n ω * U n ω ^ 2 / 8 := div_nonneg (mul_nonneg hK0 (sq_nonneg _)) (by norm_num)
    have hX0 : 0 ≤ X n ω := by
      simp only [hX_def]
      have hB0 : 0 ≤ 2 * (Real.sqrt n * (U n ω * (1 + K n ω / 2))) := by
        have := Real.sqrt_nonneg (n : ℝ)
        have : 0 ≤ 1 + K n ω / 2 := by linarith
        positivity
      exact add_nonneg (add_nonneg hg0 (Set.indicator_apply_nonneg fun _ => hb0))
        (Set.indicator_apply_nonneg fun _ => hB0)
    beta_reduce
    refine ⟨(hnear₀ n ω θ hθ₀).trans ?_, ?_⟩
    · have := le_max_left (R₀ n ω) 0
      have := mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg (α := ℝ) n)) hX0
      linarith
    · set θ' := θhat n ω
      obtain ⟨d, hd⟩ : ∃ d : Θ → ℝ, d = fun θ => S.sampleCrit n θ (logitDisc Xf (lamhat n ω θ)) ω -
          S.sampleCrit n θ (logitDisc Xf (lam θ)) ω := ⟨_, rfl⟩
      have hsq : Real.sqrt (n : ℝ) ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
      have key : (n : ℝ) * (d θ - d θ') ≤ X n ω := by
        simp only [hX_def]
        by_cases hωB : ω ∈ B n
        · -- on `B n` (no maximizer): the Lipschitz bound `n |Δ| ≤ √n U (1 + K/2)` at `θ`, `θ̂`.
          rw [Set.indicator_of_mem hωB]
          have h1 : (n : ℝ) * |d θ| ≤ Real.sqrt n * (U n ω * (1 + K n ω / 2)) := by
            rw [hd]
            exact natCast_mul_abs_empCrit_logit_sub_le Xf _ _ (hKle n ω θ) (hUle n ω θ)
          have h2 : (n : ℝ) * |d θ'| ≤ Real.sqrt n * (U n ω * (1 + K n ω / 2)) := by
            rw [hd]
            exact natCast_mul_abs_empCrit_logit_sub_le Xf _ _ (hKle n ω θ') (hUle n ω θ')
          have h3 := mul_le_mul_of_nonneg_left (le_abs_self (d θ)) (Nat.cast_nonneg (α := ℝ) n)
          have h4 := mul_le_mul_of_nonneg_left (neg_abs_le (d θ')) (Nat.cast_nonneg (α := ℝ) n)
          have h5 : 0 ≤ (A n).indicator (fun ω => K n ω * U n ω ^ 2 / 8) ω :=
            Set.indicator_apply_nonneg fun _ => hb0
          rw [mul_sub]
          linarith
        · rw [Set.indicator_of_notMem hωB, add_zero]
          have hmax' := hmaxB n ω hωB
          -- At `θ` and at `θ̂`.
          have hΔ : d θ = quadForm (S.sampleLogitHess Xf n θ (lamhat n ω θ) (lam θ) ω)
              (lam θ - lamhat n ω θ) / 2 := by
            rw [hd]
            exact empCrit_logit_sub_of_isMax Xf _ _ (hmax' θ) (lam θ)
          have hΔ' : d θ' = quadForm (S.sampleLogitHess Xf n θ' (lamhat n ω θ') (lam θ') ω)
              (lam θ' - lamhat n ω θ') / 2 := by
            rw [hd]
            exact empCrit_logit_sub_of_isMax Xf _ _ (hmax' θ') (lam θ')
          have hQ' : 0 ≤ quadForm (S.sampleLogitHess Xf n θ' (lamhat n ω θ') (lam θ') ω)
              (lam θ' - lamhat n ω θ') := by
            have h0 : 0 ≤ d θ' := by
              rw [hd]
              exact sub_nonneg.2 (hmax' θ' (lam θ'))
            linarith
          have hH : ∀ u v : EuclideanSpace ℝ (Fin p),
              |u.ofLp ⬝ᵥ S.sampleLogitHess Xf n θ (lamhat n ω θ) (lam θ) ω *ᵥ v.ofLp| ≤
                K n ω / 4 * (‖u‖ * ‖v‖) := fun u v =>
            (abs_dotProduct_logitHess_le Xf (fun i : Fin n => S.X i ω)
              (fun j : Fin (S.m n) => S.T θ (S.Z j ω)) (lamhat n ω θ) (lam θ) u v).trans
              (mul_le_mul_of_nonneg_right
                (div_le_div_of_nonneg_right (hKle n ω θ) (by norm_num))
                (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
          have hx : Real.sqrt n * ‖lam θ - lamhat n ω θ‖ ≤ U n ω := by
            rw [norm_sub_rev]
            exact hUle n ω θ
          rw [hΔ, hΔ']
          by_cases hω : ω ∈ A n
          · -- off the ball: `Δ(θ̂) ≥ 0` and `n Δ(θ) ≤ K U²/8`.
            rw [Set.indicator_of_mem hω]
            have h := orth_bad (Real.sqrt_nonneg _) hK0 hH hx hQ'
            rw [hsq] at h
            linarith
          · -- on the ball: the difference bound.
            rw [Set.indicator_of_notMem hω, add_zero]
            rw [hA_def] at hω
            have hθ'e : hellDist (S.model θ') (S.model θ₀) < ηe n := not_le.1 hω
            have hy : Real.sqrt n * ‖lam θ' - lamhat n ω θ'‖ ≤ U n ω := by
              rw [norm_sub_rev]
              exact hUle n ω θ'
            have hxy : Real.sqrt n * ‖(lam θ - lamhat n ω θ) - (lam θ' - lamhat n ω θ')‖ ≤
                We n ω := by
              have e : (lam θ - lamhat n ω θ) - (lam θ' - lamhat n ω θ') =
                  -((lamhat n ω θ - lam θ) - (lamhat n ω θ' - lam θ')) := by abel
              rw [e, norm_neg]
              exact hWele n ω θ θ' hθe hθ'e
            have h := orth_good (Real.sqrt_nonneg _) hK0 hH hx hy hxy
              (hWHle n ω θ θ' _ hθe hθ'e)
            rwa [hsq] at h
      have hdθ : d θ = S.sampleCrit n θ (logitDisc Xf (lamhat n ω θ)) ω -
          S.sampleCrit n θ (logitDisc Xf (lam θ)) ω := by simp only [hd]
      have hdθ' : d θ' = S.sampleCrit n θ' (logitDisc Xf (lamhat n ω θ')) ω -
          S.sampleCrit n θ' (logitDisc Xf (lam θ')) ω := by simp only [hd]
      have hn : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn0)
      have := (le_inv_mul_iff₀ hn).2 key
      have := le_max_right (R₀ n ω) 0
      linarith

end Setting

end Adversarial
