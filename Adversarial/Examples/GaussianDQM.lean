/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/

import Adversarial.Examples.GaussianEuclid

/-!
# Differentiability in quadratic mean for the Gaussian location model

The two displays of Assumption 5 for the extension `GaussianLocation.extSetting` at `θ₀ = 0`, with
respect to Lebesgue measure, score `ℓ̇(x) = x`, and second derivative `ℓ̈(x) = −1`.

* `GaussianLocation.rootDens_ae_eq_sqrt`: on the ball, `√p_θ = √φ_{θ 0}` a.e.;
* `GaussianLocation.uniformDQM`, `GaussianLocation.twiceDQM`: the two displays.

Write `φ_c` for the `N(c, 1)` density. With `u = d(x − c)/2 − d²/4`,
`√φ_{c+d}(x) = √φ_c(x) e^u`, so both integrands are `φ_c` times the square of a Taylor
remainder of `exp`, plus polynomial terms. The remainders are bounded by
`|e^u − ∑_{m<n} u^m/m!| ≤ |u|ⁿ e^{|u|}`, and everything is dominated by the envelope
`W(y) = exp(8(|y| + 2))`, which has a finite integral against `φ₀`
(`integrable_exp_mul_abs_add_two`); translation moves `φ_c(x) W(x − c)` to `φ₀(y) W(y)`.
-/

namespace Adversarial.GaussianLocation

open MeasureTheory ProbabilityTheory Filter Adversarial.Setting
open scoped Topology InnerProductSpace
open EmpiricalProcess.ConvexRegression (norm_eq_abs_apply_zero)

local notation "E1" => EuclideanSpace ℝ (Fin 1)

/-- The score `ℓ̇(x) = x` as a vector of `ℝ¹`. -/
noncomputable def score (x : ℝ) : E1 := EuclideanSpace.single 0 x

/-- The second derivative `ℓ̈(x) = −1` of the log density. -/
def hess (_x : ℝ) : Matrix (Fin 1) (Fin 1) ℝ := -1

/-! ### Vocabulary on `ℝ¹` -/

private theorem inner_score (v : E1) (x : ℝ) : ⟪v, score x⟫_ℝ = x * v 0 := by
  simp [score, EuclideanSpace.inner_single_right]

private theorem quadForm_hess (x : ℝ) (h : E1) : quadForm (hess x) h = -(h 0) ^ 2 := by
  simp [quadForm, hess, dotProduct, Matrix.neg_mulVec]
  ring

/-! ### Exponential bounds -/

/-- `|e^u − ∑_{m<n} u^m/m!| ≤ |u|ⁿ e^{|u|}`. -/
private theorem abs_exp_sub_sum_le (u : ℝ) (n : ℕ) :
    |Real.exp u - ∑ m ∈ Finset.range n, u ^ m / m.factorial| ≤ |u| ^ n * Real.exp |u| := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp (u : ℂ) n
  have e : Complex.exp (u : ℂ) - ∑ m ∈ Finset.range n, (u : ℂ) ^ m / m.factorial =
      ((Real.exp u - ∑ m ∈ Finset.range n, u ^ m / m.factorial : ℝ) : ℂ) := by
    push_cast; rfl
  rwa [e, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs] at h

/-- `|e^u − 1 − u| ≤ u² e^{|u|}`. -/
private theorem abs_exp_sub_one_sub_le (u : ℝ) :
    |Real.exp u - 1 - u| ≤ u ^ 2 * Real.exp |u| := by
  have h := abs_exp_sub_sum_le u 2
  have e : ∑ m ∈ Finset.range 2, u ^ m / m.factorial = 1 + u := by
    norm_num [Finset.sum_range_succ]
  rwa [e, sq_abs, ← sub_sub] at h

/-- `|e^u − 1 − u − u²/2| ≤ |u|³ e^{|u|}`. -/
private theorem abs_exp_sub_one_sub_sub_le (u : ℝ) :
    |Real.exp u - 1 - u - u ^ 2 / 2| ≤ |u| ^ 3 * Real.exp |u| := by
  have h := abs_exp_sub_sum_le u 3
  have e : ∑ m ∈ Finset.range 3, u ^ m / m.factorial = 1 + u + u ^ 2 / 2 := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  rwa [e, ← sub_sub, ← sub_sub] at h

/-- `(a − b − c)² ≤ 3(a² + b² + c²)`. -/
private theorem sq_sub_sub_le (a b c : ℝ) : (a - b - c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith [sq_nonneg (a + b), sq_nonneg (a + c), sq_nonneg (b - c)]

/-! ### The Gaussian density -/

/-- `√φ_{c+d}(x) = √φ_c(x) exp(d(x − c)/2 − d²/4)`. -/
private theorem sqrt_pdf_add (c d x : ℝ) :
    Real.sqrt (gaussianPDFReal (c + d) 1 x) =
      Real.sqrt (gaussianPDFReal c 1 x) * Real.exp (d * (x - c) / 2 - d ^ 2 / 4) := by
  have h : gaussianPDFReal (c + d) 1 x =
      gaussianPDFReal c 1 x * Real.exp (d * (x - c) / 2 - d ^ 2 / 4) ^ 2 := by
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one]
    rw [mul_assoc, ← Real.exp_natCast_mul, ← Real.exp_add]
    congr 2
    push_cast
    ring
  rw [h, Real.sqrt_mul (gaussianPDFReal_nonneg _ _ _), Real.sqrt_sq (Real.exp_pos _).le]

/-- `∫ φ₀ W` for the envelope `W(y) = exp(8(|y| + 2))`. -/
private noncomputable def envK : ENNReal :=
  ∫⁻ y, ENNReal.ofReal (gaussianPDFReal 0 1 y * Real.exp (8 * (|y| + 2)))

private theorem envK_ne_top : envK ≠ ⊤ := by
  have hW : Measurable fun y : ℝ => ENNReal.ofReal (Real.exp (8 * (|y| + 2))) := by
    fun_prop
  have e : envK = ∫⁻ y, ENNReal.ofReal (Real.exp (8 * (|y| + 2))) ∂gaussianReal 0 1 := by
    rw [envK, gaussianReal_of_var_ne_zero 0 one_ne_zero,
      lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 1) hW]
    refine lintegral_congr fun y => ?_
    rw [Pi.mul_apply, gaussianPDF, ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  rw [e]
  exact (integrable_exp_mul_abs_add_two 8).lintegral_lt_top.ne

/-- A pointwise bound by `A φ_c(x) W(x − c)` integrates to `A ∫ φ₀ W`. -/
private theorem lintegral_le_of_le_env {f : ℝ → ℝ} {A c : ℝ} (hA : 0 ≤ A)
    (hf : ∀ x, f x ≤ A * (gaussianPDFReal c 1 x * Real.exp (8 * (|x - c| + 2)))) :
    ∫⁻ x, ENNReal.ofReal (f x) ≤ ENNReal.ofReal (A * envK.toReal) := by
  have htr : ∀ x, gaussianPDFReal c 1 x = gaussianPDFReal 0 1 (x - c) := fun x => by
    rw [gaussianPDFReal_sub, zero_add]
  calc ∫⁻ x, ENNReal.ofReal (f x)
      ≤ ∫⁻ x, ENNReal.ofReal A *
          ENNReal.ofReal (gaussianPDFReal c 1 x * Real.exp (8 * (|x - c| + 2))) :=
        lintegral_mono fun x => by
          rw [← ENNReal.ofReal_mul hA]
          exact ENNReal.ofReal_le_ofReal (hf x)
    _ = ENNReal.ofReal A * envK := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        simp_rw [htr]
        rw [lintegral_sub_right_eq_self
          (fun y => ENNReal.ofReal (gaussianPDFReal 0 1 y * Real.exp (8 * (|y| + 2)))) c, envK]
    _ = ENNReal.ofReal (A * envK.toReal) := by
        rw [ENNReal.ofReal_mul hA, ENNReal.ofReal_toReal envK_ne_top]

/-- The common choice of `δ`: given `ε > 0` and `K ≥ 0`, some `δ > 0` has `δ ≤ ½` and
`15 δ² K ≤ ε`. -/
private theorem exists_delta {ε K : ℝ} (hε : 0 < ε) (hK : 0 ≤ K) :
    ∃ δ > 0, δ ≤ 1 / 2 ∧ 15 * δ ^ 2 * K ≤ ε := by
  refine ⟨min (1 / 2) (ε / (15 * (K + 1))), lt_min (by norm_num) (by positivity),
    min_le_left _ _, ?_⟩
  set δ := min (1 / 2) (ε / (15 * (K + 1)))
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have h1 : δ ≤ 1 / 2 := min_le_left _ _
  have h2 : δ * (15 * (K + 1)) ≤ ε := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  have h3 : δ ^ 2 ≤ δ := pow_le_of_le_one hδ0.le (by linarith) two_ne_zero
  have h4 := mul_le_mul_of_nonneg_right h3 hK
  calc 15 * δ ^ 2 * K ≤ 15 * δ * K := by linarith
    _ ≤ δ * (15 * (K + 1)) := by linarith
    _ ≤ ε := h2

/-! ### Pointwise bounds -/

/-- `|u| ≤ |d|(|x − c| + 1)` for `u = d(x − c)/2 − d²/4` and `|d| ≤ 1`. -/
private theorem abs_u_le {d c x : ℝ} (hd : |d| ≤ 1) :
    |d * (x - c) / 2 - d ^ 2 / 4| ≤ |d| * (|x - c| + 1) := by
  have h1 : d * (x - c) ≤ |d| * |x - c| := by rw [← abs_mul]; exact le_abs_self _
  have h2 : -(|d| * |x - c|) ≤ d * (x - c) := by rw [← abs_mul]; exact neg_abs_le _
  have h3 : d ^ 2 ≤ |d| := by
    rw [← sq_abs, sq]
    exact mul_le_of_le_one_left (abs_nonneg _) hd
  have h4 : 0 ≤ |d| * |x - c| := by positivity
  rw [abs_le]
  constructor <;> linarith [sq_nonneg d, abs_nonneg d]

/-- `|e^u − 1 − u| ≤ d² e^{3Y}` with `Y = |x − c| + 1`, for `|d| ≤ 1`. -/
private theorem abs_rem_one_le {d c x : ℝ} (hd : |d| ≤ 1) :
    |Real.exp (d * (x - c) / 2 - d ^ 2 / 4) - 1 - (d * (x - c) / 2 - d ^ 2 / 4)| ≤
      d ^ 2 * Real.exp (3 * (|x - c| + 1)) := by
  set u := d * (x - c) / 2 - d ^ 2 / 4
  set Y := |x - c| + 1
  have hY : 0 ≤ Y := by positivity
  have hu1 : |u| ≤ |d| * Y := abs_u_le hd
  have hu2 : |u| ≤ Y := hu1.trans (mul_le_of_le_one_left hY hd)
  have hY2 : Y ^ 2 ≤ Real.exp (2 * Y) := by
    have := pow_le_exp_mul hY 2
    push_cast at this
    exact this
  have hu_sq : u ^ 2 ≤ d ^ 2 * Real.exp (2 * Y) :=
    calc u ^ 2 = |u| ^ 2 := (sq_abs u).symm
      _ ≤ (|d| * Y) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hu1 2
      _ = d ^ 2 * Y ^ 2 := by rw [mul_pow, sq_abs]
      _ ≤ d ^ 2 * Real.exp (2 * Y) := mul_le_mul_of_nonneg_left hY2 (sq_nonneg _)
  calc _ ≤ u ^ 2 * Real.exp |u| := abs_exp_sub_one_sub_le u
    _ ≤ (d ^ 2 * Real.exp (2 * Y)) * Real.exp Y :=
        mul_le_mul hu_sq (Real.exp_le_exp.2 hu2) (Real.exp_pos _).le (by positivity)
    _ = d ^ 2 * Real.exp (3 * Y) := by
        rw [mul_assoc, ← Real.exp_add]
        ring_nf

/-- The first display's integrand, pointwise. -/
private theorem uniform_pt {δ a c x : ℝ} (hδ : δ ≤ 1 / 2) (hc : |c| ≤ δ)
    (hd : |a - c| ≤ 2 * δ) :
    (Real.sqrt (gaussianPDFReal a 1 x) - Real.sqrt (gaussianPDFReal c 1 x) -
      1 / 2 * (x * (a - c)) * Real.sqrt (gaussianPDFReal c 1 x)) ^ 2 ≤
      (a - c) ^ 2 * (15 * δ ^ 2) *
        (gaussianPDFReal c 1 x * Real.exp (8 * (|x - c| + 2))) := by
  obtain ⟨d, rfl⟩ : ∃ d, a = c + d := ⟨a - c, by ring⟩
  simp only [add_sub_cancel_left] at hd ⊢
  have hd1 : |d| ≤ 1 := by linarith
  rw [sqrt_pdf_add]
  set s := Real.sqrt (gaussianPDFReal c 1 x)
  have hs : s ^ 2 = gaussianPDFReal c 1 x := Real.sq_sqrt (gaussianPDFReal_nonneg _ _ _)
  set u := d * (x - c) / 2 - d ^ 2 / 4 with hu
  set A := Real.exp u - 1 - u
  set W := Real.exp (8 * (|x - c| + 2))
  have e : s * Real.exp u - s - 1 / 2 * (x * d) * s = s * (A - d * c / 2 - d ^ 2 / 4) := by
    simp only [A, hu]
    ring
  rw [e, mul_pow, hs]
  have hW1 : 1 ≤ W := Real.one_le_exp (by positivity)
  have hA : |A| ≤ d ^ 2 * Real.exp (3 * (|x - c| + 1)) := abs_rem_one_le hd1
  have hA2 : A ^ 2 ≤ d ^ 2 * d ^ 2 * W :=
    calc A ^ 2 = |A| ^ 2 := (sq_abs A).symm
      _ ≤ (d ^ 2 * Real.exp (3 * (|x - c| + 1))) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hA 2
      _ = d ^ 2 * d ^ 2 * Real.exp (3 * (|x - c| + 1) + 3 * (|x - c| + 1)) := by
          rw [Real.exp_add]; ring
      _ ≤ d ^ 2 * d ^ 2 * W := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
          linarith [abs_nonneg (x - c)]
  have hd2 : d ^ 2 ≤ 4 * δ ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg d) hd 2
    rw [sq_abs] at this
    linarith
  have hc2 : c ^ 2 ≤ δ ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg c) hc 2
    rw [sq_abs] at this
    linarith
  have hdW : 0 ≤ d ^ 2 * δ ^ 2 * W := by positivity
  have h1 : A ^ 2 ≤ 4 * (d ^ 2 * δ ^ 2 * W) := by
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd2 (sq_nonneg d))
      (by positivity : (0 : ℝ) ≤ W)
    linarith
  have h2 : (d * c / 2) ^ 2 ≤ (d ^ 2 * δ ^ 2 * W) / 4 := by
    have : c ^ 2 ≤ δ ^ 2 * W := hc2.trans (le_mul_of_one_le_right (sq_nonneg _) hW1)
    have := mul_le_mul_of_nonneg_left this (sq_nonneg d)
    linarith
  have h3 : (d ^ 2 / 4) ^ 2 ≤ (d ^ 2 * δ ^ 2 * W) / 4 := by
    have : d ^ 2 ≤ 4 * δ ^ 2 * W := hd2.trans (le_mul_of_one_le_right (by positivity) hW1)
    have := mul_le_mul_of_nonneg_left this (sq_nonneg d)
    linarith
  have hB : (A - d * c / 2 - d ^ 2 / 4) ^ 2 ≤ 15 * (d ^ 2 * δ ^ 2 * W) := by
    have := sq_sub_sub_le A (d * c / 2) (d ^ 2 / 4)
    linarith
  calc gaussianPDFReal c 1 x * (A - d * c / 2 - d ^ 2 / 4) ^ 2
      ≤ gaussianPDFReal c 1 x * (15 * (d ^ 2 * δ ^ 2 * W)) :=
        mul_le_mul_of_nonneg_left hB (gaussianPDFReal_nonneg _ _ _)
    _ = _ := by ring

/-- The second display's integrand, pointwise. -/
private theorem twice_pt {t x : ℝ} (ht : |t| ≤ 1) :
    (Real.sqrt (gaussianPDFReal t 1 x) - Real.sqrt (gaussianPDFReal 0 1 x) -
      (1 / 2 * (x * t) + 1 / 4 * -t ^ 2 + 1 / 8 * (x * t) ^ 2) *
        Real.sqrt (gaussianPDFReal 0 1 x)) ^ 2 ≤
      t ^ 6 * 9 * (gaussianPDFReal 0 1 x * Real.exp (8 * (|x - 0| + 2))) := by
  have hsq := sqrt_pdf_add 0 t x
  rw [zero_add] at hsq
  rw [hsq]
  set s := Real.sqrt (gaussianPDFReal 0 1 x)
  have hs : s ^ 2 = gaussianPDFReal 0 1 x := Real.sq_sqrt (gaussianPDFReal_nonneg _ _ _)
  set u := t * (x - 0) / 2 - t ^ 2 / 4 with hu
  set A := Real.exp u - 1 - u - u ^ 2 / 2
  set Y := |x - 0| + 1
  have hY : 0 ≤ Y := by positivity
  have e : s * Real.exp u - s - (1 / 2 * (x * t) + 1 / 4 * -t ^ 2 + 1 / 8 * (x * t) ^ 2) * s =
      s * (A - t ^ 3 * x / 8 + t ^ 4 / 32) := by
    simp only [A, hu]
    ring
  rw [e, mul_pow, hs]
  have hu1 : |u| ≤ |t| * Y := abs_u_le ht
  have hu2 : |u| ≤ Y := hu1.trans (mul_le_of_le_one_left hY ht)
  have hE : Y ≤ Real.exp (4 * Y) := by
    linarith [Real.add_one_le_exp Y, Real.exp_le_exp.2 (by linarith : Y ≤ 4 * Y)]
  have hE1 : 1 ≤ Real.exp (4 * Y) := Real.one_le_exp (by positivity)
  have ht3 : 0 ≤ |t| ^ 3 := by positivity
  have hA : |A| ≤ |t| ^ 3 * Real.exp (4 * Y) := by
    have hY3 : Y ^ 3 ≤ Real.exp (3 * Y) := by
      have := pow_le_exp_mul hY 3
      push_cast at this
      exact this
    calc |A| ≤ |u| ^ 3 * Real.exp |u| := abs_exp_sub_one_sub_sub_le u
      _ ≤ (|t| ^ 3 * Real.exp (3 * Y)) * Real.exp Y := by
          refine mul_le_mul ?_ (Real.exp_le_exp.2 hu2) (Real.exp_pos _).le (by positivity)
          calc |u| ^ 3 ≤ (|t| * Y) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hu1 3
            _ = |t| ^ 3 * Y ^ 3 := by ring
            _ ≤ |t| ^ 3 * Real.exp (3 * Y) := mul_le_mul_of_nonneg_left hY3 ht3
      _ = |t| ^ 3 * Real.exp (4 * Y) := by
          rw [mul_assoc, ← Real.exp_add]
          ring_nf
  have hx : |t ^ 3 * x / 8| ≤ |t| ^ 3 * Real.exp (4 * Y) := by
    have hxY : |x| ≤ Y := by simp only [Y, sub_zero]; linarith
    rw [abs_div, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
    have := mul_le_mul_of_nonneg_left (hxY.trans hE) ht3
    have : 0 ≤ |t| ^ 3 * |x| := by positivity
    linarith
  have h4 : |t ^ 4 / 32| ≤ |t| ^ 3 * Real.exp (4 * Y) := by
    rw [abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 32)]
    have : |t| ^ 4 ≤ |t| ^ 3 := by
      rw [pow_succ]
      exact mul_le_of_le_one_right ht3 ht
    have := le_mul_of_one_le_right ht3 hE1
    have : 0 ≤ |t| ^ 4 := by positivity
    linarith
  have hB : |A - t ^ 3 * x / 8 + t ^ 4 / 32| ≤ 3 * (|t| ^ 3 * Real.exp (4 * Y)) := by
    have := abs_add_le (A - t ^ 3 * x / 8) (t ^ 4 / 32)
    have := abs_sub (A) (t ^ 3 * x / 8)
    linarith
  have hB2 : (A - t ^ 3 * x / 8 + t ^ 4 / 32) ^ 2 ≤
      t ^ 6 * 9 * Real.exp (8 * (|x - 0| + 2)) :=
    calc _ = |A - t ^ 3 * x / 8 + t ^ 4 / 32| ^ 2 := (sq_abs _).symm
      _ ≤ (3 * (|t| ^ 3 * Real.exp (4 * Y))) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hB 2
      _ = t ^ 6 * 9 * Real.exp (4 * Y + 4 * Y) := by
          rw [Real.exp_add, mul_pow, mul_pow, ← pow_mul, show 3 * 2 = 6 from rfl,
            pow_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ t ^ 6)]
          ring
      _ ≤ t ^ 6 * 9 * Real.exp (8 * (|x - 0| + 2)) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
          simp only [Y]
          linarith
  calc gaussianPDFReal 0 1 x * (A - t ^ 3 * x / 8 + t ^ 4 / 32) ^ 2
      ≤ gaussianPDFReal 0 1 x * (t ^ 6 * 9 * Real.exp (8 * (|x - 0| + 2))) :=
        mul_le_mul_of_nonneg_left hB2 (gaussianPDFReal_nonneg _ _ _)
    _ = _ := by ring

/-! ### The two displays -/

/-- On the ball, `√p_θ = √φ_{θ 0}` Lebesgue-a.e. -/
theorem rootDens_ae_eq_sqrt (θ : E1) (hθ : ‖θ‖ ≤ 1) :
    GaussianLocation.extSetting.rootDens volume θ =ᵐ[volume]
      fun x => Real.sqrt (gaussianPDFReal (θ 0) 1 x) := by
  have h := rnDeriv_gaussianReal (θ 0) 1
  rw [← extSetting_model θ hθ] at h
  filter_upwards [h] with x hx
  rw [Setting.rootDens, hx, toReal_gaussianPDF]

/-- Assumption 5, first display, for the Gaussian location model. -/
theorem uniformDQM : GaussianLocation.extSetting.UniformDQM volume (θ₀E : E1) score := by
  intro ε hε
  obtain ⟨δ, hδ0, hδ, hδε⟩ := exists_delta hε (ENNReal.toReal_nonneg (a := envK))
  refine ⟨δ, hδ0, fun h g hh hg => ?_⟩
  rw [θ₀E_coe, zero_add, zero_add]
  have hh1 : ‖h‖ ≤ 1 := by linarith
  have hg1 : ‖g‖ ≤ 1 := by linarith
  rw [lintegral_congr_ae (by
    filter_upwards [rootDens_ae_eq_sqrt h hh1, rootDens_ae_eq_sqrt g hg1] with x h1 h2
    rw [h1, h2])]
  simp only [inner_score, PiLp.sub_apply]
  rw [norm_eq_abs_apply_zero] at hh hg
  have hc : |g 0| ≤ δ := hg.le
  have hd : |h 0 - g 0| ≤ 2 * δ := by
    have := abs_sub (h 0) (g 0)
    linarith
  refine (lintegral_le_of_le_env (by positivity) fun x => uniform_pt hδ hc hd).trans
    (ENNReal.ofReal_le_ofReal ?_)
  rw [norm_eq_abs_apply_zero, PiLp.sub_apply, sq_abs]
  have := mul_le_mul_of_nonneg_left hδε (sq_nonneg (h 0 - g 0))
  linarith

/-- Assumption 5, second display, for the Gaussian location model. -/
theorem twiceDQM : GaussianLocation.extSetting.TwiceDQM volume (θ₀E : E1) score hess := by
  intro ε hε
  obtain ⟨δ, hδ0, hδ, hδε⟩ := exists_delta hε (ENNReal.toReal_nonneg (a := envK))
  refine ⟨δ, hδ0, fun h hh => ?_⟩
  rw [θ₀E_coe, zero_add]
  have hh1 : ‖h‖ ≤ 1 := by linarith
  rw [lintegral_congr_ae (by
    filter_upwards [rootDens_ae_eq_sqrt h hh1,
      rootDens_ae_eq_sqrt 0 (by rw [norm_zero]; exact zero_le_one)]
      with x h1 h2
    rw [h1, h2])]
  simp only [inner_score, quadForm_hess, PiLp.zero_apply]
  rw [norm_eq_abs_apply_zero] at hh
  refine (lintegral_le_of_le_env (c := 0) (by positivity) fun x =>
    twice_pt (by linarith)).trans (ENNReal.ofReal_le_ofReal ?_)
  set t := h 0
  have e4 : |t| ^ 4 = t ^ 4 := by
    rw [← abs_pow]
    exact abs_of_nonneg (by positivity)
  have ht2 : t ^ 2 ≤ δ ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hh.le 2
  rw [norm_eq_abs_apply_zero, e4]
  have hK := ENNReal.toReal_nonneg (a := envK)
  calc t ^ 6 * 9 * envK.toReal = t ^ 4 * (9 * t ^ 2 * envK.toReal) := by ring
    _ ≤ t ^ 4 * ε := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have := mul_le_mul_of_nonneg_right ht2 hK
        linarith [mul_nonneg (sq_nonneg δ) hK]
    _ = ε * t ^ 4 := by ring

end Adversarial.GaussianLocation
