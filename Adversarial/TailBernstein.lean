/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/

import Adversarial.TailCondition
import Adversarial.BernsteinScalar

/-!
# Bernstein bounds for the log discriminator ratio; (T) is equivalent to the Bernstein condition

Write `Q = P₀ + P_θ`. For a discriminator `D` with values in `(0, 1)` and
`c > 1`, `δ ∈ (0, 1]`,

`‖δ log(D/D_θ)‖²_{P₀,B} ≤ C_B(c, δ) h_θ(D, D_θ)² + 2 P₀[(D_θ/D)^δ ; D_θ/D > c]`,
`(1 − c^{−δ})² P₀[(D_θ/D)^δ ; D_θ/D > c] ≤ ‖δ log(D/D_θ)‖²_{P₀,B}`,

and the same pair for `1 − D`, `1 − D_θ` under `P_θ`.

Proof: both sides are integrals against `Q`, since `P₀ = D_θ · Q` and `P_θ = (1 − D_θ) · Q`.
With `x = p/D`, the pointwise inequalities of `BernsteinScalar.lean` multiplied by `D` give
the integrands: `D (√x − 1)² = (√p − √D)²` and `D · powerTailDensityKernel c δ x =
p x^δ 𝟙{x > c}`. The two generic private lemmas do this for any density `p ≥ 0` of `μ`
against `Q`.

`tailCond_iff_bernsteinCond`: (T) with `(δ, c, M)` gives the Bernstein condition with the same
`δ` and `C = C_B(c, δ) + 2M`; conversely, with `c = 2`, the tail power is at most
`C / (1 − 2^{−δ})²` times `h_θ²`.
-/

namespace Adversarial

open MeasureTheory Filter
open scoped ENNReal NNReal
open EmpiricalProcess (bernsteinKernel bernsteinFunSq)

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P₀ P : Measure 𝒳} {D : 𝒳 → ℝ} {c δ : ℝ}

/-! ### Pointwise identities -/

/-- The Bernstein kernel is even: `bernsteinKernel 1 (δ log(d/p)) = bernsteinKernel δ (log(p/d))`.
Holds for all reals, since `Real.log x⁻¹ = −Real.log x`. -/
private theorem bernsteinKernel_log_div (δ p d : ℝ) :
    bernsteinKernel 1 (δ * Real.log (d / p)) =
      bernsteinKernel δ (Real.log (p / d)) := by
  rw [show d / p = (p / d)⁻¹ from (inv_div p d).symm, Real.log_inv]
  simp only [bernsteinKernel, one_mul, mul_neg, abs_neg]

/-- `d (√(a/d) − 1)² = (√a − √d)²`. -/
theorem mul_sq_sqrt_div_sub_one {a d : ℝ} (ha : 0 ≤ a) (hd : 0 < d) :
    d * (Real.sqrt (a / d) - 1) ^ 2 = (Real.sqrt a - Real.sqrt d) ^ 2 := by
  have hs : Real.sqrt d ^ 2 = d := Real.sq_sqrt hd.le
  have hs0 : 0 < Real.sqrt d := Real.sqrt_pos.2 hd
  rw [Real.sqrt_div ha]
  calc d * (Real.sqrt a / Real.sqrt d - 1) ^ 2
      = (Real.sqrt d * (Real.sqrt a / Real.sqrt d - 1)) ^ 2 := by rw [mul_pow, hs]
    _ = (Real.sqrt a - Real.sqrt d) ^ 2 := by
        congr 1
        field_simp

/-- `d · powerTailDensityKernel c δ (p/d) = p (p/d)^δ 𝟙{p/d > c}`. -/
private theorem mul_powerTailDensityKernel {p d : ℝ} (hc : 1 < c) (hp : 0 ≤ p) (hd : 0 < d) :
    d * powerTailDensityKernel c δ (p / d) = if c < p / d then p * (p / d) ^ δ else 0 := by
  have hx : 0 ≤ p / d := div_nonneg hp hd.le
  have hc0 : 0 < c := by linarith
  have hlogc : 0 < Real.log c := Real.log_pos hc
  unfold powerTailDensityKernel
  by_cases hcx : c < p / d
  · have hx0 : 0 < p / d := hc0.trans hcx
    have hpd : d * (p / d) = p := by field_simp
    rw [ite_eq_left (Real.log_lt_log hc0 hcx), ite_eq_left hcx, Real.rpow_def_of_pos hx0,
      mul_comm (Real.log (p / d)) δ, ← mul_assoc, hpd]
  · have hlog : ¬ Real.log c < Real.log (p / d) := by
      intro h
      by_cases hx0 : p / d = 0
      · rw [hx0, Real.log_zero] at h
        linarith
      · exact hcx ((Real.log_lt_log_iff hc0 (lt_of_le_of_ne hx (Ne.symm hx0))).1 h)
    simp only [hlog, hcx, ↓reduceIte, mul_zero]

/-- Pointwise upper bound, multiplied through by `d`. -/
private theorem mul_bernsteinKernel_le {p d : ℝ} (hc : 1 < c) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hp : 0 ≤ p) (hd : 0 < d) :
    p * bernsteinKernel 1 (δ * Real.log (d / p)) ≤
      bernsteinUpperCoeff c δ * (Real.sqrt d - Real.sqrt p) ^ 2 +
        2 * (if c < p / d then p * (p / d) ^ δ else 0) := by
  have h := bernstein_density_upper hc hδ hδ1 (div_nonneg hp hd.le)
  have hpd : d * (p / d) = p := by field_simp
  rw [bernsteinKernel_log_div, sub_sq_comm (Real.sqrt d), ← mul_sq_sqrt_div_sub_one hp hd,
    ← mul_powerTailDensityKernel hc hp hd]
  calc p * bernsteinKernel δ (Real.log (p / d))
      = d * (p / d * bernsteinKernel δ (Real.log (p / d))) := by
        rw [← mul_assoc, hpd]
    _ ≤ d * (bernsteinUpperCoeff c δ * (Real.sqrt (p / d) - 1) ^ 2 +
          2 * powerTailDensityKernel c δ (p / d)) := mul_le_mul_of_nonneg_left h hd.le
    _ = _ := by ring

/-- Pointwise lower bound, multiplied through by `d`. -/
private theorem le_mul_bernsteinKernel {p d : ℝ} (hc : 1 < c) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hp : 0 ≤ p) (hd : 0 < d) :
    bernsteinLowerCoeff c δ * (if c < p / d then p * (p / d) ^ δ else 0) ≤
      p * bernsteinKernel 1 (δ * Real.log (d / p)) := by
  have h := bernstein_density_lower hc hδ hδ1 (div_nonneg hp hd.le)
  have hpd : d * (p / d) = p := by field_simp
  rw [bernsteinKernel_log_div, ← mul_powerTailDensityKernel hc hp hd]
  calc bernsteinLowerCoeff c δ * (d * powerTailDensityKernel c δ (p / d))
      = d * (bernsteinLowerCoeff c δ * powerTailDensityKernel c δ (p / d)) := by ring
    _ ≤ d * (p / d * bernsteinKernel δ (Real.log (p / d))) :=
        mul_le_mul_of_nonneg_left h hd.le
    _ = _ := by rw [← mul_assoc, hpd]

/-! ### Generic bounds for a density `p` of `μ` against `Q` -/

section Generic

variable {μ Q : Measure 𝒳} {p : 𝒳 → ℝ}

/-- The Bernstein "norm" of `δ log(D/p)` under `μ = p · Q`, as an integral against `Q`. -/
private theorem bernsteinFunSq_eq_lintegral (hp : Measurable p)
    (e : Q.withDensity (fun x => ENNReal.ofReal (p x)) = μ) :
    bernsteinFunSq μ (fun x => δ * Real.log (D x / p x)) =
      ∫⁻ x, ENNReal.ofReal (p x) *
        ENNReal.ofReal (bernsteinKernel 1 (δ * Real.log (D x / p x))) ∂Q := by
  rw [bernsteinFunSq, ← e, lintegral_withDensity_eq_lintegral_mul_non_measurable _
    hp.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  rfl

/-- The tail power under `μ = p · Q`, as an integral against `Q`. -/
private theorem tailPower_eq_lintegral (hp : Measurable p) (hp0 : ∀ᵐ x ∂Q, 0 ≤ p x)
    (hD : Measurable D) (e : Q.withDensity (fun x => ENNReal.ofReal (p x)) = μ) :
    tailPower μ (fun x => p x / D x) c δ =
      ∫⁻ x, ENNReal.ofReal (if c < p x / D x then p x * (p x / D x) ^ δ else 0) ∂Q := by
  have hS : MeasurableSet {x | c < p x / D x} := measurableSet_lt measurable_const (hp.div hD)
  rw [tailPower, ← lintegral_indicator hS, ← e,
    lintegral_withDensity_eq_lintegral_mul_non_measurable _ hp.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine lintegral_congr_ae ?_
  filter_upwards [hp0] with x hx
  by_cases hcx : c < p x / D x
  · simp [Set.indicator, hcx, ENNReal.ofReal_mul hx]
  · simp [Set.indicator, hcx]

/-- Generic upper bound. -/
private theorem bernsteinFunSq_le_generic (hp : Measurable p) (hp0 : ∀ᵐ x ∂Q, 0 ≤ p x)
    (hD : Measurable D) (hDpos : ∀ x, 0 < D x)
    (e : Q.withDensity (fun x => ENNReal.ofReal (p x)) = μ)
    (hc : 1 < c) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    bernsteinFunSq μ (fun x => δ * Real.log (D x / p x)) ≤
      ENNReal.ofReal (bernsteinUpperCoeff c δ) * discHellSq Q D p +
        2 * tailPower μ (fun x => p x / D x) c δ := by
  rw [bernsteinFunSq_eq_lintegral hp e, tailPower_eq_lintegral hp hp0 hD e, discHellSq,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
    ← lintegral_add_left (by fun_prop)]
  refine lintegral_mono_ae ?_
  filter_upwards [hp0] with x hx
  have hB := (bernsteinUpperCoeff_pos hc hδ).le
  have hT : 0 ≤ if c < p x / D x then p x * (p x / D x) ^ δ else 0 := by
    split_ifs
    · exact mul_nonneg hx (Real.rpow_nonneg (div_nonneg hx (hDpos x).le) _)
    · exact le_rfl
  rw [← ENNReal.ofReal_mul hx, ← ENNReal.ofReal_mul hB, ← ENNReal.ofReal_ofNat 2,
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (mul_bernsteinKernel_le hc hδ hδ1 hx (hDpos x))

/-- Generic lower bound. -/
private theorem le_bernsteinFunSq_generic (hp : Measurable p) (hp0 : ∀ᵐ x ∂Q, 0 ≤ p x)
    (hD : Measurable D) (hDpos : ∀ x, 0 < D x)
    (e : Q.withDensity (fun x => ENNReal.ofReal (p x)) = μ)
    (hc : 1 < c) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ENNReal.ofReal (bernsteinLowerCoeff c δ) * tailPower μ (fun x => p x / D x) c δ ≤
      bernsteinFunSq μ (fun x => δ * Real.log (D x / p x)) := by
  rw [bernsteinFunSq_eq_lintegral hp e, tailPower_eq_lintegral hp hp0 hD e,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [hp0] with x hx
  rw [← ENNReal.ofReal_mul (bernsteinLowerCoeff_pos hc hδ).le, ← ENNReal.ofReal_mul hx]
  exact ENNReal.ofReal_le_ofReal (le_mul_bernsteinKernel hc hδ hδ1 hx (hDpos x))

end Generic

/-- Upper bound, `P₀` side. -/
theorem bernsteinFunSq_log_disc_le [IsFiniteMeasure P₀] [IsFiniteMeasure P] (hD : IsDisc D)
    (hc : 1 < c) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    bernsteinFunSq P₀ (fun x => δ * Real.log (D x / oracleDisc P₀ P x)) ≤
      ENNReal.ofReal (bernsteinUpperCoeff c δ) * discHellSq (P₀ + P) D (oracleDisc P₀ P) +
        2 * tailPower P₀ (fun x => oracleDisc P₀ P x / D x) c δ :=
  bernsteinFunSq_le_generic measurable_oracleDisc
    (Eventually.of_forall fun x => oracleDisc_nonneg x) hD.1 (fun x => (hD.2 x).1)
    withDensity_oracleDisc hc hδ hδ1

/-- Lower bound, `P₀` side. -/
theorem bernsteinLowerCoeff_mul_tailPower_le [IsFiniteMeasure P₀] [IsFiniteMeasure P]
    (hD : IsDisc D) (hc : 1 < c) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ENNReal.ofReal (bernsteinLowerCoeff c δ) * tailPower P₀ (fun x => oracleDisc P₀ P x / D x) c δ
      ≤ bernsteinFunSq P₀ (fun x => δ * Real.log (D x / oracleDisc P₀ P x)) :=
  le_bernsteinFunSq_generic measurable_oracleDisc
    (Eventually.of_forall fun x => oracleDisc_nonneg x) hD.1 (fun x => (hD.2 x).1)
    withDensity_oracleDisc hc hδ hδ1

/-- Upper bound, `P_θ` side. -/
theorem bernsteinFunSq_log_one_sub_disc_le [IsFiniteMeasure P₀] [IsFiniteMeasure P]
    (hD : IsDisc D) (hc : 1 < c) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    bernsteinFunSq P
        (fun x => δ * Real.log ((1 - D x) / (1 - oracleDisc P₀ P x))) ≤
      ENNReal.ofReal (bernsteinUpperCoeff c δ) *
          discHellSq (P₀ + P) (fun x => 1 - D x) (fun x => 1 - oracleDisc P₀ P x) +
        2 * tailPower P (fun x => (1 - oracleDisc P₀ P x) / (1 - D x)) c δ :=
  bernsteinFunSq_le_generic (measurable_const.sub measurable_oracleDisc)
    (by filter_upwards [oracleDisc_le_one_ae (P₀ := P₀) (P := P)] with x hx; linarith)
    hD.one_sub.1 (fun x => (hD.one_sub.2 x).1) withDensity_one_sub_oracleDisc hc hδ hδ1

/-- Lower bound, `P_θ` side. -/
theorem bernsteinLowerCoeff_mul_tailPower_one_sub_le [IsFiniteMeasure P₀] [IsFiniteMeasure P]
    (hD : IsDisc D) (hc : 1 < c) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ENNReal.ofReal (bernsteinLowerCoeff c δ) *
        tailPower P (fun x => (1 - oracleDisc P₀ P x) / (1 - D x)) c δ
      ≤ bernsteinFunSq P
          (fun x => δ * Real.log ((1 - D x) / (1 - oracleDisc P₀ P x))) :=
  le_bernsteinFunSq_generic (measurable_const.sub measurable_oracleDisc)
    (by filter_upwards [oracleDisc_le_one_ae (P₀ := P₀) (P := P)] with x hx; linarith)
    hD.one_sub.1 (fun x => (hD.one_sub.2 x).1) withDensity_one_sub_oracleDisc hc hδ hδ1

/-- The Bernstein condition on a sequence of classes: for some `δ ∈ (0, 1]` and `C`, eventually,
`‖δ log(D/D_θ)‖²_{P₀,B} ≤ C h_θ(D, D_θ)²` and its `1 − D` counterpart, for every `D ∈ 𝒞 n`. -/
def BernsteinCond (P₀ P : Measure 𝒳) (𝒞 : ℕ → Set (𝒳 → ℝ)) : Prop :=
  ∃ δ ∈ Set.Ioc (0 : ℝ) 1, ∃ C : ℝ≥0, ∀ᶠ n in atTop, ∀ D ∈ 𝒞 n,
    bernsteinFunSq P₀ (fun x => δ * Real.log (D x / oracleDisc P₀ P x))
        ≤ C * discHellSq (P₀ + P) D (oracleDisc P₀ P) ∧
    bernsteinFunSq P (fun x => δ * Real.log ((1 - D x) / (1 - oracleDisc P₀ P x)))
        ≤ C * discHellSq (P₀ + P) (fun x => 1 - D x) (fun x => 1 - oracleDisc P₀ P x)

/-- **(T) is equivalent to the Bernstein condition**, for any sequence of classes of
discriminators. -/
theorem tailCond_iff_bernsteinCond [IsFiniteMeasure P₀] [IsFiniteMeasure P]
    {𝒞 : ℕ → Set (𝒳 → ℝ)} (h𝒞 : ∀ n, ∀ D ∈ 𝒞 n, IsDisc D) :
    TailCond P₀ P 𝒞 ↔ BernsteinCond P₀ P 𝒞 := by
  constructor
  · -- (T) with `(δ, c, M)` gives the Bernstein condition with `C = C_B(c, δ) + 2M`.
    rintro ⟨δ, ⟨hδ, hδ1⟩, c, hc, M, hM⟩
    refine ⟨δ, ⟨hδ, hδ1⟩, (bernsteinUpperCoeff c δ).toNNReal + 2 * M, ?_⟩
    filter_upwards [hM] with n hn D hDC
    have hD := h𝒞 n D hDC
    obtain ⟨h₁, h₂⟩ := hn D hDC
    have hcoe : (((bernsteinUpperCoeff c δ).toNNReal + 2 * M : ℝ≥0) : ℝ≥0∞) =
        ENNReal.ofReal (bernsteinUpperCoeff c δ) + 2 * M := by
      rw [ENNReal.ofReal]; push_cast; rfl
    rw [hcoe]
    constructor
    · calc _ ≤ _ := bernsteinFunSq_log_disc_le hD hc hδ hδ1
        _ ≤ ENNReal.ofReal (bernsteinUpperCoeff c δ) * discHellSq (P₀ + P) D (oracleDisc P₀ P) +
            2 * (M * discHellSq (P₀ + P) D (oracleDisc P₀ P)) := by gcongr
        _ = _ := by ring
    · calc _ ≤ _ := bernsteinFunSq_log_one_sub_disc_le hD hc hδ hδ1
        _ ≤ ENNReal.ofReal (bernsteinUpperCoeff c δ) *
              discHellSq (P₀ + P) (fun x => 1 - D x) (fun x => 1 - oracleDisc P₀ P x) +
            2 * (M * discHellSq (P₀ + P) (fun x => 1 - D x)
              (fun x => 1 - oracleDisc P₀ P x)) := by gcongr
        _ = _ := by ring
  · -- Conversely, with `c = 2` the tail power is at most `C / (1 − 2^{−δ})²` times `h²`.
    rintro ⟨δ, ⟨hδ, hδ1⟩, C, hC⟩
    have hc : (1 : ℝ) < 2 := by norm_num
    set L : ℝ≥0 := (bernsteinLowerCoeff 2 δ).toNNReal with hL
    have hL0 : L ≠ 0 := by
      rw [hL, Ne, Real.toNNReal_eq_zero, not_le]
      exact bernsteinLowerCoeff_pos hc hδ
    have hLe : ENNReal.ofReal (bernsteinLowerCoeff 2 δ) = (L : ℝ≥0∞) := rfl
    refine ⟨δ, ⟨hδ, hδ1⟩, 2, hc, C * L⁻¹, ?_⟩
    filter_upwards [hC] with n hn D hDC
    have hD := h𝒞 n D hDC
    obtain ⟨h₁, h₂⟩ := hn D hDC
    have key : ∀ (t b : ℝ≥0∞), (L : ℝ≥0∞) * t ≤ C * b → t ≤ ((C * L⁻¹ : ℝ≥0) : ℝ≥0∞) * b := by
      intro t b h
      rw [ENNReal.coe_mul, ENNReal.coe_inv hL0]
      calc t = (L : ℝ≥0∞)⁻¹ * ((L : ℝ≥0∞) * t) :=
            (ENNReal.inv_mul_cancel_left (by exact_mod_cast hL0) ENNReal.coe_ne_top).symm
        _ ≤ (L : ℝ≥0∞)⁻¹ * (C * b) := by gcongr
        _ = _ := by ring
    exact ⟨key _ _ ((hLe ▸ bernsteinLowerCoeff_mul_tailPower_le hD hc hδ hδ1).trans h₁),
      key _ _ ((hLe ▸ bernsteinLowerCoeff_mul_tailPower_one_sub_le hD hc hδ hδ1).trans h₂)⟩

end Adversarial
