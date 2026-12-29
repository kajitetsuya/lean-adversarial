/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/

import Adversarial.TailCondition
import EmpiricalProcess.Statistics.MaximumLikelihood.HellingerComparisons

/-!
# Bernstein bounds for the log discriminator ratio; (T) is equivalent to the Bernstein condition

Write `Q = P₀ + P_θ`. For a discriminator `D` with values in `(0, 1)` and `c > 1`, `δ > 0`,

`‖δ log(D/D_θ)‖²_{P₀,B} ≤ 2δ²(1 + √c)² h_θ(D, D_θ)² + 2 P₀[(D_θ/D)^δ ; D_θ/D > c]` (`δ ≤ 1`),
`2(1 − c^{−δ}(1 + δ log c)) P₀[(D_θ/D)^δ ; D_θ/D > c] ≤ ‖δ log(D/D_θ)‖²_{P₀,B}`,

and the same pair for `1 − D`, `1 − D_θ` under `P_θ`.

Proof: these are the library's comparisons `bernsteinSq_le_hellingerSq_add_tailPower` and
`mul_tailPower_le_bernsteinSq` for `μ = P₀ = D_θ · Q` against `ν = D · Q`. Then
`dμ/dν = D_θ/D`, so the library's Bernstein square, tail power, and Hellinger square of
`(μ, ν)` are the local ones (the Bernstein kernel is even, so the sign of the log is free).
The private bridge does this for any density `p ≥ 0` of `μ` against `Q`.

`tailCond_iff_bernsteinCond`: (T) with `(δ, c, M)` gives the Bernstein condition with the same
`δ` and `C = 2δ²(1 + √c)² + 2M`; conversely, with `c = 2`, the tail power is at most
`C / (2(1 − 2^{−δ}(1 + δ log 2)))` times `h_θ²`.
-/

namespace Adversarial

open MeasureTheory Filter
open scoped ENNReal NNReal
open EmpiricalProcess (bernsteinKernel bernsteinFunSq)
open EmpiricalProcess.MaximumLikelihood (bernsteinSq hellingerSq hellingerSq_reference
  bernsteinSq_eq_bernsteinFunSq bernsteinSq_le_hellingerSq_add_tailPower
  mul_tailPower_le_bernsteinSq)

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P₀ P : Measure 𝒳} {D : 𝒳 → ℝ} {c δ : ℝ}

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

/-- The library's Bernstein square, tail power, and Hellinger square of `μ = p · Q` against
`ν = D · Q` are the local `bernsteinFunSq`, `tailPower`, and `discHellSq`. -/
private theorem bridge {μ Q : Measure 𝒳} [IsFiniteMeasure μ] [IsFiniteMeasure Q] {p : 𝒳 → ℝ}
    (hp : Measurable p) (hp0 : ∀ᵐ x ∂Q, 0 ≤ p x) (hD : IsDisc D)
    (e : Q.withDensity (fun x => ENNReal.ofReal (p x)) = μ) (hc : 1 < c) :
    IsFiniteMeasure (Q.withDensity fun x => ENNReal.ofReal (D x)) ∧
    bernsteinSq μ (Q.withDensity fun x => ENNReal.ofReal (D x)) δ =
      bernsteinFunSq μ (fun x => δ * Real.log (D x / p x)) ∧
    EmpiricalProcess.MaximumLikelihood.tailPower μ
        (Q.withDensity fun x => ENNReal.ofReal (D x)) c δ =
      tailPower μ (fun x => p x / D x) c δ ∧
    hellingerSq μ (Q.withDensity fun x => ENNReal.ofReal (D x)) = discHellSq Q D p := by
  set ν := Q.withDensity fun x => ENNReal.ofReal (D x) with hν
  have hDm : Measurable fun x => ENNReal.ofReal (D x) := hD.1.ennreal_ofReal
  have hr : Measurable fun x => p x / D x := hp.div hD.1
  have hfin : IsFiniteMeasure ν := isFiniteMeasure_withDensity <| ne_top_of_le_ne_top
    (measure_ne_top Q Set.univ) <| (lintegral_mono fun x =>
      ENNReal.ofReal_le_one.2 (hD.2 x).2.le).trans_eq (lintegral_one)
  have hμ : ν.withDensity (fun x => ENNReal.ofReal (p x / D x)) = μ := by
    rw [hν, ← withDensity_mul Q hDm hr.ennreal_ofReal, ← e]
    congr 1
    funext x
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul (hD.2 x).1.le, mul_div_cancel₀ _ (hD.2 x).1.ne']
  have hac : μ ≪ ν := hμ ▸ withDensity_absolutelyContinuous _ _
  have hpos : ∀ᵐ x ∂μ, 0 < p x := by
    rw [← e, ae_withDensity_iff hp.ennreal_ofReal]
    exact Eventually.of_forall fun x hx => ENNReal.ofReal_pos.1 (pos_iff_ne_zero.2 hx)
  have hd := Measure.rnDeriv_withDensity ν hr.ennreal_ofReal
  rw [hμ] at hd
  have hllr : ∀ᵐ x ∂μ, llr μ ν x = Real.log (p x / D x) := by
    filter_upwards [hac.ae_le hd, hpos] with x hx hx0
    rw [llr, hx, ENNReal.toReal_ofReal (div_pos hx0 (hD.2 x).1).le]
  refine ⟨hfin, ?_, ?_, ?_⟩
  · rw [bernsteinSq_eq_bernsteinFunSq hac, bernsteinFunSq, bernsteinFunSq]
    refine lintegral_congr_ae ?_
    filter_upwards [hllr] with x hx
    rw [Pi.smul_apply, smul_eq_mul, hx, ← inv_div (p x), Real.log_inv]
    simp only [bernsteinKernel, one_mul, mul_neg, abs_neg]
  · have hS : MeasurableSet {x | c < p x / D x} := measurableSet_lt measurable_const hr
    rw [EmpiricalProcess.MaximumLikelihood.tailPower, ite_eq_left hac, tailPower,
      ← lintegral_indicator (measurableSet_lt measurable_const (measurable_llr μ ν)),
      ← lintegral_indicator hS]
    refine lintegral_congr_ae ?_
    filter_upwards [hllr, hpos] with x hx hx0
    have hr0 : 0 < p x / D x := div_pos hx0 (hD.2 x).1
    simp only [Set.indicator, Set.mem_ofPred_eq, hx, Real.log_lt_log_iff (by linarith : 0 < c) hr0,
      Real.rpow_def_of_pos hr0, mul_comm δ]
  · have hpm : Measurable fun x => ENNReal.ofReal (p x) := hp.ennreal_ofReal
    have h₁ := Measure.rnDeriv_withDensity Q hpm
    rw [e] at h₁
    rw [hellingerSq_reference (e ▸ withDensity_absolutelyContinuous Q _)
      (withDensity_absolutelyContinuous Q _), discHellSq]
    refine lintegral_congr_ae ?_
    filter_upwards [h₁, Measure.rnDeriv_withDensity Q hDm, hp0] with x hx hy hx0
    rw [hx, hy, ENNReal.toReal_ofReal hx0, ENNReal.toReal_ofReal (hD.2 x).1.le, sub_sq_comm]

/-- Upper bound, `P₀` side. -/
theorem bernsteinFunSq_log_div_oracleDisc_le [IsFiniteMeasure P₀] [IsFiniteMeasure P]
    (hD : IsDisc D)
    (hc : 1 < c) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    bernsteinFunSq P₀ (fun x => δ * Real.log (D x / oracleDisc P₀ P x)) ≤
      ENNReal.ofReal (2 * δ ^ 2 * (1 + Real.sqrt c) ^ 2) *
          discHellSq (P₀ + P) D (oracleDisc P₀ P) +
        2 * tailPower P₀ (fun x => oracleDisc P₀ P x / D x) c δ := by
  obtain ⟨_, hB, hT, hH⟩ := bridge (μ := P₀) (Q := P₀ + P) (δ := δ) measurable_oracleDisc
    (Eventually.of_forall oracleDisc_nonneg) hD withDensity_oracleDisc hc
  rw [← hB, ← hT, ← hH]
  exact bernsteinSq_le_hellingerSq_add_tailPower hc hδ hδ1

/-- Lower bound, `P₀` side. -/
theorem mul_tailPower_le_bernsteinFunSq_log_div_oracleDisc [IsFiniteMeasure P₀] [IsFiniteMeasure P]
    (hD : IsDisc D) (hc : 1 < c) (hδ : 0 < δ) :
    ENNReal.ofReal (2 * (1 - c ^ (-δ) * (1 + δ * Real.log c))) *
        tailPower P₀ (fun x => oracleDisc P₀ P x / D x) c δ ≤
      bernsteinFunSq P₀ (fun x => δ * Real.log (D x / oracleDisc P₀ P x)) := by
  obtain ⟨_, hB, hT, -⟩ := bridge (μ := P₀) (Q := P₀ + P) (δ := δ) measurable_oracleDisc
    (Eventually.of_forall oracleDisc_nonneg) hD withDensity_oracleDisc hc
  rw [← hB, ← hT]
  exact mul_tailPower_le_bernsteinSq hc hδ

/-- Upper bound, `P_θ` side. -/
theorem bernsteinFunSq_log_one_sub_div_le [IsFiniteMeasure P₀] [IsFiniteMeasure P]
    (hD : IsDisc D) (hc : 1 < c) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    bernsteinFunSq P
        (fun x => δ * Real.log ((1 - D x) / (1 - oracleDisc P₀ P x))) ≤
      ENNReal.ofReal (2 * δ ^ 2 * (1 + Real.sqrt c) ^ 2) *
          discHellSq (P₀ + P) (fun x => 1 - D x) (fun x => 1 - oracleDisc P₀ P x) +
        2 * tailPower P (fun x => (1 - oracleDisc P₀ P x) / (1 - D x)) c δ := by
  obtain ⟨_, hB, hT, hH⟩ := bridge (μ := P) (p := fun x => 1 - oracleDisc P₀ P x) (δ := δ)
    (measurable_const.sub measurable_oracleDisc)
    (by filter_upwards [oracleDisc_le_one_ae (P₀ := P₀) (P := P)] with x hx; linarith)
    hD.one_sub withDensity_one_sub_oracleDisc hc
  rw [← hB, ← hT, ← hH]
  exact bernsteinSq_le_hellingerSq_add_tailPower hc hδ hδ1

/-- Lower bound, `P_θ` side. -/
theorem mul_tailPower_le_bernsteinFunSq_log_one_sub_div [IsFiniteMeasure P₀]
    [IsFiniteMeasure P] (hD : IsDisc D) (hc : 1 < c) (hδ : 0 < δ) :
    ENNReal.ofReal (2 * (1 - c ^ (-δ) * (1 + δ * Real.log c))) *
        tailPower P (fun x => (1 - oracleDisc P₀ P x) / (1 - D x)) c δ ≤
      bernsteinFunSq P (fun x => δ * Real.log ((1 - D x) / (1 - oracleDisc P₀ P x))) := by
  obtain ⟨_, hB, hT, -⟩ := bridge (μ := P) (p := fun x => 1 - oracleDisc P₀ P x) (δ := δ)
    (measurable_const.sub measurable_oracleDisc)
    (by filter_upwards [oracleDisc_le_one_ae (P₀ := P₀) (P := P)] with x hx; linarith)
    hD.one_sub withDensity_one_sub_oracleDisc hc
  rw [← hB, ← hT]
  exact mul_tailPower_le_bernsteinSq hc hδ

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
  · -- (T) with `(δ, c, M)` gives the Bernstein condition with `C = 2δ²(1 + √c)² + 2M`.
    rintro ⟨δ, ⟨hδ, hδ1⟩, c, hc, M, hM⟩
    set B := 2 * δ ^ 2 * (1 + Real.sqrt c) ^ 2
    refine ⟨δ, ⟨hδ, hδ1⟩, B.toNNReal + 2 * M, ?_⟩
    filter_upwards [hM] with n hn D hDC
    have hD := h𝒞 n D hDC
    obtain ⟨h₁, h₂⟩ := hn D hDC
    have hcoe : ((B.toNNReal + 2 * M : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal B + 2 * M := by
      rw [ENNReal.ofReal]; push_cast; rfl
    rw [hcoe]
    constructor
    · calc _ ≤ _ := bernsteinFunSq_log_div_oracleDisc_le hD hc hδ hδ1
        _ ≤ ENNReal.ofReal B * discHellSq (P₀ + P) D (oracleDisc P₀ P) +
            2 * (M * discHellSq (P₀ + P) D (oracleDisc P₀ P)) := by gcongr
        _ = _ := by ring
    · calc _ ≤ _ := bernsteinFunSq_log_one_sub_div_le hD hc hδ hδ1
        _ ≤ ENNReal.ofReal B *
              discHellSq (P₀ + P) (fun x => 1 - D x) (fun x => 1 - oracleDisc P₀ P x) +
            2 * (M * discHellSq (P₀ + P) (fun x => 1 - D x)
              (fun x => 1 - oracleDisc P₀ P x)) := by gcongr
        _ = _ := by ring
  · -- Conversely, with `c = 2` the tail power is at most `C / (2(1 − 2^{−δ}(1 + δ log 2)))`
    -- times `h²`.
    rintro ⟨δ, ⟨hδ, hδ1⟩, C, hC⟩
    have hc : (1 : ℝ) < 2 := by norm_num
    set L : ℝ≥0 := (2 * (1 - 2 ^ (-δ) * (1 + δ * Real.log 2))).toNNReal with hL
    have hL0 : L ≠ 0 := by
      rw [hL, Ne, Real.toNNReal_eq_zero, not_le, Real.rpow_neg zero_le_two,
        ← div_eq_inv_mul, Real.rpow_def_of_pos two_pos, mul_comm (Real.log 2)]
      have h := Real.add_one_lt_exp (mul_pos hδ (Real.log_pos hc)).ne'
      have h' : (1 + δ * Real.log 2) / Real.exp (δ * Real.log 2) < 1 :=
        (div_lt_one (Real.exp_pos _)).2 (by linarith)
      linarith
    have hLe : ENNReal.ofReal (2 * (1 - 2 ^ (-δ) * (1 + δ * Real.log 2))) = (L : ℝ≥0∞) := rfl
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
    exact ⟨key _ _ ((hLe ▸ mul_tailPower_le_bernsteinFunSq_log_div_oracleDisc hD hc hδ).trans h₁),
      key _ _ ((hLe ▸ mul_tailPower_le_bernsteinFunSq_log_one_sub_div hD hc hδ).trans h₂)⟩

end Adversarial
