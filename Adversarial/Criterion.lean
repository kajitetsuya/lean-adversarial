/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/

import Adversarial.Distance
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Criteria and the optimality of the oracle discriminator

The population criterion of the adversarial estimator is `M_θ(D) = P₀ log D + P_θ log(1 − D)`.
A Bochner integral of a non-integrable function is `0` in Lean, so the criterion is carried as
the `ℝ≥0∞`-valued cross-entropy loss `popLoss = −M_θ`, which may be `∞`; `popCrit` is the real
criterion, and the two agree whenever the loss is finite and both log terms are nonpositive almost
everywhere, in particular for sieve discriminators and for the oracle `D_θ`.

The oracle discriminator `D_θ` minimizes the loss, with curvature
`M_θ(D) − M_θ(D_θ) ≤ −d_θ(D, D_θ)²` (paper, Online Appendix, proof of Theorem S.2, first
display), and its loss is at most `2 log 2`, with equality at a correctly specified model.
-/

namespace Adversarial

open MeasureTheory
open scoped ENNReal

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P₀ P : Measure 𝒳} {D : 𝒳 → ℝ}

/-- Cross-entropy loss `−M_θ(D) ∈ [0, ∞]`. -/
noncomputable def popLoss (P₀ P : Measure 𝒳) (D : 𝒳 → ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (-Real.log (D x)) ∂P₀ + ∫⁻ x, ENNReal.ofReal (-Real.log (1 - D x)) ∂P

/-- `M_θ(D) = P₀ log D + P_θ log(1 − D)`; meaningful only when `popLoss` is finite. -/
noncomputable def popCrit (P₀ P : Measure 𝒳) (D : 𝒳 → ℝ) : ℝ :=
  ∫ x, Real.log (D x) ∂P₀ + ∫ x, Real.log (1 - D x) ∂P

/-- Sample criterion `𝕄_θ(D)` on actual data `x` and synthetic data `y`. -/
noncomputable def empCrit {n m : ℕ} (D : 𝒳 → ℝ) (x : Fin n → 𝒳) (y : Fin m → 𝒳) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i, Real.log (D (x i)) + (m : ℝ)⁻¹ * ∑ j, Real.log (1 - D (y j))

/-- `M_θ(D)` depends on `D` only up to `(P₀ + P)`-null sets. -/
theorem popCrit_congr_ae {D' : 𝒳 → ℝ} (h : D =ᵐ[P₀ + P] D') :
    popCrit P₀ P D = popCrit P₀ P D' := by
  have h₀ : D =ᵐ[P₀] D' := ae_mono (Measure.le_add_right le_rfl) h
  have h₁ : D =ᵐ[P] D' := ae_mono (Measure.le_add_left le_rfl) h
  rw [popCrit, popCrit,
    integral_congr_ae (g := fun x => Real.log (D' x)) (h₀.mono fun x hx => by simp only [hx]),
    integral_congr_ae (g := fun x => Real.log (1 - D' x)) (h₁.mono fun x hx => by simp only [hx])]

/-- When the loss is finite, the criterion is minus the loss, for any measurable `D` whose log
terms are nonpositive almost everywhere (`log D ≤ 0` under `P₀`, `log (1 − D) ≤ 0` under `P`). -/
theorem popCrit_eq_neg_toReal_popLoss_of_ae (hD : Measurable D)
    (h₀ : ∀ᵐ x ∂P₀, Real.log (D x) ≤ 0) (h₁ : ∀ᵐ x ∂P, Real.log (1 - D x) ≤ 0)
    (h : popLoss P₀ P D ≠ ∞) :
    popCrit P₀ P D = -(popLoss P₀ P D).toReal := by
  have e₁ : ∫ x, -Real.log (D x) ∂P₀ = (∫⁻ x, ENNReal.ofReal (-Real.log (D x)) ∂P₀).toReal :=
    integral_eq_lintegral_of_nonneg_ae (h₀.mono fun _ hx => neg_nonneg.2 hx)
      hD.log.neg.aestronglyMeasurable
  have e₂ : ∫ x, -Real.log (1 - D x) ∂P =
      (∫⁻ x, ENNReal.ofReal (-Real.log (1 - D x)) ∂P).toReal :=
    integral_eq_lintegral_of_nonneg_ae (h₁.mono fun _ hx => neg_nonneg.2 hx)
      (measurable_const.sub hD).log.neg.aestronglyMeasurable
  rw [popLoss, ne_eq, ENNReal.add_eq_top, not_or] at h
  rw [popCrit, popLoss, ENNReal.toReal_add h.1 h.2, ← e₁, ← e₂, integral_neg, integral_neg]
  ring

/-- When the loss is finite, the criterion is minus the loss. -/
theorem popCrit_eq_neg_toReal_popLoss (hD : IsDisc D) (h : popLoss P₀ P D ≠ ∞) :
    popCrit P₀ P D = -(popLoss P₀ P D).toReal :=
  popCrit_eq_neg_toReal_popLoss_of_ae hD.1
    (Filter.Eventually.of_forall fun x => (hD.log_neg x).1.le)
    (Filter.Eventually.of_forall fun x => (hD.log_neg x).2.le) h

/-- The sample criterion of a discriminator is nonpositive. -/
theorem empCrit_nonpos {n m : ℕ} (hD : IsDisc D) (x : Fin n → 𝒳) (y : Fin m → 𝒳) :
    empCrit D x y ≤ 0 := by
  have h₁ : ∑ i, Real.log (D (x i)) ≤ 0 :=
    Finset.sum_nonpos fun i _ => (hD.log_neg (x i)).1.le
  have h₂ : ∑ j, Real.log (1 - D (y j)) ≤ 0 :=
    Finset.sum_nonpos fun j _ => (hD.log_neg (y j)).2.le
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) h₁)
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) h₂)

omit [MeasurableSpace 𝒳] in
/-- With no data, the sample criterion is `0`. -/
theorem empCrit_zero (D : 𝒳 → ℝ) (x : Fin 0 → 𝒳) (y : Fin 0 → 𝒳) : empCrit D x y = 0 := by
  simp [empCrit]

/-- The loss of the constant discriminator `1/2` is `2 log 2`. -/
private theorem popLoss_half [IsProbabilityMeasure P₀] [IsProbabilityMeasure P] :
    popLoss P₀ P (fun _ => 1 / 2) = ENNReal.ofReal (2 * Real.log 2) := by
  have h : 1 - (1 / 2 : ℝ) = 1 / 2 := by norm_num
  rw [popLoss, h, lintegral_const, lintegral_const, measure_univ, measure_univ, mul_one,
    one_div, Real.log_inv, neg_neg, ← ENNReal.ofReal_add (Real.log_nonneg one_le_two)
      (Real.log_nonneg one_le_two), two_mul]

/-- The pointwise inequality behind the curvature of the criterion, from `log y ≤ y − 1` at
`y = √d / √t`: `t (−log t) + (√d − √t)² ≤ t (−log d) + (d − t)`. -/
theorem mul_neg_log_add_sq_le {t d : ℝ} (ht : 0 ≤ t) (hd : 0 < d) :
    t * -Real.log t + (Real.sqrt d - Real.sqrt t) ^ 2 ≤ t * -Real.log d + (d - t) := by
  rcases ht.eq_or_lt with rfl | ht
  · simp [Real.sq_sqrt hd.le]
  obtain ⟨a, ha, rfl⟩ : ∃ a, 0 < a ∧ a ^ 2 = t := ⟨_, Real.sqrt_pos.2 ht, Real.sq_sqrt ht.le⟩
  obtain ⟨b, hb, rfl⟩ : ∃ b, 0 < b ∧ b ^ 2 = d := ⟨_, Real.sqrt_pos.2 hd, Real.sq_sqrt hd.le⟩
  rw [Real.sqrt_sq ha.le, Real.sqrt_sq hb.le, Real.log_pow, Real.log_pow]
  have hlog := Real.log_le_sub_one_of_pos (div_pos hb ha)
  rw [Real.log_div hb.ne' ha.ne'] at hlog
  have key : a * (Real.log b - Real.log a) ≤ b - a := by
    have h := mul_le_mul_of_nonneg_left hlog ha.le
    rwa [mul_sub (a := a) (b := b / a), mul_div_cancel₀ b ha.ne', mul_one] at h
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left key ha.le]

/-- `M_θ(D) − M_θ(D_θ) ≤ −d_θ(D, D_θ)²`, in loss form. -/
theorem popLoss_oracleDisc_add_discDistSq_le [IsProbabilityMeasure P₀] [IsProbabilityMeasure P]
    (hD : IsDisc D) :
    popLoss P₀ P (oracleDisc P₀ P) + discDistSq (P₀ + P) D (oracleDisc P₀ P) ≤ popLoss P₀ P D := by
  -- Integrals against `P₀` and `P` become integrals against `P₀ + P` with densities `D_θ` and
  -- `oracleDisc P P₀ = 1 − D_θ`.
  have hP₀ : ∀ f : 𝒳 → ℝ≥0∞, Measurable f →
      lintegral P₀ f = ∫⁻ x, ENNReal.ofReal (oracleDisc P₀ P x) * f x ∂(P₀ + P) := by
    intro f hf
    calc lintegral P₀ f
        = ∫⁻ x, f x ∂((P₀ + P).withDensity fun x => ENNReal.ofReal (oracleDisc P₀ P x)) := by
          rw [withDensity_oracleDisc]
      _ = _ := lintegral_withDensity_eq_lintegral_mul _ measurable_oracleDisc.ennreal_ofReal hf
  have hP : ∀ f : 𝒳 → ℝ≥0∞, Measurable f →
      lintegral P f = ∫⁻ x, ENNReal.ofReal (oracleDisc P P₀ x) * f x ∂(P₀ + P) := by
    intro f hf
    calc lintegral P f
        = ∫⁻ x, f x ∂((P₀ + P).withDensity fun x => ENNReal.ofReal (oracleDisc P P₀ x)) := by
          rw [add_comm P₀ P, withDensity_oracleDisc]
      _ = _ := lintegral_withDensity_eq_lintegral_mul _ measurable_oracleDisc.ennreal_ofReal hf
  have mθ : Measurable (oracleDisc P₀ P) := measurable_oracleDisc
  have mθ' : Measurable fun x => ENNReal.ofReal (oracleDisc P₀ P x) := mθ.ennreal_ofReal
  have mη' : Measurable fun x => ENNReal.ofReal (oracleDisc P P₀ x) :=
    measurable_oracleDisc.ennreal_ofReal
  have m₁ : Measurable fun x => ENNReal.ofReal (-Real.log (oracleDisc P₀ P x)) :=
    mθ.log.neg.ennreal_ofReal
  have m₂ : Measurable fun x => ENNReal.ofReal (-Real.log (1 - oracleDisc P₀ P x)) :=
    (measurable_const.sub mθ).log.neg.ennreal_ofReal
  have m₃ : Measurable fun x =>
      ENNReal.ofReal ((Real.sqrt (D x) - Real.sqrt (oracleDisc P₀ P x)) ^ 2) :=
    ((hD.1.sqrt.sub mθ.sqrt).pow_const 2).ennreal_ofReal
  have m₄ : Measurable fun x => ENNReal.ofReal (-Real.log (D x)) := hD.1.log.neg.ennreal_ofReal
  have m₅ : Measurable fun x => ENNReal.ofReal (-Real.log (1 - D x)) :=
    (measurable_const.sub hD.1).log.neg.ennreal_ofReal
  have mA : Measurable fun x =>
      ENNReal.ofReal (oracleDisc P₀ P x) * ENNReal.ofReal (-Real.log (oracleDisc P₀ P x)) :=
    mθ'.mul m₁
  have mAB : Measurable fun x =>
      ENNReal.ofReal (oracleDisc P₀ P x) * ENNReal.ofReal (-Real.log (oracleDisc P₀ P x))
        + ENNReal.ofReal (oracleDisc P P₀ x) * ENNReal.ofReal (-Real.log (1 - oracleDisc P₀ P x)) :=
    mA.add (mη'.mul m₂)
  have mE : Measurable fun x =>
      ENNReal.ofReal (oracleDisc P₀ P x) * ENNReal.ofReal (-Real.log (D x)) :=
    mθ'.mul m₄
  calc popLoss P₀ P (oracleDisc P₀ P) + discDistSq (P₀ + P) D (oracleDisc P₀ P)
      = ∫⁻ x, (ENNReal.ofReal (oracleDisc P₀ P x) * ENNReal.ofReal (-Real.log (oracleDisc P₀ P x))
          + ENNReal.ofReal (oracleDisc P P₀ x) * ENNReal.ofReal (-Real.log (1 - oracleDisc P₀ P x)))
          + (ENNReal.ofReal ((Real.sqrt (D x) - Real.sqrt (oracleDisc P₀ P x)) ^ 2)
          + ENNReal.ofReal ((Real.sqrt (1 - D x) - Real.sqrt (1 - oracleDisc P₀ P x)) ^ 2))
          ∂(P₀ + P) := by
        rw [lintegral_add_left mAB, lintegral_add_left mA,
          lintegral_add_left m₃, popLoss, discDistSq, discHellSq, discHellSq, hP₀ _ m₁, hP _ m₂]
    _ ≤ ∫⁻ x, ENNReal.ofReal (oracleDisc P₀ P x) * ENNReal.ofReal (-Real.log (D x))
          + ENNReal.ofReal (oracleDisc P P₀ x) * ENNReal.ofReal (-Real.log (1 - D x))
          ∂(P₀ + P) := by
        refine lintegral_mono_ae ?_
        filter_upwards [oracleDisc_add_swap_ae (P₀ := P₀) (P := P),
          oracleDisc_le_one_ae (P₀ := P₀) (P := P)] with x hsum hle
        set t := oracleDisc P₀ P x
        have ht : 0 ≤ t := oracleDisc_nonneg x
        have ht' : 0 ≤ 1 - t := sub_nonneg.2 hle
        have hη : oracleDisc P P₀ x = 1 - t := by linarith
        have hd := hD.2 x
        have hld := hD.log_neg x
        have e₁ := mul_neg_log_add_sq_le ht hd.1
        have e₂ := mul_neg_log_add_sq_le ht' (sub_pos.2 hd.2)
        have n₁ : 0 ≤ t * -Real.log t := mul_nonneg ht (neg_nonneg.2 (Real.log_nonpos ht hle))
        have n₂ : 0 ≤ (1 - t) * -Real.log (1 - t) :=
          mul_nonneg ht' (neg_nonneg.2 (Real.log_nonpos ht' (by linarith)))
        have n₃ : 0 ≤ t * -Real.log (D x) := mul_nonneg ht (neg_nonneg.2 hld.1.le)
        have n₄ : 0 ≤ (1 - t) * -Real.log (1 - D x) := mul_nonneg ht' (neg_nonneg.2 hld.2.le)
        rw [hη, ← ENNReal.ofReal_mul ht, ← ENNReal.ofReal_mul ht', ← ENNReal.ofReal_mul ht,
          ← ENNReal.ofReal_mul ht', ← ENNReal.ofReal_add n₁ n₂,
          ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
          ← ENNReal.ofReal_add (add_nonneg n₁ n₂) (add_nonneg (sq_nonneg _) (sq_nonneg _)),
          ← ENNReal.ofReal_add n₃ n₄]
        refine ENNReal.ofReal_le_ofReal ?_
        linarith
    _ = popLoss P₀ P D := by
        rw [lintegral_add_left mE, popLoss, hP₀ _ m₄, hP _ m₅]

/-- The oracle discriminator `D_θ` maximizes `M_θ` (minimizes the loss) over discriminators. -/
theorem popLoss_oracleDisc_le [IsProbabilityMeasure P₀] [IsProbabilityMeasure P]
    (hD : IsDisc D) : popLoss P₀ P (oracleDisc P₀ P) ≤ popLoss P₀ P D :=
  le_trans le_self_add (popLoss_oracleDisc_add_discDistSq_le hD)

/-- The oracle's loss is at most `2 log 2`, the loss of the constant discriminator `1/2`. -/
theorem popLoss_oracleDisc_le_two_log_two [IsProbabilityMeasure P₀] [IsProbabilityMeasure P] :
    popLoss P₀ P (oracleDisc P₀ P) ≤ ENNReal.ofReal (2 * Real.log 2) := by
  have hhalf : IsDisc (fun _ : 𝒳 => (1 / 2 : ℝ)) :=
    ⟨measurable_const, fun _ => ⟨by norm_num, by norm_num⟩⟩
  exact popLoss_half (P₀ := P₀) (P := P) ▸ popLoss_oracleDisc_le hhalf

/-- At a correctly specified model (`P = P₀`), the oracle's loss is exactly `2 log 2`. -/
theorem popLoss_oracleDisc_self [IsProbabilityMeasure P₀] :
    popLoss P₀ P₀ (oracleDisc P₀ P₀) = ENNReal.ofReal (2 * Real.log 2) := by
  rw [← popLoss_half (P₀ := P₀) (P := P₀), popLoss, popLoss]
  congr 1 <;> refine lintegral_congr_ae ?_ <;>
    filter_upwards [oracleDisc_self_ae (P₀ := P₀)] with x hx <;> rw [hx]

/-- The oracle's loss is finite. -/
theorem popLoss_oracleDisc_ne_top [IsProbabilityMeasure P₀] [IsProbabilityMeasure P] :
    popLoss P₀ P (oracleDisc P₀ P) ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top popLoss_oracleDisc_le_two_log_two

/-- At the oracle, the real criterion is minus the loss: `M_θ(D_θ) = −popLoss(D_θ)`. The oracle
is not a sieve discriminator (it can be `0` or `1`), but `D_θ ∈ [0, 1]` almost everywhere, so both
log terms are nonpositive almost everywhere. (Moreover `D_θ > 0` `P₀`-a.e. and `1 − D_θ > 0`
`P`-a.e., so neither log term takes the junk value `Real.log 0` on its own data.) -/
theorem popCrit_oracleDisc_eq_neg_toReal_popLoss [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P] :
    popCrit P₀ P (oracleDisc P₀ P) = -(popLoss P₀ P (oracleDisc P₀ P)).toReal := by
  have hac₀ : P₀ ≪ P₀ + P := Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)
  have hac : P ≪ P₀ + P := Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)
  refine popCrit_eq_neg_toReal_popLoss_of_ae measurable_oracleDisc ?_ ?_ popLoss_oracleDisc_ne_top
  · filter_upwards [hac₀.ae_le (oracleDisc_le_one_ae (P₀ := P₀) (P := P))] with x hx
    exact Real.log_nonpos (oracleDisc_nonneg x) hx
  · filter_upwards [hac.ae_le (oracleDisc_le_one_ae (P₀ := P₀) (P := P))] with x hx
    exact Real.log_nonpos (sub_nonneg.2 hx) (sub_le_self _ (oracleDisc_nonneg x))

/-- Value at the optimum, real form: `M_θ(D_θ) ≥ −2 log 2`. -/
theorem neg_two_mul_log_two_le_popCrit_oracleDisc [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P] : -2 * Real.log 2 ≤ popCrit P₀ P (oracleDisc P₀ P) := by
  have h := ENNReal.toReal_le_of_le_ofReal (mul_nonneg zero_le_two (Real.log_nonneg one_le_two))
    (popLoss_oracleDisc_le_two_log_two (P₀ := P₀) (P := P))
  rw [popCrit_oracleDisc_eq_neg_toReal_popLoss]
  linarith

/-- At a correctly specified model (`P = P₀`), `M_θ(D_θ) = −2 log 2`. -/
theorem popCrit_oracleDisc_self [IsProbabilityMeasure P₀] :
    popCrit P₀ P₀ (oracleDisc P₀ P₀) = -2 * Real.log 2 := by
  rw [popCrit_oracleDisc_eq_neg_toReal_popLoss, popLoss_oracleDisc_self,
    ENNReal.toReal_ofReal (mul_nonneg zero_le_two (Real.log_nonneg one_le_two))]
  ring

end Adversarial
