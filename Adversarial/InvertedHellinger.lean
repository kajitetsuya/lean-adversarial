/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/

import Adversarial.HellingerMetric
import Adversarial.LogRatio

/-!
# The distance `h̃` and Lemma S.3, second half

PDF p. 23 and Online Appendix, Lemma S.3 (PDF p. 49).

* `Setting.odds`: the oracle odds `D_θ/(1 − D_θ)`, a version of `dP₀/dP_θ` under `P_θ`.
* `Setting.invertedHellSq`, `Setting.invertedHellDist`: `h̃(θ₁, θ₂)² = P̃₀(√(p₀/p_{θ₁} ∘ T_{θ₁}) −
  √(p₀/p_{θ₂} ∘ T_{θ₂}))²` and its square root. `h̃ ≤ 2`, so Assumption 1's local bound
  `h̃ = O(h)` near `θ₀` holds globally (`Setting.invertedHellDist_le_of_local`).
* `Setting.bernsteinFunSq_log_one_sub_oracle_div_le`: Lemma S.3, second display, with
  constant `4`.
-/

universe u v w

namespace Adversarial

open MeasureTheory
open scoped ENNReal
open EmpiricalProcess (bernsteinFunSq)

namespace Setting

variable {Ω : Type u} {𝒳 𝒵 : Type v} {Θ : Type w} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
  [MeasurableSpace 𝒵] (S : Setting Ω 𝒳 𝒵 Θ)

/-- The oracle odds `D_θ/(1 − D_θ)`, which is `p₀/p_θ` `P_θ`-a.e. (`odds_ae_eq_rnDeriv`). -/
noncomputable def odds (θ : Θ) (x : 𝒳) : ℝ := S.oracle θ x / (1 - S.oracle θ x)

/-- `h̃(θ₁, θ₂)² = P̃₀(√(p₀/p_{θ₁} ∘ T_{θ₁}) − √(p₀/p_{θ₂} ∘ T_{θ₂}))²`, with the oracle odds
`S.odds` for `p₀/p_θ` (PDF p. 23). -/
noncomputable def invertedHellSq (θ₁ θ₂ : Θ) : ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal
    ((Real.sqrt (S.odds θ₁ (S.T θ₁ z)) - Real.sqrt (S.odds θ₂ (S.T θ₂ z))) ^ 2) ∂S.Pz

/-- `h̃(θ₁, θ₂)`. -/
noncomputable def invertedHellDist (θ₁ θ₂ : Θ) : ℝ := Real.sqrt (S.invertedHellSq θ₁ θ₂).toReal

/-- The oracle odds are a version of `dP₀/dP_θ` under `P_θ`. -/
theorem odds_ae_eq_rnDeriv (θ : Θ) :
    S.odds θ =ᵐ[S.model θ] fun x => (S.P₀.rnDeriv (S.model θ) x).toReal := by
  have hac : S.model θ ≪ S.P₀ + S.model θ :=
    Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)
  -- `dP₀/dQ + dP_θ/dQ = 1`, `Q`-a.e., with `Q = P₀ + P_θ`.
  have hsum : ∀ᵐ x ∂(S.P₀ + S.model θ), S.P₀.rnDeriv (S.P₀ + S.model θ) x +
      (S.model θ).rnDeriv (S.P₀ + S.model θ) x = 1 := by
    filter_upwards [Measure.rnDeriv_add' S.P₀ (S.model θ) (S.P₀ + S.model θ),
      Measure.rnDeriv_self (S.P₀ + S.model θ)] with x h1 h2
    rw [Pi.add_apply, h2] at h1
    exact h1.symm
  filter_upwards [hac.ae_le hsum, Measure.rnDeriv_mul_rnDeriv' (μ := S.P₀) hac,
    Measure.rnDeriv_pos hac, hac.ae_le (Measure.rnDeriv_ne_top (S.model θ) (S.P₀ + S.model θ)),
    hac.ae_le (Measure.rnDeriv_ne_top S.P₀ (S.P₀ + S.model θ))] with x hs hm hpos hP hP₀
  have hm' : S.P₀.rnDeriv (S.model θ) x * (S.model θ).rnDeriv (S.P₀ + S.model θ) x =
      S.P₀.rnDeriv (S.P₀ + S.model θ) x := hm
  have h1 : 1 - (S.P₀.rnDeriv (S.P₀ + S.model θ) x).toReal =
      ((S.model θ).rnDeriv (S.P₀ + S.model θ) x).toReal := by
    rw [← ENNReal.toReal_one, ← hs, ENNReal.toReal_add hP₀ hP]
    ring
  have hb : 0 < ((S.model θ).rnDeriv (S.P₀ + S.model θ) x).toReal :=
    ENNReal.toReal_pos hpos.ne' hP
  change (S.P₀.rnDeriv (S.P₀ + S.model θ) x).toReal /
    (1 - (S.P₀.rnDeriv (S.P₀ + S.model θ) x).toReal) = _
  rw [h1, ← hm', ENNReal.toReal_mul, mul_div_cancel_right₀ _ hb.ne']

/-- `h̃` is symmetric. -/
theorem invertedHellSq_comm (θ₁ θ₂ : Θ) : S.invertedHellSq θ₁ θ₂ = S.invertedHellSq θ₂ θ₁ := by
  refine lintegral_congr fun z => ?_
  rw [sub_sq_comm]

/-- `h̃(θ, θ) = 0`. -/
theorem invertedHellSq_self (θ : Θ) : S.invertedHellSq θ θ = 0 := by
  simp [invertedHellSq]

/-- The odds composed with `T_θ` are measurable. -/
private theorem measurable_odds_comp (θ : Θ) :
    Measurable fun z => ENNReal.ofReal (S.odds θ (S.T θ z)) := by
  have hD : Measurable (S.oracle θ) := measurable_oracleDisc
  have h : Measurable (S.odds θ) := hD.div (measurable_const.sub hD)
  exact (h.comp (S.measurable_T θ)).ennreal_ofReal

/-- `P̃₀[odds_θ ∘ T_θ] = P_θ[p₀/p_θ] ≤ 1`. -/
private theorem lintegral_odds_le_one (θ : Θ) :
    ∫⁻ z, ENNReal.ofReal (S.odds θ (S.T θ z)) ∂S.Pz ≤ 1 := by
  have hD : Measurable (S.oracle θ) := measurable_oracleDisc
  have h : Measurable (S.odds θ) := hD.div (measurable_const.sub hD)
  calc ∫⁻ z, ENNReal.ofReal (S.odds θ (S.T θ z)) ∂S.Pz
      = ∫⁻ x, ENNReal.ofReal (S.odds θ x) ∂S.model θ :=
        (lintegral_map h.ennreal_ofReal (S.measurable_T θ)).symm
    _ = ∫⁻ x, S.P₀.rnDeriv (S.model θ) x ∂S.model θ := by
        refine lintegral_congr_ae ?_
        filter_upwards [S.odds_ae_eq_rnDeriv θ, Measure.rnDeriv_ne_top S.P₀ (S.model θ)]
          with x h1 h2
        rw [h1, ENNReal.ofReal_toReal h2]
    _ ≤ S.P₀ Set.univ := Measure.lintegral_rnDeriv_le
    _ = 1 := measure_univ

/-- `(√a)² ≤ a` after `ENNReal.ofReal` (both sides are `0` when `a < 0`). -/
private theorem ofReal_sqrt_sq_le (a : ℝ) :
    ENNReal.ofReal (Real.sqrt a ^ 2) ≤ ENNReal.ofReal a := by
  rcases le_total 0 a with ha | ha
  · rw [Real.sq_sqrt ha]
  · rw [Real.sqrt_eq_zero'.2 ha]
    simp

/-- `h̃² ≤ 4`. -/
theorem invertedHellSq_le_four (θ₁ θ₂ : Θ) : S.invertedHellSq θ₁ θ₂ ≤ 4 := by
  calc S.invertedHellSq θ₁ θ₂
      ≤ ∫⁻ z, (2 * ENNReal.ofReal (S.odds θ₁ (S.T θ₁ z)) +
          2 * ENNReal.ofReal (S.odds θ₂ (S.T θ₂ z))) ∂S.Pz := by
        refine lintegral_mono fun z => ?_
        set a := Real.sqrt (S.odds θ₁ (S.T θ₁ z))
        set b := Real.sqrt (S.odds θ₂ (S.T θ₂ z))
        calc ENNReal.ofReal ((a - b) ^ 2) ≤ ENNReal.ofReal (2 * a ^ 2 + 2 * b ^ 2) :=
              ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (a + b)])
          _ = 2 * ENNReal.ofReal (a ^ 2) + 2 * ENNReal.ofReal (b ^ 2) := by
              rw [ENNReal.ofReal_add (by positivity) (by positivity),
                ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num),
                ENNReal.ofReal_ofNat]
          _ ≤ _ := by gcongr 2 * ?_ + 2 * ?_ <;> exact ofReal_sqrt_sq_le _
    _ = 2 * ∫⁻ z, ENNReal.ofReal (S.odds θ₁ (S.T θ₁ z)) ∂S.Pz +
          2 * ∫⁻ z, ENNReal.ofReal (S.odds θ₂ (S.T θ₂ z)) ∂S.Pz := by
        rw [lintegral_add_left ((S.measurable_odds_comp θ₁).const_mul 2),
          lintegral_const_mul' _ _ (by norm_num), lintegral_const_mul' _ _ (by norm_num)]
    _ ≤ 2 * 1 + 2 * 1 := by
        gcongr <;> exact S.lintegral_odds_le_one _
    _ = 4 := by norm_num

/-- `h̃ ≥ 0`. -/
theorem invertedHellDist_nonneg (θ₁ θ₂ : Θ) : 0 ≤ S.invertedHellDist θ₁ θ₂ :=
  Real.sqrt_nonneg _

/-- `h̃ ≤ 2`. -/
theorem invertedHellDist_le_two (θ₁ θ₂ : Θ) : S.invertedHellDist θ₁ θ₂ ≤ 2 := by
  have h4 : (S.invertedHellSq θ₁ θ₂).toReal ≤ 4 := by
    simpa using ENNReal.toReal_mono (by norm_num) (S.invertedHellSq_le_four θ₁ θ₂)
  calc S.invertedHellDist θ₁ θ₂ ≤ Real.sqrt 4 := Real.sqrt_le_sqrt h4
    _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Assumption 1's `h̃ = O(h)` near `θ₀` holds globally, since `h̃ ≤ 2`. -/
theorem invertedHellDist_le_of_local (θ₀ : Θ) {C η : ℝ} (_hC : 0 ≤ C) (hη : 0 < η)
    (hloc : ∀ θ, hellDist (S.model θ) (S.model θ₀) < η →
      S.invertedHellDist θ θ₀ ≤ C * hellDist (S.model θ) (S.model θ₀)) :
    ∀ θ, S.invertedHellDist θ θ₀ ≤ max C (2 / η) * hellDist (S.model θ) (S.model θ₀) := by
  intro θ
  have hh := hellDist_nonneg (S.model θ) (S.model θ₀)
  rcases lt_or_ge (hellDist (S.model θ) (S.model θ₀)) η with hlt | hge
  · exact (hloc θ hlt).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hh)
  · calc S.invertedHellDist θ θ₀ ≤ 2 := S.invertedHellDist_le_two θ θ₀
      _ = 2 / η * η := by field_simp
      _ ≤ 2 / η * hellDist (S.model θ) (S.model θ₀) := by gcongr
      _ ≤ max C (2 / η) * hellDist (S.model θ) (S.model θ₀) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) hh

/-- `1 − D_θ ∘ T_θ > 0`, `P̃₀`-a.e.: `1 − D_θ` is, `(P₀ + P_θ)`-a.e., the oracle
discriminator of `P_θ` against `P₀`, which is positive `P_θ`-a.e. -/
theorem one_sub_oracle_pos_ae (θ : Θ) :
    ∀ᵐ z ∂S.Pz, 0 < 1 - S.oracle θ (S.T θ z) := by
  have hac : S.model θ ≪ S.P₀ + S.model θ :=
    Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)
  have h : ∀ᵐ x ∂S.model θ, 0 < 1 - S.oracle θ x := by
    filter_upwards [oracleDisc_pos_ae (P₀ := S.model θ) (P := S.P₀),
      hac.ae_le (oracleDisc_add_swap_ae (P₀ := S.P₀) (P := S.model θ))] with x h1 h2
    simp only [oracle]
    linarith
  exact ae_of_ae_map (S.measurable_T θ).aemeasurable h

/-- `1/(1 + d/(1 − d)) = 1 − d` for `d < 1`. -/
private theorem one_div_one_add_odds {d : ℝ} (hd : 0 < 1 - d) :
    1 / (1 + d / (1 - d)) = 1 - d := by
  field_simp
  ring

/-- **Lemma S.3**, second display, with constant `4` (item 5 of `docs/Deviations.md`):
`‖log((1 − D_{θ₁}) ∘ T_{θ₁} / (1 − D_{θ₂}) ∘ T_{θ₂})‖²_{P̃₀,B} ≤ 4 h̃(θ₁, θ₂)²`. -/
theorem bernsteinFunSq_log_one_sub_oracle_div_le (θ₁ θ₂ : Θ) :
    bernsteinFunSq S.Pz (fun z =>
      Real.log ((1 - S.oracle θ₁ (S.T θ₁ z)) / (1 - S.oracle θ₂ (S.T θ₂ z)))) ≤
      4 * S.invertedHellSq θ₁ θ₂ := by
  have hD : ∀ θ x, 0 ≤ S.oracle θ x := fun _ _ => oracleDisc_nonneg _
  unfold bernsteinFunSq invertedHellSq
  rw [← lintegral_const_mul' _ _ (by norm_num : (4 : ℝ≥0∞) ≠ ∞)]
  refine lintegral_mono_ae ?_
  filter_upwards [S.one_sub_oracle_pos_ae θ₁, S.one_sub_oracle_pos_ae θ₂] with z h₁ h₂
  -- With `b, c` the odds, `1 − D_{θᵢ} = 1/(1 + ·)`; apply `mul_bernsteinKernel_log_le` at `a = 1`.
  have hb : 0 ≤ S.odds θ₁ (S.T θ₁ z) := div_nonneg (hD _ _) h₁.le
  have hc : 0 ≤ S.odds θ₂ (S.T θ₂ z) := div_nonneg (hD _ _) h₂.le
  have e₁ : 1 / (1 + S.odds θ₁ (S.T θ₁ z)) = 1 - S.oracle θ₁ (S.T θ₁ z) :=
    one_div_one_add_odds h₁
  have e₂ : 1 / (1 + S.odds θ₂ (S.T θ₂ z)) = 1 - S.oracle θ₂ (S.T θ₂ z) :=
    one_div_one_add_odds h₂
  have h := mul_bernsteinKernel_log_le one_pos hb hc
  rw [one_mul, e₁, e₂] at h
  refine (ENNReal.ofReal_le_ofReal h).trans_eq ?_
  rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]

end Setting

end Adversarial
