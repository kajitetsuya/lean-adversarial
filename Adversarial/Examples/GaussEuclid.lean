/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/

import Adversarial.Examples.GaussRate
import Adversarial.NormalitySubset
import EmpiricalProcess.Literature.ConvexRegressionBoundary

/-!
# The Gaussian location model in `ℝ¹`

Theorem 3 is stated for `Θ ⊂ ℝᵏ`, so the model of `GaussLocation.lean` is moved to
`Θ = closedBall 0 1 ⊂ EuclideanSpace ℝ (Fin 1)` through `θ ↦ θ 0`, and then extended to all of
`ℝ¹` by `Setting.extend` (`NormalitySubset.lean`) around `θ₀ = 0` with radius `1`.

* `GaussLoc.ParamE`, `GaussLoc.ofE`, `GaussLoc.toE`: the parameter ball and the two maps
  between it and `Θ = [−1, 1]`;
* `GaussLoc.settingE`: the model on the ball, `T_θ z = z + θ 0`;
* `GaussLoc.nearMinOrthE`, `GaussLoc.rateE`: Assumption 3 for `θ̂ = toE θ̂` and
  `√n ‖θ̂_n − θ₀‖ = O*_P(1)` by E2 and E4;
* `GaussLoc.ext`: the extension to `ℝ¹`, with `ext_model`, `ext_T`: on `‖θ‖ ≤ 1` it is
  `N(θ 0, 1)`, `T_θ z = z + θ 0`;
* `GaussLoc.discX`: the oracle version `Λ((θ 0)²/2 − θ 0 x)` (on the ball) for the extension;
* `GaussLoc.nearMinOrth_ext`: Assumption 3 for the extension;
* vocabulary shared by the Gaussian files: `abs_apply_le_norm`,
  `pow_le_exp_mul`, `norm_θ₀E_le`, `norm_lt_of_mem_ball`, `ext_model_eq`, `ext_model_θ₀E`,
  `ext_P₀_eq_model` (`P₀ = P_{θ₀}`), `ext_T_θ₀E` (`T_{θ₀} z = z`).
-/

namespace Adversarial.GaussLoc

open MeasureTheory ProbabilityTheory Filter Metric Adversarial.Setting
open scoped Topology
open EmpiricalProcess.MEstimators (BoundedOuterProb TendstoZeroOuterProb)
open EmpiricalProcess.ConvexRegression (norm_eq_abs_apply_zero)

local notation "E1" => EuclideanSpace ℝ (Fin 1)

/-- The parameter ball `closedBall 0 1 ⊂ ℝ¹`. -/
noncomputable abbrev ParamE : Set E1 := Metric.closedBall 0 1

/-! ### Vocabulary -/

/-- `|θ 0| ≤ ‖θ‖` on `ℝ¹`. -/
theorem abs_apply_le_norm (θ : E1) : |θ 0| ≤ ‖θ‖ :=
  (norm_eq_abs_apply_zero θ).ge

/-- `Yⁿ ≤ e^{nY}` for `Y ≥ 0`. -/
theorem pow_le_exp_mul {Y : ℝ} (hY : 0 ≤ Y) (n : ℕ) : Y ^ n ≤ Real.exp (n * Y) := by
  rw [Real.exp_natCast_mul]
  exact pow_le_pow_left₀ hY (by linarith [Real.add_one_le_exp Y]) n

/-! ### The model on the ball -/

/-- The point `θ 0 ∈ [−1, 1]` of the ball's point `θ`. -/
def ofE (θ : ParamE) : Param :=
  ⟨(θ : E1) 0, abs_le.1 ((abs_apply_le_norm _).trans (mem_closedBall_zero_iff.1 θ.2))⟩

/-- The point `single 0 t` of the ball for `t ∈ [−1, 1]`. -/
noncomputable def toE (t : Param) : ParamE :=
  ⟨EuclideanSpace.single 0 (t : ℝ), by
    rw [mem_closedBall_zero_iff, PiLp.norm_single, Real.norm_eq_abs]
    exact abs_le.2 t.2⟩

theorem ofE_toE (t : Param) : ofE (toE t) = t :=
  Subtype.ext (by simp [ofE, toE])

/-- The model on the ball: `T_θ z = z + θ 0`. -/
noncomputable def settingE : Setting Ω ℝ ℝ ParamE :=
  { setting with
    T := fun θ => setting.T (ofE θ)
    measurable_T := fun θ => setting.measurable_T (ofE θ) }

theorem settingE_model (θ : ParamE) : settingE.model θ = setting.model (ofE θ) :=
  rfl

theorem settingE_sampleCrit (n : ℕ) (θ : ParamE) (D : ℝ → ℝ) (ω : Ω) :
    settingE.sampleCrit n θ D ω = setting.sampleCrit n (ofE θ) D ω :=
  rfl

/-- The true parameter `θ₀ = 0` of the ball. -/
def θ₀E : ParamE := ⟨0, mem_closedBall_self zero_le_one⟩

theorem θ₀E_coe : (θ₀E : E1) = 0 :=
  rfl

theorem ofE_θ₀E : ofE θ₀E = θ₀ :=
  rfl

/-- `‖θ₀‖ ≤ 1`. -/
theorem norm_θ₀E_le : ‖(θ₀E : E1)‖ ≤ 1 := by
  rw [θ₀E_coe, norm_zero]
  exact zero_le_one

/-- A point of the open ball of radius `1` around `θ₀` has norm `< 1`. -/
theorem norm_lt_of_mem_ball {θ : E1} (hθ : θ ∈ Metric.ball (θ₀E : E1) 1) : ‖θ‖ < 1 := by
  rwa [θ₀E_coe, mem_ball_zero_iff] at hθ

/-- The oracle version `D_θ = Λ((θ 0)²/2 − θ 0 x)` on the ball. -/
noncomputable def discE (θ : ParamE) : ℝ → ℝ := disc (ofE θ)

/-- The exact minimizer of `GaussConsistency.lean`, as a point of the ball. -/
noncomputable def θhatE (n : ℕ) (ω : Ω) : ParamE := toE (θhat n ω)

theorem isDisc_discE (θ : ParamE) : IsDisc (discE θ) :=
  isDisc_disc _

theorem discE_ae_eq (θ : ParamE) :
    discE θ =ᵐ[settingE.P₀ + settingE.model θ] settingE.oracle θ :=
  disc_ae_eq _

/-- `θ̂_n` minimizes `θ ↦ 𝕄_θ(D_θ)` on the ball. -/
private theorem θhatE_le (n : ℕ) (ω : Ω) (θ : ParamE) :
    settingE.sampleCrit n (θhatE n ω) (discE (θhatE n ω)) ω ≤
      settingE.sampleCrit n θ (discE θ) ω := by
  simp only [settingE_sampleCrit, discE, θhatE, ofE_toE]
  exact θhat_le n ω (ofE θ)

/-- `R_n = 0` is `o*_P(n⁻¹)`. -/
private theorem tendstoZero_zero :
    TendstoZeroOuterProb (fun _ => settingE.μ) (fun n (_ : Ω) => (n : ℝ) * 0) := by
  intro ε hε
  have h : ∀ n : ℕ, {ω : Ω | ε < |(n : ℝ) * 0|} = ∅ := fun n =>
    Set.eq_empty_of_forall_notMem fun ω hω => by
      have h1 : ε < |(n : ℝ) * 0| := hω
      rw [mul_zero, abs_zero] at h1
      linarith
  simp_rw [h, measure_empty]
  exact tendsto_const_nhds

/-- `η_n √n = √n → ∞`. -/
private theorem tendsto_one_mul_sqrt :
    Tendsto (fun n : ℕ => (1 : ℝ) * Real.sqrt n) atTop atTop := by
  simp only [one_mul]
  exact Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop

/-- **Assumption 3** on the ball, with `η_n = 1` and `R_n = 0`. -/
theorem nearMinOrthE : settingE.NearMinOrth θ₀E discE (fun _ _ => discE) θhatE :=
  ⟨fun _ => 1, tendsto_one_mul_sqrt, fun _ _ => 0, tendstoZero_zero, fun n ω θ _ =>
    ⟨by rw [add_zero]; exact θhatE_le n ω θ, by rw [sub_self, neg_zero]⟩⟩

/-- The rate on the ball: `√n ‖θ̂_n − θ₀‖ = O*_P(1)`, by E2 and E4. -/
theorem rateE :
    BoundedOuterProb (fun _ => settingE.μ) fun n ω =>
      Real.sqrt n * ‖(θhatE n ω : E1) - (θ₀E : E1)‖ := by
  refine BoundedOuterProb.of_abs_le (c := 3) generator_rate
    (Eventually.of_forall fun n ω => ?_)
  rw [θ₀E_coe, sub_zero, θhatE, toE]
  change |Real.sqrt n * ‖EuclideanSpace.single 0 ((θhat n ω : Param) : ℝ)‖| ≤ _
  rw [PiLp.norm_single, Real.norm_eq_abs, abs_mul, abs_abs, abs_mul,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  have h3 := (abs_le_three_mul_hellDist (θhat n ω)).trans
    (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num : (0 : ℝ) ≤ 3))
  calc _ ≤ Real.sqrt n * (3 * |hellDist (setting.model (θhat n ω)) (setting.model θ₀)|) :=
        mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg _)
    _ = _ := by ring

/-! ### The extension to `ℝ¹` -/

/-- The closed ball of radius `1` around `θ₀` is `Θ`. -/
theorem hrE : Metric.closedBall (θ₀E : E1) 1 ⊆ ParamE :=
  fun _ h => by rwa [θ₀E_coe] at h

/-- The extension of `settingE` to `ℝ¹` around `θ₀ = 0` with radius `1`. -/
noncomputable def ext : Setting Ω ℝ ℝ E1 := settingE.extend (θ₀E : E1) zero_le_one hrE

/-- The oracle version for the extension, `D_θ = D_{ρ(θ)}`. -/
noncomputable def discX (θ : E1) : ℝ → ℝ := discE (extendPt (θ₀E : E1) zero_le_one hrE θ)

theorem extendPt_eq (θ : ParamE) : extendPt (θ₀E : E1) zero_le_one hrE θ = θ :=
  extendPt_of_mem (θ₀E : E1) zero_le_one hrE θ (by rw [θ₀E_coe]; exact θ.2)

/-- On the ball, `ρ(θ) = θ`. -/
private theorem coe_extendPt {θ : E1} (hθ : ‖θ‖ ≤ 1) :
    (extendPt (θ₀E : E1) zero_le_one hrE θ : E1) = θ :=
  ballProj_of_mem (by rw [θ₀E_coe, mem_closedBall_zero_iff]; exact hθ)

/-- The extension's model is that of `setting` at `ofE (ρ(θ))`, for every `θ`. -/
theorem ext_model_eq (θ : E1) :
    ext.model θ = setting.model (ofE (extendPt (θ₀E : E1) zero_le_one hrE θ)) :=
  rfl

theorem ext_model (θ : E1) (hθ : ‖θ‖ ≤ 1) : ext.model θ = gaussianReal (θ 0) 1 := by
  rw [ext_model_eq, model_eq]
  change gaussianReal ((extendPt (θ₀E : E1) zero_le_one hrE θ : E1) 0) 1 = _
  rw [coe_extendPt hθ]

theorem ext_P₀ : ext.P₀ = gaussianReal 0 1 :=
  rfl

theorem ext_Pz : ext.Pz = gaussianReal 0 1 :=
  rfl

theorem ext_model_θ₀E : ext.model (θ₀E : E1) = gaussianReal 0 1 := by
  rw [ext_model _ norm_θ₀E_le, θ₀E_coe]
  rfl

/-- Correct specification: `P₀ = P_{θ₀}`. -/
theorem ext_P₀_eq_model : ext.P₀ = ext.model (θ₀E : E1) := by
  rw [ext_model_θ₀E, ext_P₀]

theorem ext_T (θ : E1) (hθ : ‖θ‖ ≤ 1) (z : ℝ) : ext.T θ z = z + θ 0 := by
  change z + (extendPt (θ₀E : E1) zero_le_one hrE θ : E1) 0 = _
  rw [coe_extendPt hθ]

theorem ext_T_θ₀E (z : ℝ) : ext.T (θ₀E : E1) z = z := by
  rw [ext_T _ norm_θ₀E_le, θ₀E_coe]
  simp

theorem isDisc_discX (θ : E1) : IsDisc (discX θ) :=
  isDisc_discE _

theorem discX_ae_eq (θ : E1) : discX θ =ᵐ[ext.P₀ + ext.model θ] ext.oracle θ :=
  discE_ae_eq _

theorem discX_eq (θ : E1) (hθ : ‖θ‖ ≤ 1) (x : ℝ) :
    discX θ x = Real.sigmoid ((θ 0) ^ 2 / 2 - θ 0 * x) := by
  change Real.sigmoid (((extendPt (θ₀E : E1) zero_le_one hrE θ : E1) 0) ^ 2 / 2 -
    (extendPt (θ₀E : E1) zero_le_one hrE θ : E1) 0 * x) = _
  rw [coe_extendPt hθ]

theorem discX_zero : discX (θ₀E : E1) = fun _ => 1 / 2 := by
  funext x
  rw [discX_eq _ norm_θ₀E_le, θ₀E_coe]
  simp [Real.sigmoid_zero]

/-- The extended criterion at `D_θ` is that of `settingE` at `ρ(θ)`. -/
private theorem ext_sampleCrit_discX (n : ℕ) (θ : E1) (ω : Ω) :
    ext.sampleCrit n θ (discX θ) ω = settingE.sampleCrit n (extendPt (θ₀E : E1) zero_le_one hrE θ)
      (discE (extendPt (θ₀E : E1) zero_le_one hrE θ)) ω :=
  rfl

/-- **Assumption 3** for the extension, with `η_n = 1` and `R_n = 0`. -/
theorem nearMinOrth_ext :
    ext.NearMinOrth (θ₀E : E1) discX (fun _ _ => discX) fun n ω => (θhatE n ω : E1) :=
  ⟨fun _ => 1, tendsto_one_mul_sqrt, fun _ _ => 0, tendstoZero_zero, fun n ω θ _ =>
    ⟨by rw [add_zero, ext_sampleCrit_discX, ext_sampleCrit_discX, extendPt_eq]
        exact θhatE_le n ω _,
      by rw [sub_self, neg_zero]⟩⟩

end Adversarial.GaussLoc
