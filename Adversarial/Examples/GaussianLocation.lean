/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/

import Adversarial.CorrectSpecification
import Adversarial.InvertedHellinger
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import EmpiricalProcess.Probability.GeometricBorell
import EmpiricalProcess.BernoulliProcess.SudakovMinoration

/-!
# The Gaussian location model

A concrete `Setting` in which Theorems 1 and 2 apply, with the outside theorems E1, E2, and
E4. The actual data are i.i.d. `N(0, 1)`, the latent shocks are i.i.d. `N(0, 1)` and
independent of them, and the structural map is the shift `T_θ z = z + θ` on `Θ = [−1, 1]`. So
`P_θ = N(θ, 1)` and the model is correctly specified at `θ₀ = 0`. The sample space carries the
two sequences as the two factors of a product of infinite products of `N(0, 1)`.

* `GaussianLocation.setting`: the setting, with `m n = n` synthetic observations;
* `GaussianLocation.model_eq`, `GaussianLocation.model_θ₀`: `P_θ = N(θ, 1)` and `P_{θ₀} = P₀`;
* `GaussianLocation.disc`: the explicit version `D_θ(x) = Λ(θ²/2 − θ x)` of the oracle
  discriminator;
* `GaussianLocation.isDisc_disc`, `GaussianLocation.disc_ae_eq`: it takes values in `(0, 1)` and
  equals `dP₀ / d(P₀ + P_θ)` almost everywhere under `P₀ + P_θ`;
* `GaussianLocation.hellSq_eq`, `GaussianLocation.invertedHellDist_eq`:
  `h(P_θ, P₀)² = 2 − 2 exp(−θ²/8)` and `h̃(θ, θ₀) = h(P_θ, P₀)`;
* `GaussianLocation.abs_le_three_mul_hellDist`, `GaussianLocation.model_ne`: `|θ| ≤ 3 h(P_θ, P₀)`,
  so the model is not degenerate.

Since `φ_θ(x) / φ₀(x) = exp(θ x − θ²/2)` for the densities `φ₀`, `φ_θ` of `N(0, 1)`, `N(θ, 1)`,
`φ₀ / (φ₀ + φ_θ) = Λ(θ²/2 − θ x)`.
-/

namespace Adversarial.GaussianLocation

open MeasureTheory ProbabilityTheory
open scoped ENNReal
open EmpiricalProcess.GeometricBorell (gaussianSeq)
open EmpiricalProcess.BernoulliProcess (integral_exp_mul_gaussianReal_std)

/-- The parameter space `Θ = [−1, 1]`. -/
abbrev Param : Type := Set.Icc (-1 : ℝ) 1

/-- The true parameter `θ₀ = 0`. -/
def θ₀ : Param := ⟨0, by norm_num⟩

/-- The sample space: the actual data sequence and the latent shock sequence. -/
abbrev Ω : Type := (ℕ → ℝ) × (ℕ → ℝ)

/-- Two independent infinite products of `N(0, 1)`. -/
noncomputable def μ : Measure Ω :=
  (Measure.infinitePi fun _ : ℕ => gaussianReal 0 1).prod
    (Measure.infinitePi fun _ : ℕ => gaussianReal 0 1)

private lemma map_fst_μ : μ.map Prod.fst = gaussianSeq := by
  rw [μ, Measure.map_fst_prod, measure_univ, one_smul]

private lemma map_snd_μ : μ.map Prod.snd = gaussianSeq := by
  rw [μ, Measure.map_snd_prod, measure_univ, one_smul]

/-- Each coordinate of a sequence drawn from `gaussianSeq` is `N(0, 1)`. -/
private lemma map_eval_comp {f : Ω → ℕ → ℝ} (hf : Measurable f) (hfμ : μ.map f = gaussianSeq)
    (i : ℕ) :
    μ.map (fun ω => f ω i) = gaussianReal 0 1 := by
  rw [show (fun ω => f ω i) = Function.eval i ∘ f from rfl,
    ← Measure.map_map (measurable_pi_apply i) hf, hfμ]
  exact (measurePreserving_eval_infinitePi _ i).map_eq

/-- The coordinates of a sequence drawn from `gaussianSeq` are independent. -/
private lemma iIndepFun_comp {f : Ω → ℕ → ℝ} (hf : Measurable f)
    (hfμ : μ.map f = gaussianSeq) :
    iIndepFun (fun i ω => f ω i) μ := by
  have : IsProbabilityMeasure μ := by rw [μ]; infer_instance
  refine (iIndepFun_iff_map_fun_eq_infinitePi_map (X := fun i ω => f ω i)
    fun i => (measurable_pi_apply i).comp hf).2 ?_
  simp_rw [map_eval_comp hf hfμ]
  exact hfμ

/-- The Gaussian location setting: `X i ~ N(0, 1)`, `Z i ~ N(0, 1)`, `T θ z = z + θ`. -/
noncomputable def setting : Setting Ω ℝ ℝ Param where
  μ := μ
  P₀ := gaussianReal 0 1
  Pz := gaussianReal 0 1
  X i ω := ω.1 i
  Z i ω := ω.2 i
  T θ z := z + θ
  m n := n
  prob_μ := by rw [μ]; infer_instance
  measurable_X i := (measurable_pi_apply i).comp measurable_fst
  measurable_Z i := (measurable_pi_apply i).comp measurable_snd
  measurable_T θ := measurable_add_const _
  law_X := map_eval_comp measurable_fst map_fst_μ
  law_Z := map_eval_comp measurable_snd map_snd_μ
  indep_X := iIndepFun_comp measurable_fst map_fst_μ
  indep_Z := iIndepFun_comp measurable_snd map_snd_μ
  indep_XZ := indepFun_prod (X := id) (Y := id) measurable_id measurable_id

/-- The explicit oracle version `D_θ(x) = Λ(θ²/2 − θ x)`. -/
noncomputable def disc (θ : Param) (x : ℝ) : ℝ := Real.sigmoid ((θ : ℝ) ^ 2 / 2 - θ * x)

/-- The model at `θ` is `N(θ, 1)`. -/
theorem model_eq (θ : Param) : setting.model θ = gaussianReal θ 1 := by
  change (gaussianReal 0 1).map (· + (θ : ℝ)) = _
  rw [gaussianReal_map_add_const, zero_add]

/-- The model is correctly specified at `θ₀`. -/
theorem model_θ₀ : setting.model θ₀ = setting.P₀ := by
  rw [model_eq]
  rfl

/-- `D_θ` is a discriminator: measurable, with values in `(0, 1)`. -/
theorem isDisc_disc (θ : Param) : IsDisc (disc θ) :=
  ⟨Continuous.measurable (by unfold disc; fun_prop),
    fun _ => ⟨Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩⟩

/-- `(φ₀ + φ_θ) Λ(θ²/2 − θ x) = φ₀`, since `φ_θ = φ₀ exp(θ x − θ²/2)`. -/
private lemma pdf_add_mul_disc (θ : Param) (x : ℝ) :
    (gaussianPDFReal 0 1 x + gaussianPDFReal θ 1 x) * disc θ x = gaussianPDFReal 0 1 x := by
  have he : gaussianPDFReal θ 1 x =
      gaussianPDFReal 0 1 x * Real.exp (-((θ : ℝ) ^ 2 / 2 - θ * x)) := by
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, mul_assoc, ← Real.exp_add]
    congr 2
    ring
  rw [he, disc, Real.sigmoid_def]
  field_simp

/-- `D_θ` is a version of the oracle discriminator `dP₀ / d(P₀ + P_θ)`. -/
theorem disc_ae_eq (θ : Param) : disc θ =ᵐ[setting.P₀ + setting.model θ] setting.oracle θ := by
  have hm : Measurable fun x => ENNReal.ofReal (disc θ x) := (isDisc_disc θ).1.ennreal_ofReal
  -- `D_θ` is a density of `P₀` against `P₀ + P_θ`, both being densities against Lebesgue.
  have hw : (setting.P₀ + setting.model θ).withDensity (fun x => ENNReal.ofReal (disc θ x)) =
      setting.P₀ := by
    rw [model_eq]
    change (gaussianReal 0 1 + gaussianReal θ 1).withDensity _ = gaussianReal 0 1
    have h₀ := measurable_gaussianPDF 0 1
    rw [gaussianReal_of_var_ne_zero _ one_ne_zero, gaussianReal_of_var_ne_zero _ one_ne_zero,
      ← withDensity_add_left h₀, ← withDensity_mul _ (h₀.add (measurable_gaussianPDF _ _)) hm]
    congr 1
    funext x
    simp only [Pi.add_apply, Pi.mul_apply, gaussianPDF]
    rw [← ENNReal.ofReal_add (gaussianPDFReal_nonneg _ _ _) (gaussianPDFReal_nonneg _ _ _),
      ← ENNReal.ofReal_mul (add_nonneg (gaussianPDFReal_nonneg _ _ _)
        (gaussianPDFReal_nonneg _ _ _)), pdf_add_mul_disc]
  have h := Measure.rnDeriv_withDensity (setting.P₀ + setting.model θ) hm
  rw [hw] at h
  filter_upwards [h] with x hx
  rw [Setting.oracle, oracleDisc, hx, ENNReal.toReal_ofReal ((isDisc_disc θ).2 x).1.le]

/-- `√(φ_θ φ₀) = exp(−θ²/8) φ_{θ/2}`. -/
private lemma sqrt_pdf_mul_pdf (c x : ℝ) :
    Real.sqrt (gaussianPDFReal c 1 x * gaussianPDFReal 0 1 x) =
      Real.exp (-c ^ 2 / 8) * gaussianPDFReal (c / 2) 1 x := by
  rw [← Real.sqrt_sq (mul_nonneg (Real.exp_pos _).le (gaussianPDFReal_nonneg _ _ _))]
  congr 1
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one]
  calc _ = (Real.sqrt (2 * Real.pi))⁻¹ ^ 2 *
        Real.exp (-(x - c) ^ 2 / 2 + -(x - 0) ^ 2 / 2) := by
        rw [Real.exp_add]; ring
    _ = (Real.sqrt (2 * Real.pi))⁻¹ ^ 2 * Real.exp ((-c ^ 2 / 8 + -(x - c / 2) ^ 2 / 2) +
        (-c ^ 2 / 8 + -(x - c / 2) ^ 2 / 2)) := by
        rw [show -(x - c) ^ 2 / 2 + -(x - 0) ^ 2 / 2 = (-c ^ 2 / 8 + -(x - c / 2) ^ 2 / 2) +
          (-c ^ 2 / 8 + -(x - c / 2) ^ 2 / 2) by ring]
    _ = _ := by rw [Real.exp_add, Real.exp_add]; ring

/-- `h(P_θ, P₀)² = 2 − 2 exp(−θ²/8)`. -/
theorem hellSq_eq (θ : Param) :
    (hellSq (setting.model θ) (setting.model θ₀)).toReal =
      2 - 2 * Real.exp (-(θ : ℝ) ^ 2 / 8) := by
  have hg : ∀ m : ℝ, gaussianReal m 1 = volume.withDensity (gaussianPDF m 1) :=
    fun m => gaussianReal_of_var_ne_zero m one_ne_zero
  have hθ₀ : ((θ₀ : Param) : ℝ) = 0 := rfl
  rw [model_eq, model_eq, hellSq_eq_lintegral_of_withDensity (measurable_gaussianPDF _ _)
    (measurable_gaussianPDF _ _) (hg _) (hg _), hθ₀]
  simp only [toReal_gaussianPDF]
  set c : ℝ := (θ : ℝ)
  -- `(√φ_θ − √φ₀)² = φ_θ + φ₀ − 2 √(φ_θ φ₀)`.
  have hpt : ∀ x, (Real.sqrt (gaussianPDFReal c 1 x) - Real.sqrt (gaussianPDFReal 0 1 x)) ^ 2 =
      gaussianPDFReal c 1 x + gaussianPDFReal 0 1 x -
        2 * (Real.exp (-c ^ 2 / 8) * gaussianPDFReal (c / 2) 1 x) := by
    intro x
    rw [← sqrt_pdf_mul_pdf, Real.sqrt_mul (gaussianPDFReal_nonneg _ _ _), sub_sq,
      Real.sq_sqrt (gaussianPDFReal_nonneg _ _ _), Real.sq_sqrt (gaussianPDFReal_nonneg _ _ _)]
    ring
  have hnn : ∀ x, 0 ≤ gaussianPDFReal c 1 x + gaussianPDFReal 0 1 x -
      2 * (Real.exp (-c ^ 2 / 8) * gaussianPDFReal (c / 2) 1 x) := fun x => by
    rw [← hpt x]; positivity
  have hi₁ := integrable_gaussianPDFReal c 1
  have hi₂ := integrable_gaussianPDFReal 0 1
  have hi₃ := ((integrable_gaussianPDFReal (c / 2) 1).const_mul (Real.exp (-c ^ 2 / 8))).const_mul 2
  have hi₁₂ : Integrable fun x => gaussianPDFReal c 1 x + gaussianPDFReal 0 1 x := hi₁.add hi₂
  have hi : Integrable fun x => gaussianPDFReal c 1 x + gaussianPDFReal 0 1 x -
      2 * (Real.exp (-c ^ 2 / 8) * gaussianPDFReal (c / 2) 1 x) := hi₁₂.sub hi₃
  simp_rw [hpt]
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hnn),
    ENNReal.toReal_ofReal (integral_nonneg hnn), integral_sub hi₁₂ hi₃,
    integral_add hi₁ hi₂, integral_const_mul, integral_const_mul,
    integral_gaussianPDFReal_eq_one _ one_ne_zero, integral_gaussianPDFReal_eq_one _ one_ne_zero,
    integral_gaussianPDFReal_eq_one _ one_ne_zero]
  ring

/-- `D/(1 − D) = exp a` for `D = Λ(a)`. -/
private lemma sigmoid_div_one_sub (a : ℝ) : Real.sigmoid a / (1 - Real.sigmoid a) = Real.exp a := by
  rw [← Real.sigmoid_neg, ← Real.sigmoid_mul_rexp_neg a,
    div_mul_cancel_left₀ (Real.sigmoid_pos a).ne', Real.exp_neg, inv_inv]

/-- `odds_θ(T_θ z) = exp(−θ²/2 − θ z)`, `P̃₀`-a.e. -/
private lemma odds_T_ae (θ : Param) :
    ∀ᵐ z ∂setting.Pz, setting.odds θ (setting.T θ z) = Real.exp (-(θ : ℝ) ^ 2 / 2 - θ * z) := by
  have hac : setting.model θ ≪ setting.P₀ + setting.model θ :=
    Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)
  have h : ∀ᵐ x ∂setting.model θ, setting.oracle θ x = disc θ x :=
    hac.ae_le ((disc_ae_eq θ).mono fun x hx => hx.symm)
  filter_upwards [ae_of_ae_map (setting.measurable_T θ).aemeasurable h] with z hz
  rw [Setting.odds, hz, disc, sigmoid_div_one_sub]
  change Real.exp (_ - _ * (z + _)) = _
  congr 1
  ring

/-- `h̃(θ, θ₀)² = 2 − 2 exp(−θ²/8)`. -/
private lemma invertedHellSq_toReal (θ : Param) :
    (setting.invertedHellSq θ θ₀).toReal = 2 - 2 * Real.exp (-(θ : ℝ) ^ 2 / 8) := by
  set c : ℝ := (θ : ℝ) with hc
  have hθ₀ : ((θ₀ : Param) : ℝ) = 0 := rfl
  have hsq : ∀ a : ℝ, Real.sqrt (Real.exp a) = Real.exp (a / 2) := fun a => by
    rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (Real.exp_pos _), ← Real.exp_add]
    congr 1
    ring
  have hi₁ := (integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (-c)).const_mul
    (Real.exp (-c ^ 2 / 2))
  have hi₂ := ((integrable_exp_mul_gaussianReal (μ := 0) (v := 1) (-c / 2)).const_mul
    (Real.exp (-c ^ 2 / 4))).const_mul 2
  have hi₃ := integrable_const (μ := gaussianReal 0 1) (1 : ℝ)
  -- `(exp(−θ²/4 − θ z/2) − 1)²`, expanded.
  have hpt : ∀ z, (Real.exp ((-c ^ 2 / 2 - c * z) / 2) - 1) ^ 2 =
      Real.exp (-c ^ 2 / 2) * Real.exp (-c * z) -
        2 * (Real.exp (-c ^ 2 / 4) * Real.exp (-c / 2 * z)) + 1 := by
    intro z
    rw [sub_sq, ← Real.exp_add, ← Real.exp_add, sq, ← Real.exp_add]
    ring_nf
  have hnn : ∀ z, 0 ≤ Real.exp (-c ^ 2 / 2) * Real.exp (-c * z) -
      2 * (Real.exp (-c ^ 2 / 4) * Real.exp (-c / 2 * z)) + 1 := fun z => by
    rw [← hpt z]; positivity
  have hl : setting.invertedHellSq θ θ₀ = ∫⁻ z, ENNReal.ofReal (Real.exp (-c ^ 2 / 2) *
      Real.exp (-c * z) - 2 * (Real.exp (-c ^ 2 / 4) * Real.exp (-c / 2 * z)) + 1)
        ∂gaussianReal 0 1 := by
    refine lintegral_congr_ae ?_
    filter_upwards [odds_T_ae θ, odds_T_ae θ₀] with z h₁ h₂
    rw [h₁, h₂, hsq, hsq, ← hc, hθ₀, ← hpt]
    norm_num
  have hi₁₂ : Integrable (fun z => Real.exp (-c ^ 2 / 2) * Real.exp (-c * z) -
      2 * (Real.exp (-c ^ 2 / 4) * Real.exp (-c / 2 * z))) (gaussianReal 0 1) := hi₁.sub hi₂
  have hi : Integrable (fun z => Real.exp (-c ^ 2 / 2) * Real.exp (-c * z) -
      2 * (Real.exp (-c ^ 2 / 4) * Real.exp (-c / 2 * z)) + 1) (gaussianReal 0 1) := hi₁₂.add hi₃
  rw [hl, ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hnn),
    ENNReal.toReal_ofReal (integral_nonneg hnn), integral_add hi₁₂ hi₃,
    integral_sub hi₁ hi₂, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_exp_mul_gaussianReal_std, integral_exp_mul_gaussianReal_std, ← Real.exp_add,
    ← Real.exp_add,
    show -c ^ 2 / 2 + (-c) ^ 2 / 2 = 0 by ring,
    show -c ^ 2 / 4 + (-c / 2) ^ 2 / 2 = -c ^ 2 / 8 by ring, Real.exp_zero]
  simp
  ring

/-- `h̃(θ, θ₀) = h(P_θ, P₀)`. -/
theorem invertedHellDist_eq (θ : Param) :
    setting.invertedHellDist θ θ₀ = hellDist (setting.model θ) (setting.model θ₀) := by
  rw [Setting.invertedHellDist, hellDist, invertedHellSq_toReal, hellSq_eq]

/-- `|θ| ≤ 3 h(P_θ, P₀)`. -/
theorem abs_le_three_mul_hellDist (θ : Param) :
    |(θ : ℝ)| ≤ 3 * hellDist (setting.model θ) (setting.model θ₀) := by
  rw [hellDist, hellSq_eq]
  set c : ℝ := (θ : ℝ)
  have hc : c ^ 2 ≤ 1 := by nlinarith [θ.2.1, θ.2.2]
  set y := c ^ 2 / 8 with hy
  have hy0 : 0 ≤ y := by positivity
  have hy1 : y ≤ 1 / 8 := by linarith
  rw [show -c ^ 2 / 8 = -y by ring]
  -- `1 − y ≤ e^{−y}` and `e^{−y} (1 + y) ≤ 1`.
  have hE₁ : 1 - y ≤ Real.exp (-y) := by linarith [Real.add_one_le_exp (-y)]
  have hE₂ : Real.exp (-y) * (1 + y) ≤ 1 := by
    calc Real.exp (-y) * (1 + y) ≤ Real.exp (-y) * Real.exp y := by
          gcongr; linarith [Real.add_one_le_exp y]
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have key : c ^ 2 ≤ 9 * (2 - 2 * Real.exp (-y)) := by
    nlinarith [mul_nonneg hy0 (sub_nonneg.2 hE₁), mul_nonneg hy0 (sub_nonneg.2 hy1)]
  calc |c| ≤ Real.sqrt (9 * (2 - 2 * Real.exp (-y))) := Real.abs_le_sqrt key
    _ = 3 * Real.sqrt (2 - 2 * Real.exp (-y)) := by
      rw [Real.sqrt_mul (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]

/-- The model is not degenerate: `P_θ ≠ P₀` for `θ ≠ θ₀`. -/
theorem model_ne (θ : Param) (hθ : θ ≠ θ₀) : setting.model θ ≠ setting.P₀ := by
  intro h
  have h3 := abs_le_three_mul_hellDist θ
  rw [h, ← model_θ₀, hellDist_self, mul_zero] at h3
  exact hθ (Subtype.ext (abs_nonpos_iff.1 h3))

end Adversarial.GaussianLocation
