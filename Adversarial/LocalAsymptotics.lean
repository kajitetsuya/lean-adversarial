/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/

import Adversarial.HellingerMetric
import Adversarial.OuterProbability
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Function.L2Space
import EmpiricalProcess.Statistics.LANDQM

/-!
# Local asymptotics on `ℝᵏ`: Assumption 5 and the facts of differentiability in quadratic mean

Vocabulary on `E = ℝᵏ` (`quadForm`, `matVec`, `secondMoment`), **Assumption 5** (PDF p. 30) as
definitions, and the facts about differentiability in quadratic mean (DQM) used for Theorem 3:

* `Setting.hellSq_eq_lintegral_rootDens`: `h(P_θ, P_θ')² = ν(√p_θ − √p_θ')²`.
* `Setting.integral_inner_sq_eq_quadForm`: `P_{θ₀}⟨h, ℓ̇⟩² = h'I_{θ₀}h`.
* `Setting.exists_hellDist_le_of_uniformDQM`, `Setting.exists_le_hellDist_of_uniformDQM`:
  `h(P_{θ₀+g}, P_{θ₀})` is comparable with `‖g‖` near `0`.
* `Setting.integral_score_eq_zero`: `P_{θ₀}ℓ̇ = 0`.
* `Setting.boundedOuterProb_sqrt_mul_norm_sub`: the Hellinger rate and Euclidean consistency give
  the Euclidean rate (item 7 of `docs/Deviations.md`).
-/

universe u v

namespace Adversarial

open MeasureTheory Set Filter Topology Matrix
open scoped ENNReal NNReal InnerProductSpace
open EmpiricalProcess (memLp_sqrt_likelihoodRatio)
open EmpiricalProcess.MEstimators (BoundedOuterProb)

variable {k : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin k)

/-- `h'Ah`. -/
noncomputable def quadForm (A : Matrix (Fin k) (Fin k) ℝ) (h : E) : ℝ := h.ofLp ⬝ᵥ A *ᵥ h.ofLp

/-- `Ah` as a vector of `ℝᵏ`. -/
noncomputable def matVec (A : Matrix (Fin k) (Fin k) ℝ) (h : E) : E := WithLp.toLp 2 (A *ᵥ h.ofLp)

/-- `P[f f']`, the matrix of second moments. -/
noncomputable def secondMoment {α : Type*} [MeasurableSpace α] (P : Measure α) (f : α → E) :
    Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j => ∫ x, (f x).ofLp i * (f x).ofLp j ∂P

/-- `(t h)'A(t h) = t² h'Ah`. -/
theorem quadForm_smul (A : Matrix (Fin k) (Fin k) ℝ) (t : ℝ) (h : E) :
    quadForm A (t • h) = t ^ 2 * quadForm A h := by
  simp only [quadForm, WithLp.ofLp_smul, mulVec_smul, dotProduct_smul, smul_dotProduct,
    smul_eq_mul]
  ring

private theorem continuous_quadForm (A : Matrix (Fin k) (Fin k) ℝ) :
    Continuous fun h : E => quadForm A h := by
  simp only [quadForm, dotProduct, mulVec]
  fun_prop

/-- A positive definite matrix is bounded below on the unit sphere. -/
theorem exists_mul_norm_sq_le_quadForm {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.PosDef) :
    ∃ c > 0, ∀ h : E, c * ‖h‖ ^ 2 ≤ quadForm A h := by
  rcases isEmpty_or_nonempty (Fin k) with hk | ⟨⟨i⟩⟩
  · refine ⟨1, one_pos, fun h => ?_⟩
    have : h = 0 := Subsingleton.elim _ _
    simp [this, quadForm]
  have hne : (Metric.sphere (0 : E) 1).Nonempty := ⟨EuclideanSpace.single i 1, by simp⟩
  obtain ⟨u, hu, hmin⟩ :=
    (isCompact_sphere (0 : E) 1).exists_isMinOn hne (continuous_quadForm A).continuousOn
  have hu1 : ‖u‖ = 1 := by simpa using hu
  have hu0 : u.ofLp ≠ 0 := by
    intro h0
    have : u = 0 := by
      ext j
      simp [h0]
    simp [this] at hu1
  have hpos : 0 < quadForm A u := by
    simpa [quadForm] using hA.dotProduct_mulVec_pos hu0
  refine ⟨quadForm A u, hpos, fun h => ?_⟩
  rcases eq_or_ne h 0 with rfl | h0
  · simp [quadForm]
  have hn : 0 < ‖h‖ := norm_pos_iff.2 h0
  have hv : ‖h‖⁻¹ • h ∈ Metric.sphere (0 : E) 1 := by
    simp [norm_smul, hn.ne']
  have hle : quadForm A u ≤ quadForm A (‖h‖⁻¹ • h) := hmin hv
  rw [quadForm_smul] at hle
  calc quadForm A u * ‖h‖ ^ 2 ≤ ‖h‖⁻¹ ^ 2 * quadForm A h * ‖h‖ ^ 2 := by gcongr
    _ = quadForm A h := by field_simp

/-- `⟪h, v⟫ = h ⬝ᵥ v` on `ℝᵏ`. -/
theorem inner_eq_dotProduct (h v : EuclideanSpace ℝ (Fin k)) :
    ⟪h, v⟫_ℝ = h.ofLp ⬝ᵥ v.ofLp := by
  simp [PiLp.inner_apply, dotProduct, mul_comm]

/-- The coordinates of an `L^p` map into `ℝᵏ` are in `L^p`. -/
theorem memLp_ofLp {α : Type*} [MeasurableSpace α] {P : Measure α} {p : ℝ≥0∞}
    {f : α → EuclideanSpace ℝ (Fin k)} (hf : MemLp f p P) (i : Fin k) :
    MemLp (fun x => (f x).ofLp i) p P :=
  (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ).comp_memLp' hf

namespace Setting

variable {Ω : Type u} {𝒳 𝒵 : Type v} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
  [MeasurableSpace 𝒵] (S : Setting Ω 𝒳 𝒵 (EuclideanSpace ℝ (Fin k)))

/-- `√p_θ` with `p_θ = dP_θ/dν`. -/
noncomputable def rootDens (ν : Measure 𝒳) (θ : E) (x : 𝒳) : ℝ :=
  Real.sqrt ((S.model θ).rnDeriv ν x).toReal

/-- `√p_θ` is measurable. -/
theorem measurable_rootDens (ν : Measure 𝒳) (θ : E) : Measurable (S.rootDens ν θ) :=
  (Measure.measurable_rnDeriv _ _).ennreal_toReal.sqrt

/-- Assumption 5, first display (locally uniform DQM at `θ₀`), with `o(‖h − g‖²)` as `ε, δ`. -/
def UniformDQM (ν : Measure 𝒳) (θ₀ : E) (ℓ : 𝒳 → E) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ h g : E, ‖h‖ < δ → ‖g‖ < δ →
    ∫⁻ x, ENNReal.ofReal ((S.rootDens ν (θ₀ + h) x - S.rootDens ν (θ₀ + g) x -
      (1 / 2) * ⟪h - g, ℓ x⟫_ℝ * S.rootDens ν (θ₀ + g) x) ^ 2) ∂ν ≤
      ENNReal.ofReal (ε * ‖h - g‖ ^ 2)

/-- Assumption 5, second display (twice DQM at `θ₀`). Used by `popExpansion_of_dqm`, which
derives the population expansion from Assumption 5 (item 29 of `docs/Deviations.md`). -/
def TwiceDQM (ν : Measure 𝒳) (θ₀ : E) (ℓ : 𝒳 → E) (ℓ₂ : 𝒳 → Matrix (Fin k) (Fin k) ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ h : E, ‖h‖ < δ →
    ∫⁻ x, ENNReal.ofReal ((S.rootDens ν (θ₀ + h) x - S.rootDens ν θ₀ x -
      ((1 / 2) * ⟪h, ℓ x⟫_ℝ + (1 / 4) * quadForm (ℓ₂ x) h + (1 / 8) * ⟪h, ℓ x⟫_ℝ ^ 2) *
        S.rootDens ν θ₀ x) ^ 2) ∂ν ≤ ENNReal.ofReal (ε * ‖h‖ ^ 4)

/-- `I_{θ₀} = P_{θ₀} ℓ̇ ℓ̇'`. -/
noncomputable def fisherInfo (θ₀ : E) (ℓ : 𝒳 → E) : Matrix (Fin k) (Fin k) ℝ :=
  secondMoment (S.model θ₀) ℓ

/-- The integrand of `Ĩ`: `D ℓ̇ᵢℓ̇ⱼ + (ℓ̈ᵢⱼ + ℓ̇ᵢℓ̇ⱼ) log(1 − D)` at the oracle `D = D_{θ₀}`. -/
noncomputable def adversarialInfoIntegrand (θ₀ : E) (ℓ : 𝒳 → E) (ℓ₂ : 𝒳 → Matrix (Fin k) (Fin k) ℝ)
    (i j : Fin k) (x : 𝒳) : ℝ :=
  S.oracle θ₀ x * ((ℓ x).ofLp i * (ℓ x).ofLp j) +
    (ℓ₂ x i j + (ℓ x).ofLp i * (ℓ x).ofLp j) * Real.log (1 - S.oracle θ₀ x)

/-- `Ĩ_{θ₀} = 2 P_{θ₀}(D_{θ₀} ℓ̇ℓ̇' + (ℓ̈ + ℓ̇ℓ̇') log(1 − D_{θ₀}))` (PDF p. 30). -/
noncomputable def adversarialInfo (θ₀ : E) (ℓ : 𝒳 → E) (ℓ₂ : 𝒳 → Matrix (Fin k) (Fin k) ℝ) :
    Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j => 2 * ∫ x, S.adversarialInfoIntegrand θ₀ ℓ ℓ₂ i j x ∂S.model θ₀

/-- **Assumption 5** (PDF p. 30), over a σ-finite dominating measure `ν`. The integrability
clauses are implicit in the paper. -/
structure LocalRegularity (ν : Measure 𝒳) (θ₀ : E) (ℓ : 𝒳 → E)
    (ℓ₂ : 𝒳 → Matrix (Fin k) (Fin k) ℝ) : Prop where
  sigmaFinite : SigmaFinite ν
  ac : ∀ θ, S.model θ ≪ ν
  measurable_score : Measurable ℓ
  memLp_score : MemLp ℓ 2 (S.model θ₀)
  measurable_hess : Measurable ℓ₂
  integrable_hess : ∀ i j, Integrable (fun x => ℓ₂ x i j) (S.model θ₀)
  integrable_adversarialInfoIntegrand :
    ∀ i j, Integrable (S.adversarialInfoIntegrand θ₀ ℓ ℓ₂ i j) (S.model θ₀)
  uniformDQM : S.UniformDQM ν θ₀ ℓ
  twiceDQM : S.TwiceDQM ν θ₀ ℓ ℓ₂
  info_eq : S.fisherInfo θ₀ ℓ = -Matrix.of fun i j => ∫ x, ℓ₂ x i j ∂S.model θ₀
  posDef : (S.adversarialInfo θ₀ ℓ ℓ₂).PosDef

theorem hellSq_eq_lintegral_rootDens (ν : Measure 𝒳) [SigmaFinite ν] (hac : ∀ θ, S.model θ ≪ ν)
    (θ θ' : E) :
    hellSq (S.model θ) (S.model θ') =
      ∫⁻ x, ENNReal.ofReal ((S.rootDens ν θ x - S.rootDens ν θ' x) ^ 2) ∂ν :=
  hellSq_eq_lintegral_of_withDensity (Measure.measurable_rnDeriv _ _)
    (Measure.measurable_rnDeriv _ _) (Measure.withDensity_rnDeriv_eq _ _ (hac θ)).symm
    (Measure.withDensity_rnDeriv_eq _ _ (hac θ')).symm

theorem integral_inner_sq_eq_quadForm (θ₀ : E) {ℓ : 𝒳 → E} (hℓ : MemLp ℓ 2 (S.model θ₀))
    (h : E) : ∫ x, ⟪h, ℓ x⟫_ℝ ^ 2 ∂S.model θ₀ = quadForm (S.fisherInfo θ₀ ℓ) h := by
  have hint : ∀ i j, Integrable (fun x => (ℓ x).ofLp i * (ℓ x).ofLp j) (S.model θ₀) :=
    fun i j => (memLp_ofLp hℓ i).integrable_mul (memLp_ofLp hℓ j)
  have hpt : ∀ x, ⟪h, ℓ x⟫_ℝ ^ 2 =
      ∑ i, ∑ j, h.ofLp i * h.ofLp j * ((ℓ x).ofLp i * (ℓ x).ofLp j) := by
    intro x
    rw [inner_eq_dotProduct, dotProduct, sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  simp_rw [hpt]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hint i j).const_mul _]
  have hin : ∀ i, ∫ x, ∑ j, h.ofLp i * h.ofLp j * ((ℓ x).ofLp i * (ℓ x).ofLp j) ∂S.model θ₀ =
      ∑ j, h.ofLp i * h.ofLp j * ∫ x, (ℓ x).ofLp i * (ℓ x).ofLp j ∂S.model θ₀ := by
    intro i
    rw [integral_finsetSum _ fun j _ => (hint i j).const_mul _]
    exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _
  simp_rw [hin]
  simp only [quadForm, fisherInfo, secondMoment, dotProduct, mulVec, of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- `∫⁻ f p_θ dν = ∫⁻ f dP_θ` for a nonnegative `f`, with `p_θ = (√p_θ)²`; no measurability of
`f` is needed. -/
private theorem lintegral_mul_rootDens_sq (ν : Measure 𝒳) [SigmaFinite ν]
    (hac : ∀ θ, S.model θ ≪ ν) (θ : E) {f : 𝒳 → ℝ} (hf : ∀ x, 0 ≤ f x) :
    ∫⁻ x, ENNReal.ofReal (f x * S.rootDens ν θ x ^ 2) ∂ν =
      ∫⁻ x, ENNReal.ofReal (f x) ∂S.model θ := by
  have e := Measure.withDensity_rnDeriv_eq (S.model θ) ν (hac θ)
  calc ∫⁻ x, ENNReal.ofReal (f x * S.rootDens ν θ x ^ 2) ∂ν
      = ∫⁻ x, ((S.model θ).rnDeriv ν * fun x => ENNReal.ofReal (f x)) x ∂ν := by
        refine lintegral_congr_ae ?_
        filter_upwards [Measure.rnDeriv_lt_top (S.model θ) ν] with x hx
        rw [rootDens, Real.sq_sqrt ENNReal.toReal_nonneg, ENNReal.ofReal_mul (hf x),
          ENNReal.ofReal_toReal hx.ne, Pi.mul_apply, mul_comm]
    _ = ∫⁻ x, ENNReal.ofReal (f x) ∂ν.withDensity ((S.model θ).rnDeriv ν) :=
        (lintegral_withDensity_eq_lintegral_mul_non_measurable _
          (Measure.measurable_rnDeriv _ _) (Measure.rnDeriv_lt_top _ _) _).symm
    _ = ∫⁻ x, ENNReal.ofReal (f x) ∂S.model θ := by rw [e]

/-- `c ⟨g, ℓ̇⟩ √p_{θ₀}` is `ν`-a.e. strongly measurable, although `ℓ̇` is only
`P_{θ₀}`-a.e. strongly measurable. -/
private theorem aestronglyMeasurable_inner_mul_rootDens (ν : Measure 𝒳) [SigmaFinite ν]
    (hac : ∀ θ, S.model θ ≪ ν) {θ₀ : E} {ℓ : 𝒳 → E}
    (hℓ : AEStronglyMeasurable ℓ (S.model θ₀)) (c : ℝ) (g : E) :
    AEStronglyMeasurable (fun x => c * ⟪g, ℓ x⟫_ℝ * S.rootDens ν θ₀ x) ν := by
  have hd := Measure.measurable_rnDeriv (S.model θ₀) ν
  have hq : Measurable (S.rootDens ν θ₀) := S.measurable_rootDens ν θ₀
  have hae : ∀ᵐ x ∂ν.withDensity ((S.model θ₀).rnDeriv ν), ℓ x = hℓ.mk ℓ x := by
    rw [Measure.withDensity_rnDeriv_eq _ _ (hac θ₀)]
    exact hℓ.ae_eq_mk
  rw [ae_withDensity_iff hd] at hae
  have h1 : StronglyMeasurable fun x => ⟪g, hℓ.mk ℓ x⟫_ℝ :=
    StronglyMeasurable.inner (f := fun _ => g) stronglyMeasurable_const hℓ.stronglyMeasurable_mk
  have hm : StronglyMeasurable fun x => c * ⟪g, hℓ.mk ℓ x⟫_ℝ * S.rootDens ν θ₀ x :=
    (h1.const_mul c).mul hq.stronglyMeasurable
  refine hm.aestronglyMeasurable.congr ?_
  filter_upwards [hae] with x hx
  by_cases h0 : (S.model θ₀).rnDeriv ν x = 0
  · simp [rootDens, h0]
  · simp [hx h0]

/-- `⟨g, f⟩²` is integrable for `f ∈ L²`. -/
private theorem integrable_inner_sq {α : Type*} [MeasurableSpace α] {P : Measure α}
    {f : α → E} (hf : MemLp f 2 P) (g : E) : Integrable (fun x => ⟪g, f x⟫_ℝ ^ 2) P := by
  have hn : Integrable (fun x => ‖g‖ ^ 2 * ‖f x‖ ^ 2) P :=
    ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf).const_mul _
  refine hn.mono' ((aestronglyMeasurable_const.inner hf.aestronglyMeasurable).pow 2)
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_pow, ← mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2

/-- `ν(c ⟨g, ℓ̇⟩ √p_{θ₀})² = c² g'I_{θ₀}g`. -/
private theorem lintegral_inner_mul_rootDens_sq (ν : Measure 𝒳) [SigmaFinite ν]
    (hac : ∀ θ, S.model θ ≪ ν) {θ₀ : E} {ℓ : 𝒳 → E} (hℓ : MemLp ℓ 2 (S.model θ₀)) (c : ℝ)
    (g : E) :
    ∫⁻ x, ENNReal.ofReal ((c * ⟪g, ℓ x⟫_ℝ * S.rootDens ν θ₀ x) ^ 2) ∂ν =
      ENNReal.ofReal (c ^ 2 * quadForm (S.fisherInfo θ₀ ℓ) g) := by
  have hint := integrable_inner_sq hℓ g
  calc ∫⁻ x, ENNReal.ofReal ((c * ⟪g, ℓ x⟫_ℝ * S.rootDens ν θ₀ x) ^ 2) ∂ν
      = ∫⁻ x, ENNReal.ofReal (c ^ 2 * ⟪g, ℓ x⟫_ℝ ^ 2 * S.rootDens ν θ₀ x ^ 2) ∂ν := by
        refine lintegral_congr fun x => ?_
        ring_nf
    _ = ∫⁻ x, ENNReal.ofReal (c ^ 2 * ⟪g, ℓ x⟫_ℝ ^ 2) ∂S.model θ₀ :=
        S.lintegral_mul_rootDens_sq ν hac θ₀ fun x => by positivity
    _ = ENNReal.ofReal (c ^ 2 * quadForm (S.fisherInfo θ₀ ℓ) g) := by
        rw [← ofReal_integral_eq_lintegral_ofReal (hint.const_mul _)
          (ae_of_all _ fun x => by positivity), integral_const_mul,
          S.integral_inner_sq_eq_quadForm θ₀ hℓ]

/-- `g'I_{θ₀}g ≤ ‖g‖² P_{θ₀}‖ℓ̇‖²`. -/
private theorem quadForm_fisherInfo_le (θ₀ : E) {ℓ : 𝒳 → E} (hℓ : MemLp ℓ 2 (S.model θ₀))
    (g : E) :
    quadForm (S.fisherInfo θ₀ ℓ) g ≤ ‖g‖ ^ 2 * ∫ x, ‖ℓ x‖ ^ 2 ∂S.model θ₀ := by
  have hn : Integrable (fun x => ‖ℓ x‖ ^ 2) (S.model θ₀) :=
    (memLp_two_iff_integrable_sq_norm hℓ.aestronglyMeasurable).1 hℓ
  rw [← S.integral_inner_sq_eq_quadForm θ₀ hℓ, ← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun x => sq_nonneg _) (hn.const_mul _)
    (ae_of_all _ fun x => ?_)
  show ⟪g, ℓ x⟫_ℝ ^ 2 ≤ ‖g‖ ^ 2 * ‖ℓ x‖ ^ 2
  rw [← mul_pow, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2

/-- `a² ≤ 2b² + 2c²` passed to `ℝ≥0∞`. -/
private theorem ofReal_sq_le {a b c : ℝ} (h : a ^ 2 ≤ 2 * b ^ 2 + 2 * c ^ 2) :
    ENNReal.ofReal (a ^ 2) ≤ 2 * ENNReal.ofReal (b ^ 2) + 2 * ENNReal.ofReal (c ^ 2) := by
  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal h

/-- DQM gives `h(P_{θ₀+g}, P_{θ₀}) ≲ ‖g‖` near `0`. -/
theorem exists_hellDist_le_of_uniformDQM {ν : Measure 𝒳} [SigmaFinite ν] (hac : ∀ θ, S.model θ ≪ ν)
    {θ₀ : E} {ℓ : 𝒳 → E} (hℓ : MemLp ℓ 2 (S.model θ₀)) (hdqm : S.UniformDQM ν θ₀ ℓ) :
    ∃ C η, 0 < η ∧ ∀ g : E, ‖g‖ < η → hellDist (S.model (θ₀ + g)) (S.model θ₀) ≤ C * ‖g‖ := by
  obtain ⟨δ, hδ, hd⟩ := hdqm 1 one_pos
  set K := ∫ x, ‖ℓ x‖ ^ 2 ∂S.model θ₀
  have hK : 0 ≤ K := integral_nonneg fun x => sq_nonneg _
  refine ⟨Real.sqrt (K / 2 + 2), δ, hδ, fun g hg => ?_⟩
  have hr := hd g 0 hg (by simpa using hδ)
  simp only [sub_zero, add_zero] at hr
  have hb := S.aestronglyMeasurable_inner_mul_rootDens ν hac hℓ.aestronglyMeasurable (1 / 2) g
  have hbm : AEMeasurable (fun x => 2 * ENNReal.ofReal
      ((1 / 2 * ⟪g, ℓ x⟫_ℝ * S.rootDens ν θ₀ x) ^ 2)) ν :=
    (ENNReal.measurable_ofReal.comp_aemeasurable (hb.aemeasurable.pow_const 2)).const_mul 2
  have hH : hellSq (S.model (θ₀ + g)) (S.model θ₀) ≤
      ENNReal.ofReal ((K / 2 + 2) * ‖g‖ ^ 2) := by
    rw [S.hellSq_eq_lintegral_rootDens ν hac]
    calc ∫⁻ x, ENNReal.ofReal ((S.rootDens ν (θ₀ + g) x - S.rootDens ν θ₀ x) ^ 2) ∂ν
        ≤ ∫⁻ x, 2 * ENNReal.ofReal ((1 / 2 * ⟪g, ℓ x⟫_ℝ * S.rootDens ν θ₀ x) ^ 2) +
            2 * ENNReal.ofReal ((S.rootDens ν (θ₀ + g) x - S.rootDens ν θ₀ x -
              1 / 2 * ⟪g, ℓ x⟫_ℝ * S.rootDens ν θ₀ x) ^ 2) ∂ν :=
          lintegral_mono fun x => ofReal_sq_le (by
            nlinarith [sq_nonneg (2 * (1 / 2 * ⟪g, ℓ x⟫_ℝ * S.rootDens ν θ₀ x) -
              (S.rootDens ν (θ₀ + g) x - S.rootDens ν θ₀ x))])
      _ = 2 * ENNReal.ofReal ((1 / 2) ^ 2 * quadForm (S.fisherInfo θ₀ ℓ) g) +
            2 * ∫⁻ x, ENNReal.ofReal ((S.rootDens ν (θ₀ + g) x - S.rootDens ν θ₀ x -
              1 / 2 * ⟪g, ℓ x⟫_ℝ * S.rootDens ν θ₀ x) ^ 2) ∂ν := by
          rw [lintegral_add_left' hbm, lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
            lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
            S.lintegral_inner_mul_rootDens_sq ν hac hℓ]
      _ ≤ 2 * ENNReal.ofReal ((1 / 2) ^ 2 * (‖g‖ ^ 2 * K)) + 2 * ENNReal.ofReal (1 * ‖g‖ ^ 2) := by
          gcongr
          exact S.quadForm_fisherInfo_le θ₀ hℓ g
      _ = ENNReal.ofReal ((K / 2 + 2) * ‖g‖ ^ 2) := by
          rw [show (K / 2 + 2) * ‖g‖ ^ 2 =
              2 * ((1 / 2) ^ 2 * (‖g‖ ^ 2 * K)) + 2 * (1 * ‖g‖ ^ 2) by ring,
            ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_mul (p := 2) (by norm_num), ENNReal.ofReal_mul (p := 2) (by norm_num),
            ENNReal.ofReal_ofNat]
  rw [hellDist, ← Real.sqrt_sq (norm_nonneg g), ← Real.sqrt_mul (by positivity)]
  exact Real.sqrt_le_sqrt (ENNReal.toReal_le_of_le_ofReal (by positivity) hH)

/-- With `I_{θ₀}` positive definite, `‖g‖ ≲ h(P_{θ₀+g}, P_{θ₀})` near `0`. -/
theorem exists_le_hellDist_of_uniformDQM {ν : Measure 𝒳} [SigmaFinite ν] (hac : ∀ θ, S.model θ ≪ ν)
    {θ₀ : E} {ℓ : 𝒳 → E} (hℓ : MemLp ℓ 2 (S.model θ₀)) (hdqm : S.UniformDQM ν θ₀ ℓ)
    (hI : (S.fisherInfo θ₀ ℓ).PosDef) :
    ∃ c η, 0 < c ∧ 0 < η ∧ ∀ g : E, ‖g‖ < η →
      c * ‖g‖ ≤ hellDist (S.model (θ₀ + g)) (S.model θ₀) := by
  obtain ⟨c, hc, hcq⟩ := exists_mul_norm_sq_le_quadForm hI
  obtain ⟨δ, hδ, hd⟩ := hdqm (c / 16) (by positivity)
  refine ⟨Real.sqrt (c / 16), δ, Real.sqrt_pos.2 (by positivity), hδ, fun g hg => ?_⟩
  have hr := hd g 0 hg (by simpa using hδ)
  simp only [sub_zero, add_zero] at hr
  have hs : ∀ θ, Measurable (S.rootDens ν θ) := S.measurable_rootDens ν
  have ham : Measurable fun x => 2 * ENNReal.ofReal
      ((S.rootDens ν (θ₀ + g) x - S.rootDens ν θ₀ x) ^ 2) :=
    (ENNReal.measurable_ofReal.comp (((hs _).sub (hs _)).pow_const 2)).const_mul 2
  have := S.isProbabilityMeasure_model (θ₀ + g)
  have := S.isProbabilityMeasure_model θ₀
  have hfin : hellSq (S.model (θ₀ + g)) (S.model θ₀) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofNat_ne_top (hellSq_le_two _ _)
  set H := (hellSq (S.model (θ₀ + g)) (S.model θ₀)).toReal with hHdef
  have key : ENNReal.ofReal ((1 / 2) ^ 2 * quadForm (S.fisherInfo θ₀ ℓ) g) ≤
      2 * hellSq (S.model (θ₀ + g)) (S.model θ₀) + 2 * ENNReal.ofReal (c / 16 * ‖g‖ ^ 2) := by
    rw [← S.lintegral_inner_mul_rootDens_sq ν hac hℓ, S.hellSq_eq_lintegral_rootDens ν hac]
    calc ∫⁻ x, ENNReal.ofReal ((1 / 2 * ⟪g, ℓ x⟫_ℝ * S.rootDens ν θ₀ x) ^ 2) ∂ν
        ≤ ∫⁻ x, 2 * ENNReal.ofReal ((S.rootDens ν (θ₀ + g) x - S.rootDens ν θ₀ x) ^ 2) +
            2 * ENNReal.ofReal ((S.rootDens ν (θ₀ + g) x - S.rootDens ν θ₀ x -
              1 / 2 * ⟪g, ℓ x⟫_ℝ * S.rootDens ν θ₀ x) ^ 2) ∂ν :=
          lintegral_mono fun x => ofReal_sq_le (by
            nlinarith [sq_nonneg (2 * (S.rootDens ν (θ₀ + g) x - S.rootDens ν θ₀ x) -
              1 / 2 * ⟪g, ℓ x⟫_ℝ * S.rootDens ν θ₀ x)])
      _ = 2 * ∫⁻ x, ENNReal.ofReal ((S.rootDens ν (θ₀ + g) x - S.rootDens ν θ₀ x) ^ 2) ∂ν +
            2 * ∫⁻ x, ENNReal.ofReal ((S.rootDens ν (θ₀ + g) x - S.rootDens ν θ₀ x -
              1 / 2 * ⟪g, ℓ x⟫_ℝ * S.rootDens ν θ₀ x) ^ 2) ∂ν := by
          rw [lintegral_add_left ham, lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
            lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
      _ ≤ _ := by gcongr
  have hH0 : 0 ≤ H := ENNReal.toReal_nonneg
  have e : ENNReal.ofReal (2 * H + 2 * (c / 16 * ‖g‖ ^ 2)) =
      2 * ENNReal.ofReal H + 2 * ENNReal.ofReal (c / 16 * ‖g‖ ^ 2) := by
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (p := 2) (by norm_num), ENNReal.ofReal_mul (p := 2) (by norm_num),
      ENNReal.ofReal_ofNat]
  rw [← ENNReal.ofReal_toReal hfin, ← hHdef, ← e,
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at key
  have hq := hcq g
  have hH : c / 16 * ‖g‖ ^ 2 ≤ H := by nlinarith
  rw [hellDist, ← hHdef, ← Real.sqrt_sq (norm_nonneg g), ← Real.sqrt_mul (by positivity)]
  exact Real.sqrt_le_sqrt hH

/-- `ν(√p_θ √p_θ) = 1`. -/
private theorem integral_rootDens_mul_self (ν : Measure 𝒳) [SigmaFinite ν]
    (hac : ∀ θ, S.model θ ≪ ν) (θ : E) :
    ∫ x, S.rootDens ν θ x * S.rootDens ν θ x ∂ν = 1 := by
  have h := integral_toReal_rnDeriv_mul (hac θ) (f := fun _ => (1 : ℝ))
  simp only [mul_one, integral_const, probReal_univ, smul_eq_mul] at h
  rw [← h]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp [rootDens, Real.mul_self_sqrt ENNReal.toReal_nonneg]

/-- The heart of `integral_score_eq_zero`: `P_{θ₀}⟨u, ℓ̇⟩ = 0`. With `q = √p_{θ₀}`,
`s = √p_{θ₀+tu}`, and the DQM remainder `R = s − q − (t/2)⟨u, ℓ̇⟩q`,
`h(P_{θ₀+tu}, P_{θ₀})² = 2 − 2ν(sq) = −t P_{θ₀}⟨u, ℓ̇⟩ − 2ν(Rq)`, so
`|P_{θ₀}⟨u, ℓ̇⟩| ≤ t⁻¹h² + 2t⁻¹|ν(Rq)|`, which is small for small `t`. -/
private theorem integral_inner_score_eq_zero {ν : Measure 𝒳} [SigmaFinite ν]
    (hac : ∀ θ, S.model θ ≪ ν) {θ₀ : E} {ℓ : 𝒳 → E} (hℓ : MemLp ℓ 2 (S.model θ₀))
    (hdqm : S.UniformDQM ν θ₀ ℓ) (u : E) : ∫ x, ⟪u, ℓ x⟫_ℝ ∂S.model θ₀ = 0 := by
  set I := ∫ x, ⟪u, ℓ x⟫_ℝ ∂S.model θ₀ with hIdef
  set N := ‖u‖ ^ 2 with hNdef
  have hN : 0 ≤ N := sq_nonneg _
  obtain ⟨C, η₀, hη₀, hC⟩ := S.exists_hellDist_le_of_uniformDQM hac hℓ hdqm
  set q := S.rootDens ν θ₀ with hqdef
  have hq0 : ∀ x, 0 ≤ q x := fun x => Real.sqrt_nonneg _
  have hqm : MemLp q 2 ν := memLp_sqrt_likelihoodRatio (P := ν) (S.model θ₀)
  have hqq : Integrable (fun x => q x * q x) ν := hqm.integrable_mul hqm
  have hqq1 : ∫ x, q x * q x ∂ν = 1 := S.integral_rootDens_mul_self ν hac θ₀
  -- `w q` with `w = ⟨u, ℓ̇⟩`.
  have hwm : MemLp (fun x => ⟪u, ℓ x⟫_ℝ * q x) 2 ν := by
    have ha : AEStronglyMeasurable (fun x => ⟪u, ℓ x⟫_ℝ * q x) ν := by
      simpa using S.aestronglyMeasurable_inner_mul_rootDens ν hac hℓ.aestronglyMeasurable 1 u
    refine (memLp_two_iff_integrable_sq ha).2 ?_
    refine ((integrable_toReal_rnDeriv_mul_iff (hac θ₀)).2 (integrable_inner_sq hℓ u)).congr
      (ae_of_all _ fun x => ?_)
    simp only [hqdef, rootDens]
    rw [mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg, mul_comm]
  have hwq : Integrable (fun x => ⟪u, ℓ x⟫_ℝ * q x * q x) ν := hwm.integrable_mul hqm
  have hwqI : ∫ x, ⟪u, ℓ x⟫_ℝ * q x * q x ∂ν = I := by
    rw [hIdef, ← integral_toReal_rnDeriv_mul (hac θ₀)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [hqdef, rootDens]
    rw [mul_assoc, Real.mul_self_sqrt ENNReal.toReal_nonneg, mul_comm]
  -- It suffices that `|I| ≤ 3η` for every `η > 0`.
  have key : ∀ η > 0, |I| ≤ 3 * η := by
    intro η hη
    set ε := η ^ 2 / (N + 1) with hεdef
    have hε : 0 < ε := by positivity
    obtain ⟨δ, hδ, hd⟩ := hdqm ε hε
    set m := min (δ / (‖u‖ + 1)) (min (η₀ / (‖u‖ + 1)) (η / (C ^ 2 * N + 1))) with hmdef
    have hm : 0 < m := lt_min (by positivity) (lt_min (by positivity) (by positivity))
    set t := m / 2 with htdef
    have ht : 0 < t := half_pos hm
    have htm : t < m := half_lt_self hm
    have hsmall : ∀ a > 0, t < a / (‖u‖ + 1) → t * ‖u‖ < a := by
      intro a _ h
      rw [lt_div_iff₀ (by positivity)] at h
      nlinarith [norm_nonneg u]
    have htδ : t * ‖u‖ < δ :=
      hsmall δ hδ (htm.trans_le (min_le_left _ _))
    have htη₀ : t * ‖u‖ < η₀ :=
      hsmall η₀ hη₀ (htm.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    have htC : C ^ 2 * N * t ≤ η := by
      have h1 : t < η / (C ^ 2 * N + 1) :=
        htm.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      rw [lt_div_iff₀ (by positivity)] at h1
      nlinarith [mul_nonneg (sq_nonneg C) hN]
    have hnorm : ‖t • u‖ = t * ‖u‖ := by rw [norm_smul, Real.norm_of_nonneg ht.le]
    -- The DQM remainder at `h = t u`, `g = 0`.
    set s := S.rootDens ν (θ₀ + t • u) with hsdef
    have hsm : MemLp s 2 ν := memLp_sqrt_likelihoodRatio (P := ν) (S.model _)
    set R : 𝒳 → ℝ := fun x => s x - q x - t / 2 * (⟪u, ℓ x⟫_ℝ * q x) with hRdef
    have hRm : MemLp R 2 ν := (hsm.sub hqm).sub (hwm.const_mul (t / 2))
    have hR2 : ∫ x, R x ^ 2 ∂ν ≤ ε * (t ^ 2 * N) := by
      have hr := hd (t • u) 0 (by rw [hnorm]; exact htδ) (by simpa using hδ)
      simp only [sub_zero, add_zero] at hr
      have he : ∀ x, R x ^ 2 = (S.rootDens ν (θ₀ + t • u) x -
          S.rootDens ν θ₀ x - 1 / 2 * ⟪t • u, ℓ x⟫_ℝ * S.rootDens ν θ₀ x) ^ 2 := by
        intro x
        simp only [hRdef, hsdef, hqdef, real_inner_smul_left]
        ring
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => sq_nonneg _)
        (hRm.aestronglyMeasurable.pow 2)]
      refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
      calc ∫⁻ x, ENNReal.ofReal (R x ^ 2) ∂ν
          = ∫⁻ x, ENNReal.ofReal ((S.rootDens ν (θ₀ + t • u) x - S.rootDens ν θ₀ x -
              1 / 2 * ⟪t • u, ℓ x⟫_ℝ * S.rootDens ν θ₀ x) ^ 2) ∂ν :=
            lintegral_congr fun x => by rw [he x]
        _ ≤ ENNReal.ofReal (ε * ‖t • u‖ ^ 2) := hr
        _ = ENNReal.ofReal (ε * (t ^ 2 * N)) := by rw [hnorm, mul_pow]
    -- The Hellinger term: `H = 2 − 2 ν(sq) ≤ C² t² N`.
    have := S.isProbabilityMeasure_model (θ₀ + t • u)
    have := S.isProbabilityMeasure_model θ₀
    set H := (hellSq (S.model (θ₀ + t • u)) (S.model θ₀)).toReal with hHdef
    have hHC : H ≤ C ^ 2 * N * t * t := by
      have h1 := hC (t • u) (by rw [hnorm]; exact htη₀)
      rw [hnorm] at h1
      have h2 := pow_le_pow_left₀ (hellDist_nonneg _ _) h1 2
      rw [hellDist_sq] at h2
      nlinarith
    have hsq : Integrable (fun x => s x * q x) ν := hsm.integrable_mul hqm
    have hss : Integrable (fun x => s x * s x) ν := hsm.integrable_mul hsm
    have hRq : Integrable (fun x => R x * q x) ν := hRm.integrable_mul hqm
    have hH : H = 2 - 2 * ∫ x, s x * q x ∂ν := by
      have hfin : Integrable (fun x => (s x - q x) ^ 2) ν := (hsm.sub hqm).integrable_sq
      have hsq' : Integrable (fun x => s x * s x + q x * q x) ν := hss.add hqq
      have hsq2 : Integrable (fun x => 2 * (s x * q x)) ν := hsq.const_mul 2
      rw [hHdef, S.hellSq_eq_lintegral_rootDens ν hac, ← hsdef, ← hqdef,
        ← ofReal_integral_eq_lintegral_ofReal hfin (ae_of_all _ fun x => sq_nonneg _),
        ENNReal.toReal_ofReal (integral_nonneg fun x => sq_nonneg _)]
      have he : (fun x => (s x - q x) ^ 2) =
          fun x => (s x * s x + q x * q x) - 2 * (s x * q x) := by
        funext x
        ring
      rw [he, integral_sub hsq' hsq2, integral_add hss hqq,
        integral_const_mul, S.integral_rootDens_mul_self ν hac, hqq1]
      ring
    have hsqI : ∫ x, s x * q x ∂ν = 1 + t / 2 * I + ∫ x, R x * q x ∂ν := by
      have he : (fun x => s x * q x) =
          fun x => (q x * q x + t / 2 * (⟪u, ℓ x⟫_ℝ * q x * q x)) + R x * q x := by
        funext x
        simp only [hRdef]
        ring
      have h2 : Integrable (fun x => t / 2 * (⟪u, ℓ x⟫_ℝ * q x * q x)) ν := hwq.const_mul _
      have h1 : Integrable (fun x => q x * q x + t / 2 * (⟪u, ℓ x⟫_ℝ * q x * q x)) ν :=
        hqq.add h2
      rw [he, integral_add h1 hRq, integral_add hqq h2, integral_const_mul, hqq1, hwqI]
    -- Young: `|ν(Rq)| ≤ ν(R²)/(2λ) + λ/2` with `λ = tη`.
    have hJ : |∫ x, R x * q x ∂ν| ≤ (∫ x, R x ^ 2 ∂ν) / (2 * (t * η)) + t * η / 2 := by
      have hb : Integrable (fun x => R x ^ 2 / (2 * (t * η)) + t * η / 2 * (q x * q x)) ν :=
        (hRm.integrable_sq.div_const _).add (hqq.const_mul _)
      calc |∫ x, R x * q x ∂ν| ≤ ∫ x, |R x * q x| ∂ν := abs_integral_le_integral_abs
        _ ≤ ∫ x, R x ^ 2 / (2 * (t * η)) + t * η / 2 * (q x * q x) ∂ν := by
            refine integral_mono hRq.abs hb fun x => ?_
            show |R x * q x| ≤ R x ^ 2 / (2 * (t * η)) + t * η / 2 * (q x * q x)
            rw [abs_mul, abs_of_nonneg (hq0 x), div_add' _ _ _ (by positivity),
              le_div_iff₀ (by positivity)]
            nlinarith [sq_nonneg (|R x| - t * η * q x), sq_abs (R x), hq0 x]
        _ = (∫ x, R x ^ 2 ∂ν) / (2 * (t * η)) + t * η / 2 := by
            rw [integral_add (hRm.integrable_sq.div_const _) (hqq.const_mul _), integral_div,
              integral_const_mul, hqq1, mul_one]
    have hJ' : |∫ x, R x * q x ∂ν| ≤ t * (ε * N / η) / 2 + t * η / 2 := by
      refine hJ.trans (add_le_add_left ?_ _)
      calc (∫ x, R x ^ 2 ∂ν) / (2 * (t * η)) ≤ ε * (t ^ 2 * N) / (2 * (t * η)) :=
            div_le_div_of_nonneg_right hR2 (by positivity)
        _ = t * (ε * N / η) / 2 := by field_simp
    have hεN : ε * N / η ≤ η := by
      rw [div_le_iff₀ hη, hεdef, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg η]
    -- `t I = −H − 2 ν(Rq)`.
    have htI : t * |I| ≤ H + 2 * |∫ x, R x * q x ∂ν| := by
      have he : t * I = -H - 2 * ∫ x, R x * q x ∂ν := by rw [hH, hsqI]; ring
      have hH0 : 0 ≤ H := ENNReal.toReal_nonneg
      rw [← abs_of_pos ht, ← abs_mul, he]
      calc |-H - 2 * ∫ x, R x * q x ∂ν| ≤ |-H| + |2 * ∫ x, R x * q x ∂ν| := abs_sub _ _
        _ = H + 2 * |∫ x, R x * q x ∂ν| := by
            rw [abs_neg, abs_of_nonneg hH0, abs_mul, abs_two]
    have h3 : t * |I| ≤ t * (3 * η) := by
      have h4 : t * (ε * N / η) ≤ t * η := mul_le_mul_of_nonneg_left hεN ht.le
      nlinarith
    exact le_of_mul_le_mul_left h3 ht
  by_contra hne
  have hpos : 0 < |I| := abs_pos.2 hne
  have := key (|I| / 6) (by positivity)
  linarith

/-- The score has mean zero: `P_{θ₀} ℓ̇ = 0`. -/
theorem integral_score_eq_zero {ν : Measure 𝒳} [SigmaFinite ν] (hac : ∀ θ, S.model θ ≪ ν)
    {θ₀ : E} {ℓ : 𝒳 → E} (hℓ : MemLp ℓ 2 (S.model θ₀)) (hdqm : S.UniformDQM ν θ₀ ℓ) :
    ∫ x, ℓ x ∂S.model θ₀ = 0 := by
  have h0 := S.integral_inner_score_eq_zero hac hℓ hdqm (∫ x, ℓ x ∂S.model θ₀)
  rw [integral_inner (MemLp.integrable one_le_two hℓ)] at h0
  exact inner_self_eq_zero.1 h0

/-- **Item 7 of `docs/Deviations.md`**: Theorem 2's rate in `h` and Euclidean consistency give the
Euclidean rate, under positive definite `I_{θ₀}`. -/
theorem boundedOuterProb_sqrt_mul_norm_sub {ν : Measure 𝒳} [SigmaFinite ν]
    (hac : ∀ θ, S.model θ ≪ ν) {θ₀ : E} {ℓ : 𝒳 → E} (hℓ : MemLp ℓ 2 (S.model θ₀))
    (hdqm : S.UniformDQM ν θ₀ ℓ) (hI : (S.fisherInfo θ₀ ℓ).PosDef) {θhat : ℕ → Ω → E}
    (hcons : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => S.μ {ω | ε < ‖θhat n ω - θ₀‖}) atTop (𝓝 0))
    (hrate : BoundedOuterProb (fun _ => S.μ) fun n ω =>
      Real.sqrt n * hellDist (S.model (θhat n ω)) (S.model θ₀)) :
    BoundedOuterProb (fun _ => S.μ) fun n ω => Real.sqrt n * ‖θhat n ω - θ₀‖ := by
  obtain ⟨c, η, hc, hη, hle⟩ := S.exists_le_hellDist_of_uniformDQM hac hℓ hdqm hI
  intro ε hε
  obtain ⟨K, hK⟩ := hrate (ε / 2) (half_pos hε)
  have hfar := (hcons (η / 2) (half_pos hη)).eventually_lt_const
    (ENNReal.ofReal_pos.2 (half_pos hε))
  refine ⟨K / c, ?_⟩
  filter_upwards [hK, hfar] with n hn hn'
  -- Off `{η/2 < ‖θ̂ − θ₀‖}`, `c ‖θ̂ − θ₀‖ ≤ h(θ̂, θ₀)`.
  have hsub : {ω | K / c < |Real.sqrt n * ‖θhat n ω - θ₀‖|} ⊆
      {ω | η / 2 < ‖θhat n ω - θ₀‖} ∪
        {ω | K < |Real.sqrt n * hellDist (S.model (θhat n ω)) (S.model θ₀)|} := by
    intro ω hω
    have hω : K / c < |Real.sqrt n * ‖θhat n ω - θ₀‖| := hω
    rcases lt_or_ge (η / 2) ‖θhat n ω - θ₀‖ with h | h
    · exact Or.inl h
    right
    have h1 := hle (θhat n ω - θ₀) (by linarith)
    rw [add_sub_cancel] at h1
    rw [abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)),
      div_lt_iff₀ hc] at hω
    show K < |Real.sqrt n * hellDist (S.model (θhat n ω)) (S.model θ₀)|
    calc K < Real.sqrt n * ‖θhat n ω - θ₀‖ * c := hω
      _ = Real.sqrt n * (c * ‖θhat n ω - θ₀‖) := by ring
      _ ≤ Real.sqrt n * hellDist (S.model (θhat n ω)) (S.model θ₀) :=
          mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
      _ ≤ _ := le_abs_self _
  calc S.μ {ω | K / c < |Real.sqrt n * ‖θhat n ω - θ₀‖|}
      ≤ S.μ {ω | η / 2 < ‖θhat n ω - θ₀‖} +
          S.μ {ω | K < |Real.sqrt n * hellDist (S.model (θhat n ω)) (S.model θ₀)|} :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := add_le_add hn'.le hn
    _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]

end Setting

end Adversarial
