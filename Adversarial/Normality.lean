/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/

import Adversarial.GeneratorRate
import Adversarial.TwoSampleCLT
import EmpiricalProcess.Weak.AlmostSureRepresentation
import EmpiricalProcess.Statistics.IndependenceBootstrapZ
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Theorem 3: the expansion `√n(θ̂ − θ₀) = 2Ĩ⁻¹Zₙ + o*_P(1)`

* `Setting.LocalExpansion`: the conclusion of Lemma S.1 (PDF pp. 46–47), as a hypothesis.
* `Setting.OracleNearMin`: the consequence of Assumption 3 that Theorem 3 uses;
  `Setting.NearMinOrth.oracleNearMin` derives it from Assumption 3.
* `Setting.normality_expansion`: the expansion step of Theorem 3 (PDF pp. 42–43), by the paper's
  direct argument: compare `ĥ = √n(θ̂ − θ₀)` with the minimizer `h̆ = 2Ĩ⁻¹Zₙ` of the quadratic
  `q(h) = −h'Zₙ + h'Ĩh/4`.
* `map_matVec_multivariateGaussian`: `A·N(0, V) = N(0, AVA')` for a square `A`, from the
  library's rectangular `map_multivariateGaussian_mulVec`; `posSemidef_mul_mul_of_isHermitian`:
  `AVA` is PSD.
* `boundedOuterProb_norm_of_tendstoInDistribution`: convergence in distribution gives `O*_P(1)`.
* `Setting.normality_of_oracleNearMin`, `Setting.normality`: **Theorem 3**, the limit law
  `√n(θ̂ − θ₀) ⇝ N(0, Ĩ⁻¹(4 linVar)Ĩ⁻¹)`, carried to the possibly nonmeasurable `θ̂` by E9 and E8.
-/

universe u v

namespace Adversarial

open MeasureTheory ProbabilityTheory Set Filter Topology Matrix
open scoped ENNReal NNReal InnerProductSpace
open EmpiricalProcess (DistTendstoOuterProb WeakConv posSemidef_covMatrix
    map_multivariateGaussian_mulVec)
open EmpiricalProcess.MEstimators (BoundedOuterProb TendstoZeroOuterProb)

variable {k : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin k)

/-- The image of `N(0, V)` under `x ↦ Ax` is `N(0, AVA')`: the square case. -/
theorem map_matVec_multivariateGaussian {V : Matrix (Fin k) (Fin k) ℝ} (hV : V.PosSemidef)
    (A : Matrix (Fin k) (Fin k) ℝ) :
    (multivariateGaussian 0 V).map (matVec A) = multivariateGaussian 0 (A * V * Aᵀ) :=
  map_multivariateGaussian_mulVec hV A

theorem posSemidef_mul_mul_of_isHermitian {V : Matrix (Fin k) (Fin k) ℝ} (hV : V.PosSemidef)
    {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.IsHermitian) : (A * V * A).PosSemidef := by
  have h := hV.mul_mul_conjTranspose_same A
  rwa [hA.eq] at h

/-- A sequence converging in distribution is `O*_P(1)` in norm. -/
theorem boundedOuterProb_norm_of_tendstoInDistribution {Ω : Type*} [MeasurableSpace Ω]
    {Y : ℕ → Ω → E} {L : Measure E} [IsProbabilityMeasure L] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (h : TendstoInDistribution Y atTop id (fun _ => μ) L)
    (hY : ∀ n, Measurable (Y n)) :
    BoundedOuterProb (fun _ => μ) fun n ω => ‖Y n ω‖ := by
  intro ε hε
  set F : ℕ → Set E := fun j => {v | (j : ℝ) ≤ ‖v‖} with hFdef
  have hcl : ∀ j, IsClosed (F j) := fun j => isClosed_le continuous_const continuous_norm
  -- `L{v : j ≤ ‖v‖} → 0`.
  have hF : Tendsto (fun j => L (F j)) atTop (𝓝 0) := by
    have hI : (⋂ j, F j) = ∅ := by
      ext v
      simp only [hFdef, mem_iInter, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall,
        not_le]
      exact exists_nat_gt ‖v‖
    have h0 := tendsto_measure_iInter_atTop (μ := L)
      (fun j => (hcl j).measurableSet.nullMeasurableSet)
      (fun i j hij v (hv : (j : ℝ) ≤ ‖v‖) => (show (i : ℝ) ≤ ‖v‖ from
        (Nat.cast_le.2 hij).trans hv)) ⟨0, measure_ne_top _ _⟩
    rwa [hI, measure_empty] at h0
  obtain ⟨j, hj⟩ := (hF.eventually_lt_const (ENNReal.ofReal_pos.2 hε)).exists
  refine ⟨j, ?_⟩
  -- Portmanteau on the closed set `F j`.
  have hlim := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h.tendsto (hcl j)
  simp only [Measure.map_id] at hlim
  filter_upwards [eventually_lt_of_limsup_lt (hlim.trans_lt hj)] with n hn
  replace hn : (Measure.map (Y n) μ) (F j) < ENNReal.ofReal ε := hn
  rw [Measure.map_apply (hY n) (hcl j).measurableSet] at hn
  refine (measure_mono ?_).trans hn.le
  intro ω hω
  have hω' : (j : ℝ) < |‖Y n ω‖| := hω
  rw [abs_of_nonneg (norm_nonneg _)] at hω'
  exact hω'.le

namespace Setting

variable {Ω : Type u} {𝒳 𝒵 : Type v} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
  [MeasurableSpace 𝒵] (S : Setting Ω 𝒳 𝒵 (EuclideanSpace ℝ (Fin k)))

/-- **The conclusion of Lemma S.1** (PDF pp. 46–47, second form, with `o*_P(1 + n/m) = o*_P(1)`
under Assumption 2): uniformly in `h` in each compact `K`,
`n[𝕄_{θ₀+h/√n}(D_{θ₀+h/√n}) − 𝕄_{θ₀}(D_{θ₀})] = −h'Zₙ + h'Ĩh/4 + o*_P(1)`, at the version `D`.
`Setting.localExpansion_of_popExpansion` derives it from `PopExpansion` and the uniform
negligibility of `remX`, `remZ` (items 8, 13–14 of `docs/Deviations.md`). -/
def LocalExpansion (D : E → 𝒳 → ℝ) (θ₀ : E) (ℓ : 𝒳 → E) (τ : 𝒵 → E)
    (Itilde : Matrix (Fin k) (Fin k) ℝ) : Prop :=
  ∀ K : Set E, IsCompact K → ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => S.μ {ω | ∃ h ∈ K, ε <
    |(n : ℝ) * (S.sampleCrit n (θ₀ + (Real.sqrt n)⁻¹ • h) (D (θ₀ + (Real.sqrt n)⁻¹ • h)) ω -
        S.sampleCrit n θ₀ (D θ₀) ω) -
      (-⟪h, S.linTerm D θ₀ ℓ τ n ω⟫_ℝ + quadForm Itilde h / 4)|}) atTop (𝓝 0)

/-- The consequence of Assumption 3 that Theorem 3 uses (PDF p. 42):
`𝕄_{θ̂}(D_{θ̂}) ≤ 𝕄_θ(D_θ) + Rₙ` on `G_n = {h(θ, θ₀) < ηₙ}`, `ηₙ√n → ∞`, `nRₙ = o*_P(1)`. -/
def OracleNearMin {Θ : Type*} (S : Setting Ω 𝒳 𝒵 Θ) (θ₀ : Θ) (D : Θ → 𝒳 → ℝ)
    (θhat : ℕ → Ω → Θ) : Prop :=
  ∃ η : ℕ → ℝ, Tendsto (fun n => η n * Real.sqrt n) atTop atTop ∧
    ∃ R : ℕ → Ω → ℝ, TendstoZeroOuterProb (fun _ => S.μ) (fun n ω => n * R n ω) ∧
      ∀ n ω θ, hellDist (S.model θ) (S.model θ₀) < η n →
        S.sampleCrit n (θhat n ω) (D (θhat n ω)) ω ≤ S.sampleCrit n θ (D θ) ω + R n ω

/-- Assumption 3 implies `OracleNearMin` (remainder `2R`). General `Θ`. -/
theorem NearMinOrth.oracleNearMin {Θ : Type*} {S : Setting Ω 𝒳 𝒵 Θ} {θ₀ : Θ}
    {D : Θ → 𝒳 → ℝ} {Dhat : ℕ → Ω → Θ → 𝒳 → ℝ} {θhat : ℕ → Ω → Θ}
    (h : S.NearMinOrth θ₀ D Dhat θhat) : S.OracleNearMin θ₀ D θhat := by
  obtain ⟨η, hη, R, hR, hall⟩ := h
  refine ⟨η, hη, fun n ω => 2 * R n ω, fun ε hε => ?_, fun n ω θ hθ => ?_⟩
  · refine (hR (ε / 2) (half_pos hε)).congr fun n => ?_
    congr 1
    ext ω
    show ε / 2 < |(n : ℝ) * R n ω| ↔ ε < |(n : ℝ) * (2 * R n ω)|
    rw [show (n : ℝ) * (2 * R n ω) = 2 * (n * R n ω) by ring, abs_mul 2, abs_two]
    constructor <;> intro h <;> linarith
  · obtain ⟨h1, h2⟩ := hall n ω θ hθ
    linarith

/-- The identity `θ₀ + n^{-1/2} • (n^{1/2} • (θ - θ₀)) = θ`; it needs `0 < n` so that `√n ≠ 0`. -/
theorem add_inv_sqrt_smul_sqrt_smul_sub {n : ℕ} (hn : 0 < n) (θ₀ θ : E) :
    θ₀ + (Real.sqrt n)⁻¹ • (Real.sqrt n • (θ - θ₀)) = θ := by
  have hs : Real.sqrt n ≠ 0 := (Real.sqrt_pos.2 (Nat.cast_pos.2 hn)).ne'
  rw [smul_smul, inv_mul_cancel₀ hs, one_smul, add_sub_cancel]

/-- With `q(h) = −⟨h, Z⟩ + h'Ĩh/4` and `h̆ = 2Ĩ⁻¹Z`, `q(h) − q(h̆) = ¼(h − h̆)'Ĩ(h − h̆)`. -/
private theorem quad_sub_quad {I : Matrix (Fin k) (Fin k) ℝ} (hI : I.PosDef) (Z h : E) :
    (-⟪h, Z⟫_ℝ + quadForm I h / 4) -
        (-⟪matVec (2 • I⁻¹) Z, Z⟫_ℝ + quadForm I (matVec (2 • I⁻¹) Z) / 4) =
      quadForm I (h - matVec (2 • I⁻¹) Z) / 4 := by
  set b := matVec (2 • I⁻¹) Z with hb
  have hIb : I *ᵥ b.ofLp = Z.ofLp + Z.ofLp := by
    rw [hb, matVec, WithLp.ofLp_toLp, mulVec_mulVec, Matrix.mul_smul,
      mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hI.isUnit), two_smul, add_mulVec,
      one_mulVec]
  have hT : Iᵀ = I := by
    simpa [conjTranspose_eq_transpose_of_trivial] using hI.isHermitian.eq
  have hsym : ∀ x y : Fin k → ℝ, x ⬝ᵥ I *ᵥ y = y ⬝ᵥ I *ᵥ x := by
    intro x y
    rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, hT]
  simp only [quadForm, inner_eq_dotProduct, WithLp.ofLp_sub, mulVec_sub, dotProduct_sub,
    sub_dotProduct]
  rw [hsym b.ofLp h.ofLp, hIb]
  simp only [dotProduct_add]
  ring

/-- `‖Av‖ ≤ ‖A‖_{op}‖v‖` on `ℝᵏ`. -/
private theorem norm_matVec_le (A : Matrix (Fin k) (Fin k) ℝ) (v : E) :
    ‖matVec A v‖ ≤ ‖Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℝ) A‖ * ‖v‖ :=
  (Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℝ) A).le_opNorm v

/-- **Theorem 3, expansion**: `√n(θ̂ − θ₀) = 2Ĩ⁻¹Zₙ + o*_P(1)`. -/
theorem normality_expansion {θ₀ : E} {D : E → 𝒳 → ℝ} {ℓ : 𝒳 → E} {τ : 𝒵 → E}
    {Itilde : Matrix (Fin k) (Fin k) ℝ} (hI : Itilde.PosDef)
    (hS1 : S.LocalExpansion D θ₀ ℓ τ Itilde)
    (hZ : BoundedOuterProb (fun _ => S.μ) fun n ω => ‖S.linTerm D θ₀ ℓ τ n ω‖)
    {C η₀ : ℝ} (hη₀ : 0 < η₀)
    (hlip : ∀ g : E, ‖g‖ < η₀ → hellDist (S.model (θ₀ + g)) (S.model θ₀) ≤ C * ‖g‖)
    {θhat : ℕ → Ω → E} (hA3 : S.OracleNearMin θ₀ D θhat)
    (hrate : BoundedOuterProb (fun _ => S.μ) fun n ω =>
      Real.sqrt n * ‖θhat n ω - θ₀‖) :
    DistTendstoOuterProb (fun _ => S.μ) (fun (n : ℕ) ω => Real.sqrt n • (θhat n ω - θ₀))
      (fun n ω => matVec (2 • Itilde⁻¹) (S.linTerm D θ₀ ℓ τ n ω)) atTop := by
  obtain ⟨η, hη, R, hR, hall⟩ := hA3
  obtain ⟨c, hc, hcq⟩ := exists_mul_norm_sq_le_quadForm hI
  -- `h̆ = 2Ĩ⁻¹Zₙ = O*_P(1)`.
  have hZb : BoundedOuterProb (fun _ => S.μ) fun n ω =>
      ‖matVec (2 • Itilde⁻¹) (S.linTerm D θ₀ ℓ τ n ω)‖ := by
    refine BoundedOuterProb.of_abs_le
      (c := ‖Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℝ) (2 • Itilde⁻¹)‖) hZ
      (Eventually.of_forall fun n ω => ?_)
    rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)]
    exact norm_matVec_le _ _
  intro ε hε
  rw [ENNReal.tendsto_nhds_zero]
  intro e he
  obtain ⟨r, -, hr, hre⟩ := ENNReal.lt_iff_exists_real_btwn.1 he
  have hr0 : 0 < r := ENNReal.ofReal_pos.1 hr
  -- Choose `M` and `K = closedBall 0 M`.
  obtain ⟨M₁, hM₁⟩ := hrate (r / 4) (by positivity)
  obtain ⟨M₂, hM₂⟩ := hZb (r / 4) (by positivity)
  set M := max (max M₁ M₂) 0 with hMdef
  have hM0 : 0 ≤ M := le_max_right _ _
  set C' := max C 0 with hC'def
  set ε' := c * ε ^ 2 / 24 with hε'def
  have hε' : 0 < ε' := by positivity
  have hK := hS1 (Metric.closedBall 0 M) (isCompact_closedBall 0 M) ε' hε'
  -- The good event, eventually in `n`.
  have hsqrt : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hδ : 0 < ENNReal.ofReal (r / 4) := ENNReal.ofReal_pos.2 (by positivity)
  filter_upwards [hM₁, hM₂, ENNReal.tendsto_nhds_zero.1 hK _ hδ,
    ENNReal.tendsto_nhds_zero.1 (hR ε' hε') _ hδ, eventually_gt_atTop 0,
    hsqrt.eventually_gt_atTop (M / η₀), hη.eventually_gt_atTop (C' * M)]
    with n h1 h2 h3 h4 hn hsn hηn
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (Nat.cast_pos.2 hn)
  have hsub : {ω | ε < dist (Real.sqrt n • (θhat n ω - θ₀))
        (matVec (2 • Itilde⁻¹) (S.linTerm D θ₀ ℓ τ n ω))} ⊆
      (({ω | M₁ < |Real.sqrt n * ‖θhat n ω - θ₀‖|} ∪
        {ω | M₂ < |‖matVec (2 • Itilde⁻¹) (S.linTerm D θ₀ ℓ τ n ω)‖|}) ∪
        {ω | ∃ h ∈ Metric.closedBall (0 : E) M, ε' <
          |(n : ℝ) * (S.sampleCrit n (θ₀ + (Real.sqrt n)⁻¹ • h) (D (θ₀ + (Real.sqrt n)⁻¹ • h)) ω -
              S.sampleCrit n θ₀ (D θ₀) ω) -
            (-⟪h, S.linTerm D θ₀ ℓ τ n ω⟫_ℝ + quadForm Itilde h / 4)|}) ∪
        {ω | ε' < |(n : ℝ) * R n ω|} := by
    intro ω hω
    by_contra hnot
    simp only [mem_union, not_or] at hnot
    obtain ⟨⟨⟨g1, g2⟩, g3⟩, g4⟩ := hnot
    have g1 : Real.sqrt n * ‖θhat n ω - θ₀‖ ≤ M₁ := (le_abs_self _).trans (not_lt.1 g1)
    have g2 : ‖matVec (2 • Itilde⁻¹) (S.linTerm D θ₀ ℓ τ n ω)‖ ≤ M₂ :=
      (le_abs_self _).trans (not_lt.1 g2)
    have g3 : ∀ h ∈ Metric.closedBall (0 : E) M,
        |(n : ℝ) * (S.sampleCrit n (θ₀ + (Real.sqrt n)⁻¹ • h) (D (θ₀ + (Real.sqrt n)⁻¹ • h)) ω -
            S.sampleCrit n θ₀ (D θ₀) ω) -
          (-⟪h, S.linTerm D θ₀ ℓ τ n ω⟫_ℝ + quadForm Itilde h / 4)| ≤ ε' := by
      intro h hh
      by_contra hlt
      exact g3 ⟨h, hh, not_le.1 hlt⟩
    have g4 : |(n : ℝ) * R n ω| ≤ ε' := not_lt.1 g4
    have hω : ε < dist (Real.sqrt n • (θhat n ω - θ₀))
        (matVec (2 • Itilde⁻¹) (S.linTerm D θ₀ ℓ τ n ω)) := hω
    -- Notation: `ĥ`, `h̆`, `Z`.
    set Z := S.linTerm D θ₀ ℓ τ n ω with hZdef
    set hb := matVec (2 • Itilde⁻¹) Z with hbdef
    set hh := Real.sqrt n • (θhat n ω - θ₀) with hhdef
    have hhn : ‖hh‖ ≤ M := by
      rw [hhdef, norm_smul, Real.norm_of_nonneg hs.le]
      exact g1.trans ((le_max_left _ _).trans (le_max_left _ _))
    have hbn : ‖hb‖ ≤ M := g2.trans ((le_max_right _ _).trans (le_max_left _ _))
    have hhK : hh ∈ Metric.closedBall (0 : E) M := mem_closedBall_zero_iff.2 hhn
    have hbK : hb ∈ Metric.closedBall (0 : E) M := mem_closedBall_zero_iff.2 hbn
    -- `θ₀ + h̆/√n ∈ G_n`.
    have hgn : ‖(Real.sqrt n)⁻¹ • hb‖ ≤ M / Real.sqrt n := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hs.le), inv_mul_eq_div]
      exact div_le_div_of_nonneg_right hbn hs.le
    have hMs : M / Real.sqrt n < η₀ := by
      rw [div_lt_iff₀ hs]
      rw [div_lt_iff₀ hη₀] at hsn
      linarith
    have hG : hellDist (S.model (θ₀ + (Real.sqrt n)⁻¹ • hb)) (S.model θ₀) < η n := by
      refine (hlip _ (hgn.trans_lt hMs)).trans_lt ?_
      have hgn0 := norm_nonneg ((Real.sqrt n)⁻¹ • hb)
      calc C * ‖(Real.sqrt n)⁻¹ • hb‖ ≤ C' * ‖(Real.sqrt n)⁻¹ • hb‖ :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) hgn0
        _ ≤ C' * (M / Real.sqrt n) := mul_le_mul_of_nonneg_left hgn (le_max_right _ _)
        _ = C' * M / Real.sqrt n := by ring
        _ < η n := by rw [div_lt_iff₀ hs]; exact hηn
    have hnear := hall n ω _ hG
    have e1 := g3 hh hhK
    rw [hhdef, add_inv_sqrt_smul_sqrt_smul_sub hn, ← hhdef] at e1
    have e2 := g3 hb hbK
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hnear' := mul_le_mul_of_nonneg_left hnear hn0
    have hq := quad_sub_quad hI Z hh
    rw [← hbdef] at hq
    have hcq' := hcq (hh - hb)
    rw [abs_le] at e1 e2 g4
    have hd2 : ‖hh - hb‖ ^ 2 ≤ ε ^ 2 / 2 := by
      have : c * ‖hh - hb‖ ^ 2 ≤ c * (ε ^ 2 / 2) := by
        rw [hε'def] at e1 e2 g4
        nlinarith
      exact le_of_mul_le_mul_left this hc
    rw [dist_eq_norm] at hω
    nlinarith [norm_nonneg (hh - hb)]
  calc S.μ {ω | ε < dist (Real.sqrt n • (θhat n ω - θ₀))
        (matVec (2 • Itilde⁻¹) (S.linTerm D θ₀ ℓ τ n ω))}
      ≤ ENNReal.ofReal (r / 4) + ENNReal.ofReal (r / 4) + ENNReal.ofReal (r / 4) +
          ENNReal.ofReal (r / 4) := by
        refine (measure_mono hsub).trans ?_
        refine (measure_union_le _ _).trans (add_le_add ?_ h4)
        refine (measure_union_le _ _).trans (add_le_add ?_ h3)
        exact (measure_union_le _ _).trans (add_le_add h1 h2)
    _ = ENNReal.ofReal r := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring
    _ ≤ e := hre.le

/-- **Theorem 3 from `OracleNearMin`**. -/
theorem normality_of_oracleNearMin {κ : ℝ}
    (hm : GrowingSynthetic S.m κ) (θ₀ : E) {D : E → 𝒳 → ℝ} (hDm : ∀ θ, Measurable (D θ))
    (hD : ∀ θ x, D θ x ∈ Set.Icc 0 1) (hDae : ∀ θ, D θ =ᵐ[S.P₀ + S.model θ] S.oracle θ)
    {ν : Measure 𝒳} {ℓ : 𝒳 → E} {ℓ₂ : 𝒳 → Matrix (Fin k) (Fin k) ℝ}
    (hA5 : S.LocalRegularity ν θ₀ ℓ ℓ₂) {τ : 𝒵 → E} (hτm : Measurable τ) (hτ : MemLp τ 2 S.Pz)
    (hτ0 : ∫ z, τ z ∂S.Pz = 0) (hS1 : S.LocalExpansion D θ₀ ℓ τ (S.adversarialInfo θ₀ ℓ ℓ₂))
    {θhat : ℕ → Ω → E} (hA3 : S.OracleNearMin θ₀ D θhat)
    (hrate : BoundedOuterProb (fun _ => S.μ) fun n ω =>
      Real.sqrt n * ‖θhat n ω - θ₀‖) :
    DistTendstoOuterProb (fun _ => S.μ) (fun (n : ℕ) ω => Real.sqrt n • (θhat n ω - θ₀))
        (fun n ω => matVec (2 • (S.adversarialInfo θ₀ ℓ ℓ₂)⁻¹) (S.linTerm D θ₀ ℓ τ n ω)) atTop ∧
      WeakConv (fun _ => S.μ) (fun (n : ℕ) ω => Real.sqrt n • (θhat n ω - θ₀)) atTop
        (multivariateGaussian 0 ((S.adversarialInfo θ₀ ℓ ℓ₂)⁻¹ * (4 • S.linVar D θ₀ ℓ τ κ) *
          (S.adversarialInfo θ₀ ℓ ℓ₂)⁻¹)) := by
  have := hA5.sigmaFinite
  have hI := hA5.posDef
  obtain ⟨C, η₀, hη₀, hlip⟩ :=
    S.exists_hellDist_le_of_uniformDQM hA5.ac hA5.memLp_score hA5.uniformDQM
  have hCLT := S.tendstoInDistribution_linTerm hm hDm hD hDae hA5.measurable_score
    hA5.memLp_score hτm hτ hτ0
  have hZm := S.measurable_linTerm (θ₀ := θ₀) hDm hA5.measurable_score hτm
  -- The expansion (first conjunct).
  have h1 := S.normality_expansion hI hS1
    (boundedOuterProb_norm_of_tendstoInDistribution hCLT hZm) hη₀ hlip hA3 hrate
  refine ⟨h1, ?_⟩
  -- `h̆ₙ = 2Ĩ⁻¹Zₙ ⇝ N(0, 2Ĩ⁻¹ linVar 2Ĩ⁻¹)`.
  set Itl := S.adversarialInfo θ₀ ℓ ℓ₂ with hItl
  set V := S.linVar D θ₀ ℓ τ κ with hVdef
  set A : Matrix (Fin k) (Fin k) ℝ := 2 • Itl⁻¹ with hAdef
  have hAc : Continuous (matVec A) :=
    (Matrix.toEuclideanCLM (n := Fin k) (𝕜 := ℝ) A).continuous
  have hV : V.PosSemidef :=
    (posSemidef_covMatrix (S.memLp_scoreX hDm hD hDae hA5.measurable_score
      hA5.memLp_score)).add ((posSemidef_covMatrix (S.memLp_scoreZ hDm hD
      hA5.measurable_score hA5.memLp_score hτ)).smul hm.1)
  have hW : WeakConv (fun _ : ℕ => S.μ)
      (fun n => matVec A ∘ S.linTerm D θ₀ ℓ τ n) atTop
      ((multivariateGaussian 0 V).map (matVec A)) :=
    (EmpiricalProcess.weakConv_iff_tendstoInDistribution (fun n => hAc.measurable.comp (hZm n))
      hAc.measurable).2 (hCLT.continuous_comp hAc)
  have hT : Itlᵀ = Itl := by
    simpa [conjTranspose_eq_transpose_of_trivial] using hI.isHermitian.eq
  have hcov : A * V * Aᵀ = Itl⁻¹ * (4 • V) * Itl⁻¹ := by
    rw [hAdef, transpose_smul, transpose_nonsing_inv, hT]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    norm_num
  rw [map_matVec_multivariateGaussian hV, hcov] at hW
  -- E8 with `d(h̆ₙ, ĥₙ) → 0` in outer probability.
  refine EmpiricalProcess.WeakConv.of_distTendstoOuterProb hW
    fun ε hε => (h1 ε hε).congr fun n => ?_
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq]
  exact ⟨fun h => lt_of_lt_of_eq h (dist_comm _ _), fun h => lt_of_lt_of_eq h (dist_comm _ _)⟩

-- `hDhat` is unused: by the library's convention (`docs/Deviations.md`, (e)), sieve
-- discriminators satisfy `IsDisc`.
set_option linter.unusedVariables false in
/-- **Theorem 3** (PDF p. 31), with `V = 4 • linVar`, `Θ = ℝᵏ`, and the Euclidean rate (items 11,
12, and 7 of `docs/Deviations.md`), and Lemma S.1's conclusion as `hS1`. -/
theorem normality {κ : ℝ}
    (hm : GrowingSynthetic S.m κ) (θ₀ : E) {D : E → 𝒳 → ℝ} (hDm : ∀ θ, Measurable (D θ))
    (hD : ∀ θ x, D θ x ∈ Set.Icc 0 1) (hDae : ∀ θ, D θ =ᵐ[S.P₀ + S.model θ] S.oracle θ)
    {ν : Measure 𝒳} {ℓ : 𝒳 → E} {ℓ₂ : 𝒳 → Matrix (Fin k) (Fin k) ℝ}
    (hA5 : S.LocalRegularity ν θ₀ ℓ ℓ₂) {τ : 𝒵 → E} (hτm : Measurable τ) (hτ : MemLp τ 2 S.Pz)
    (hτ0 : ∫ z, τ z ∂S.Pz = 0) (hS1 : S.LocalExpansion D θ₀ ℓ τ (S.adversarialInfo θ₀ ℓ ℓ₂))
    {Dhat : ℕ → Ω → E → 𝒳 → ℝ} (hDhat : ∀ n ω θ, IsDisc (Dhat n ω θ))
    {θhat : ℕ → Ω → E} (hA3 : S.NearMinOrth θ₀ D Dhat θhat)
    (hrate : BoundedOuterProb (fun _ => S.μ) fun n ω =>
      Real.sqrt n * ‖θhat n ω - θ₀‖) :
    DistTendstoOuterProb (fun _ => S.μ) (fun (n : ℕ) ω => Real.sqrt n • (θhat n ω - θ₀))
        (fun n ω => matVec (2 • (S.adversarialInfo θ₀ ℓ ℓ₂)⁻¹) (S.linTerm D θ₀ ℓ τ n ω)) atTop ∧
      WeakConv (fun _ => S.μ) (fun (n : ℕ) ω => Real.sqrt n • (θhat n ω - θ₀)) atTop
        (multivariateGaussian 0 ((S.adversarialInfo θ₀ ℓ ℓ₂)⁻¹ * (4 • S.linVar D θ₀ ℓ τ κ) *
          (S.adversarialInfo θ₀ ℓ ℓ₂)⁻¹)) :=
  S.normality_of_oracleNearMin hm θ₀ hDm hD hDae hA5 hτm hτ hτ0 hS1
    hA3.oracleNearMin hrate

end Setting

end Adversarial
