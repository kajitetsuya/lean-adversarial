/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/

import Adversarial.SqrtTaylor
import EmpiricalProcess.Weak.RandomProjectionMixture

/-!
# The population expansion from Assumption 5

With densities `p₀ = dP₀/dν` and `p_θ = dP_θ/dν` as in `popExpansion_of_smooth`, write
`s_θ = log(p_θ/p_{θ₀})` (`logLR`), `s⁺ = max(s, 0)`, `L₀ = log(1 − D_{θ₀})`, and `D = D_{θ₀}`.

* `Setting.LogLRMoments`: `P_{θ₀}|s_θ|³e^{s_θ⁺} = o(‖θ − θ₀‖²)` and
  `P_{θ₀}L₀²s_θ²e^{s_θ⁺} = O(‖θ − θ₀‖²)`.
* `Setting.oracleCrit_expansion_of_dqm`: under Assumption 5, `L₀, L₀ℓ̇ ∈ L²(P_{θ₀})`, and
  `LogLRMoments`, `M(θ₀ + g) − M(θ₀) = ⟪g, P_{θ₀}L₀ℓ̇⟫ + g'Ĩg/4 + o(‖g‖²)`. No derivative of `p_θ`
  in `θ` appears.
* `eq_zero_of_isLocalMin_of_expansion`: an expansion with linear term `⟪g, c⟫` at a local
  minimizer forces `c = 0`.
* `Setting.popExpansion_of_dqm`: with local minimality of `M` at `θ₀`, the linear term vanishes
  and `PopExpansion` holds; `Setting.normality_of_dqm` is Theorem 3 from it.
* `Setting.logLRMoments_of_lipschitz`: `|s_θ| ≤ ‖θ − θ₀‖H` with `P_{θ₀}(1 + L₀²)e^{cH} < ∞`
  implies `LogLRMoments`.

The proof expands `u ↦ φ(a, u²)` (`crossEnt`) to second order at `u₀ = √p_{θ₀}`
(`abs_crossEnt_sqrt_taylor_le`), with `Δ = √p_θ − √p_{θ₀} = √p_{θ₀}(e^{s/2} − 1)`:
`φ(a, p_θ) − φ(a, p_{θ₀}) = 2u₀L₀Δ + (L₀ + 2D)Δ² + R`, `|R| ≤ 3|s|Δ² ≤ ¾p_{θ₀}|s|³e^{s⁺}`.
Twice DQM writes `Δ = T u₀ + r₂` with `T = ½⟨g, ℓ̇⟩ + ¼g'ℓ̈g + ⅛⟨g, ℓ̇⟩²`, and uniform DQM
writes `Δ = A + r₁` with `A = ½⟨g, ℓ̇⟩u₀`. Then
`2u₀L₀Δ + (L₀ + 2D)Δ² = p_{θ₀}m + 2u₀L₀r₂ + r₁(L₀ + 2D)(Δ + A)`, where
`m = ⟨g, L₀ℓ̇⟩ + ½∑ᵢⱼ gᵢgⱼ (D ℓ̇ᵢℓ̇ⱼ + (ℓ̈ᵢⱼ + ℓ̇ᵢℓ̇ⱼ)L₀)` integrates to `⟪g, P_{θ₀}L₀ℓ̇⟫ + g'Ĩg/4`.
The two DQM remainders are bounded by Young's inequality, the cubic one by `hmom.cube`.
-/

universe u v

namespace Adversarial

open MeasureTheory Set Filter Topology Matrix
open scoped ENNReal NNReal InnerProductSpace
open EmpiricalProcess (DistTendstoOuterProb WeakConv inner_sq_le_norm_sq_mul_norm_sq)
open EmpiricalProcess.MEstimators (BoundedOuterProb)

variable {k : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin k)

/-- `s_θ = log(p_θ/p_{θ₀})`. -/
noncomputable def logLR {𝒳 : Type*} (p : E → 𝒳 → ℝ) (θ₀ θ : E) (x : 𝒳) : ℝ :=
  Real.log (p θ x / p θ₀ x)

/-! ### Bookkeeping for `∫⁻ ENNReal.ofReal` -/

section Lintegral

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- Bounds on `∫⁻ ofReal f` and `∫⁻ ofReal h` add up. -/
private theorem lintegral_ofReal_add_le {f h : α → ℝ} (hh : AEMeasurable h μ) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hf : ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≤ ENNReal.ofReal a)
    (hh' : ∫⁻ x, ENNReal.ofReal (h x) ∂μ ≤ ENNReal.ofReal b) :
    ∫⁻ x, ENNReal.ofReal (f x + h x) ∂μ ≤ ENNReal.ofReal (a + b) :=
  calc ∫⁻ x, ENNReal.ofReal (f x + h x) ∂μ
      ≤ ∫⁻ x, ENNReal.ofReal (f x) + ENNReal.ofReal (h x) ∂μ :=
        lintegral_mono fun _ => ENNReal.ofReal_add_le
    _ = ∫⁻ x, ENNReal.ofReal (f x) ∂μ + ∫⁻ x, ENNReal.ofReal (h x) ∂μ :=
        lintegral_add_right' _ hh.ennreal_ofReal
    _ ≤ ENNReal.ofReal a + ENNReal.ofReal b := add_le_add hf hh'
    _ = ENNReal.ofReal (a + b) := (ENNReal.ofReal_add ha hb).symm

/-- A bound on `∫⁻ ofReal f` scales by `c ≥ 0`. -/
private theorem lintegral_ofReal_const_mul_le {f : α → ℝ} {c a : ℝ} (hc : 0 ≤ c)
    (hf : ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≤ ENNReal.ofReal a) :
    ∫⁻ x, ENNReal.ofReal (c * f x) ∂μ ≤ ENNReal.ofReal (c * a) := by
  simp_rw [ENNReal.ofReal_mul hc]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  gcongr

/-- Young's inequality `|fh| ≤ f²/(2t) + t h²/2`, integrated. -/
private theorem lintegral_abs_mul_le {f h : α → ℝ} (hh : AEMeasurable h μ) {t a b : ℝ}
    (ht : 0 < t) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂μ ≤ ENNReal.ofReal a)
    (hh' : ∫⁻ x, ENNReal.ofReal (h x ^ 2) ∂μ ≤ ENNReal.ofReal b) :
    ∫⁻ x, ENNReal.ofReal |f x * h x| ∂μ ≤ ENNReal.ofReal ((2 * t)⁻¹ * a + t / 2 * b) := by
  have hpt : ∀ x, |f x * h x| ≤ (2 * t)⁻¹ * f x ^ 2 + t / 2 * h x ^ 2 := fun x => by
    have e : (2 * t)⁻¹ * f x ^ 2 + t / 2 * h x ^ 2 - |f x * h x| =
        (2 * t)⁻¹ * (|f x| - t * |h x|) ^ 2 := by
      rw [abs_mul, ← sq_abs (f x), ← sq_abs (h x)]
      field_simp
      ring
    have : 0 ≤ (2 * t)⁻¹ * (|f x| - t * |h x|) ^ 2 := by positivity
    linarith
  calc ∫⁻ x, ENNReal.ofReal |f x * h x| ∂μ
      ≤ ∫⁻ x, ENNReal.ofReal ((2 * t)⁻¹ * f x ^ 2 + t / 2 * h x ^ 2) ∂μ :=
        lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hpt x)
    _ ≤ _ := lintegral_ofReal_add_le ((hh.pow_const 2).const_mul _) (by positivity)
        (by positivity) (lintegral_ofReal_const_mul_le (by positivity) hf)
        (lintegral_ofReal_const_mul_le (by positivity) hh')

/-- `∫⁻ ofReal (q f) dν = ∫⁻ ofReal f d(ν.withDensity q)`, with no measurability of `f`. -/
private theorem lintegral_ofReal_mul_eq {q f : α → ℝ} (hqm : Measurable q) (hq : ∀ x, 0 ≤ q x) :
    ∫⁻ x, ENNReal.ofReal (q x * f x) ∂μ =
      ∫⁻ x, ENNReal.ofReal (f x) ∂μ.withDensity fun x => ENNReal.ofReal (q x) := by
  rw [lintegral_withDensity_eq_lintegral_mul_non_measurable _ hqm.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine lintegral_congr fun x => ?_
  rw [Pi.mul_apply, ENNReal.ofReal_mul (hq x)]

/-- Integrability and integrals against `μ.withDensity q` move to `μ`. -/
private theorem integral_withDensity_ofReal {q f : α → ℝ} (hqm : Measurable q)
    (hq : ∀ x, 0 ≤ q x) (hf : Integrable f (μ.withDensity fun x => ENNReal.ofReal (q x))) :
    Integrable (fun x => q x * f x) μ ∧
      ∫ x, f x ∂μ.withDensity (fun x => ENNReal.ofReal (q x)) = ∫ x, q x * f x ∂μ := by
  have hsmul : ∀ x, (q x).toNNReal • f x = q x * f x := fun x => by
    rw [NNReal.smul_def, Real.coe_toNNReal _ (hq x), smul_eq_mul]
  change Integrable f (μ.withDensity fun x => ((q x).toNNReal : ℝ≥0∞)) at hf
  rw [integrable_withDensity_iff_integrable_smul hqm.real_toNNReal] at hf
  refine ⟨by simpa only [hsmul] using hf, ?_⟩
  change ∫ x, f x ∂μ.withDensity (fun x => ((q x).toNNReal : ℝ≥0∞)) = _
  rw [integral_withDensity_eq_integral_smul hqm.real_toNNReal]
  simp only [hsmul]

/-- Integrating `g'M(x)g` entrywise. -/
private theorem integral_quadForm {M : α → Matrix (Fin k) (Fin k) ℝ}
    (hM : ∀ i j, Integrable (fun x => M x i j) μ) (g : E) :
    Integrable (fun x => quadForm (M x) g) μ ∧
      ∫ x, quadForm (M x) g ∂μ = quadForm (Matrix.of fun i j => ∫ x, M x i j ∂μ) g := by
  simp_rw [quadForm_eq_sum]
  refine ⟨integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    ((hM i j).const_mul _).mul_const _, ?_⟩
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    ((hM i j).const_mul _).mul_const _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => ((hM i j).const_mul _).mul_const _]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_mul_const, integral_const_mul, Matrix.of_apply]

/-- A pointwise bound `f ≤ K F` with `F ≥ 0` integrable bounds `∫⁻ ofReal f` by `K ∫ F`. -/
private theorem lintegral_ofReal_le_of_le {f F : α → ℝ} (hF : Integrable F μ) {K : ℝ}
    (hK : 0 ≤ K) (hF0 : ∀ x, 0 ≤ F x) (hf : ∀ x, f x ≤ K * F x) :
    ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≤ ENNReal.ofReal (K * ∫ x, F x ∂μ) :=
  calc ∫⁻ x, ENNReal.ofReal (f x) ∂μ
      ≤ ∫⁻ x, ENNReal.ofReal (K * F x) ∂μ :=
        lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hf x)
    _ = ENNReal.ofReal (∫ x, K * F x ∂μ) :=
        (ofReal_integral_eq_lintegral_ofReal (hF.const_mul K)
          (ae_of_all _ fun x => mul_nonneg hK (hF0 x))).symm
    _ = _ := by rw [integral_const_mul]

end Lintegral

/-! ### Pointwise bounds -/

/-- With `s = log(q/q₀)`, `√q − √q₀ = √q₀(e^{s/2} − 1)`, so `(√q − √q₀)² ≤ q₀(s²/4)e^{s⁺}`. -/
private theorem sq_sqrt_sub_sqrt_le {q₀ q : ℝ} (hq₀ : 0 < q₀) (hq : 0 < q) :
    (Real.sqrt q - Real.sqrt q₀) ^ 2 ≤
      q₀ * (Real.log (q / q₀) ^ 2 / 4 * Real.exp (max (Real.log (q / q₀)) 0)) := by
  have he : Real.exp (Real.log (q / q₀) / 2) = Real.sqrt (q / q₀) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (div_pos hq hq₀), div_eq_mul_one_div]
  have hs : Real.sqrt q - Real.sqrt q₀ =
      Real.sqrt q₀ * (Real.exp (Real.log (q / q₀) / 2) - 1) := by
    rw [he, mul_sub, mul_one, ← Real.sqrt_mul hq₀.le, show q₀ * (q / q₀) = q by field_simp]
  rw [hs, mul_pow, Real.sq_sqrt hq₀.le]
  exact mul_le_mul_of_nonneg_left (sq_exp_half_sub_one_le_max _) hq₀.le

/-- The pointwise expansion. With `u₀ = √q₀`, `Δ = √q − √q₀`, `L = log(1 − D)`, `l = ⟨g, ℓ̇⟩`,
`Q = g'ℓ̈g`, and `D = a/(a + q₀)` where `q₀ > 0`, the error of
`φ(a, q) − φ(a, q₀) ≈ q₀(Ll + (Dl² + (Q + l²)L)/2)` is at most
`|r₂ · 2u₀L| + |r₁ · (L + 2D)(Δ + A)| + ¾q₀|s|³e^{s⁺}`, where `T = l/2 + Q/4 + l²/8`,
`r₂ = Δ − Tu₀`, `A = lu₀/2`, `r₁ = Δ − A`, and `s = log(q/q₀)`. -/
private theorem abs_crossEnt_sub_le {a q₀ q D l Q : ℝ} (ha : 0 ≤ a) (hq₀ : 0 ≤ q₀)
    (hq : 0 ≤ q) (hsupp : 0 < q ↔ 0 < q₀) (hD : 0 < q₀ → D = a / (a + q₀)) :
    |crossEnt a q - crossEnt a q₀ -
        q₀ * (Real.log (1 - D) * l + (D * l ^ 2 + (Q + l ^ 2) * Real.log (1 - D)) / 2)| ≤
      |(Real.sqrt q - Real.sqrt q₀ - (1 / 2 * l + 1 / 4 * Q + 1 / 8 * l ^ 2) * Real.sqrt q₀) *
          (2 * Real.sqrt q₀ * Real.log (1 - D))| +
        |(Real.sqrt q - Real.sqrt q₀ - 1 / 2 * l * Real.sqrt q₀) *
          ((Real.log (1 - D) + 2 * D) *
            (Real.sqrt q - Real.sqrt q₀ + 1 / 2 * l * Real.sqrt q₀))| +
        3 / 4 * (q₀ * (|Real.log (q / q₀)| ^ 3 * Real.exp (max (Real.log (q / q₀)) 0))) := by
  rcases hq₀.eq_or_lt with h0 | hpos
  · subst h0
    have hq0 : q = 0 := le_antisymm (not_lt.1 fun h => lt_irrefl _ (hsupp.1 h)) hq
    subst hq0
    simp
  have hqpos : 0 < q := hsupp.2 hpos
  obtain rfl := hD hpos
  have hab : 0 < a + q₀ := by linarith
  rw [one_sub_div hab.ne', add_sub_cancel_left]
  have hT := abs_crossEnt_sqrt_taylor_le ha hpos hqpos
  have hu : Real.sqrt q₀ ^ 2 = q₀ := Real.sq_sqrt hpos.le
  have hR : 3 * |Real.log (q / q₀)| * (Real.sqrt q - Real.sqrt q₀) ^ 2 ≤
      3 / 4 * (q₀ * (|Real.log (q / q₀)| ^ 3 * Real.exp (max (Real.log (q / q₀)) 0))) := by
    calc 3 * |Real.log (q / q₀)| * (Real.sqrt q - Real.sqrt q₀) ^ 2
        ≤ 3 * |Real.log (q / q₀)| *
            (q₀ * (Real.log (q / q₀) ^ 2 / 4 * Real.exp (max (Real.log (q / q₀)) 0))) :=
          mul_le_mul_of_nonneg_left (sq_sqrt_sub_sqrt_le hpos hqpos) (by positivity)
      _ = 3 / 4 * (q₀ * (|Real.log (q / q₀)| ^ 3 * Real.exp (max (Real.log (q / q₀)) 0))) := by
          rw [← sq_abs (Real.log (q / q₀))]
          ring
  set L := Real.log (q₀ / (a + q₀))
  set D := a / (a + q₀)
  set u₀ := Real.sqrt q₀
  set Δ := Real.sqrt q - u₀
  calc |crossEnt a q - crossEnt a q₀ - q₀ * (L * l + (D * l ^ 2 + (Q + l ^ 2) * L) / 2)|
      = |(crossEnt a q - crossEnt a q₀ - 2 * u₀ * L * Δ - (L + 2 * D) * Δ ^ 2) +
          (Δ - (1 / 2 * l + 1 / 4 * Q + 1 / 8 * l ^ 2) * u₀) * (2 * u₀ * L) +
          (Δ - 1 / 2 * l * u₀) * ((L + 2 * D) * (Δ + 1 / 2 * l * u₀))| := by
        congr 1
        linear_combination (L * l + (D * l ^ 2 + (Q + l ^ 2) * L) / 2) * hu
    _ ≤ |crossEnt a q - crossEnt a q₀ - 2 * u₀ * L * Δ - (L + 2 * D) * Δ ^ 2| +
          |(Δ - (1 / 2 * l + 1 / 4 * Q + 1 / 8 * l ^ 2) * u₀) * (2 * u₀ * L)| +
          |(Δ - 1 / 2 * l * u₀) * ((L + 2 * D) * (Δ + 1 / 2 * l * u₀))| := abs_add_three _ _ _
    _ ≤ _ := by linarith

/-- The weight of the uniform-DQM remainder: with `w = (L + 2D)(Δ + A)` as in
`abs_crossEnt_sub_le`, `w² ≤ q₀(L²s²e^{s⁺} + (Ll)² + 16l²) + 16r₁²`, since `0 ≤ D ≤ 1`. -/
private theorem sq_weight_le {a q₀ q D l : ℝ} (ha : 0 ≤ a) (hq₀ : 0 ≤ q₀) (hq : 0 ≤ q)
    (hsupp : 0 < q ↔ 0 < q₀) (hD : 0 < q₀ → D = a / (a + q₀)) :
    ((Real.log (1 - D) + 2 * D) * (Real.sqrt q - Real.sqrt q₀ + 1 / 2 * l * Real.sqrt q₀)) ^ 2 ≤
      q₀ * (Real.log (1 - D) ^ 2 * Real.log (q / q₀) ^ 2 * Real.exp (max (Real.log (q / q₀)) 0) +
        (Real.log (1 - D) * l) ^ 2 + 16 * l ^ 2) +
      16 * (Real.sqrt q - Real.sqrt q₀ - 1 / 2 * l * Real.sqrt q₀) ^ 2 := by
  rcases hq₀.eq_or_lt with h0 | hpos
  · subst h0
    have hq0 : q = 0 := le_antisymm (not_lt.1 fun h => lt_irrefl _ (hsupp.1 h)) hq
    subst hq0
    simp
  have hqpos : 0 < q := hsupp.2 hpos
  have hab : 0 < a + q₀ := by linarith
  have hD0 : 0 ≤ D := (hD hpos).symm ▸ div_nonneg ha hab.le
  have hD1 : D ≤ 1 := (hD hpos).symm ▸ (div_le_one hab).2 (by linarith)
  have hΔ := sq_sqrt_sub_sqrt_le hpos hqpos
  have hu : Real.sqrt q₀ ^ 2 = q₀ := Real.sq_sqrt hpos.le
  set L := Real.log (1 - D)
  set s := Real.log (q / q₀)
  set Δ := Real.sqrt q - Real.sqrt q₀
  set A := 1 / 2 * l * Real.sqrt q₀ with hA
  have hA2 : A ^ 2 = q₀ * l ^ 2 / 4 := by rw [hA, mul_pow, hu]; ring
  have h1 : (L + 2 * D) ^ 2 ≤ 2 * L ^ 2 + 8 := by
    linear_combination sq_nonneg (L - 2 * D) + 8 * pow_le_one₀ (n := 2) hD0 hD1
  have h2 : (Δ + A) ^ 2 ≤ 2 * Δ ^ 2 + 2 * A ^ 2 := by linear_combination sq_nonneg (Δ - A)
  have h3 : (Δ + A) ^ 2 ≤ 8 * A ^ 2 + 2 * (Δ - A) ^ 2 := by
    linear_combination sq_nonneg (Δ - 3 * A)
  have hL2 : L ^ 2 * Δ ^ 2 ≤ L ^ 2 * (q₀ * (s ^ 2 / 4 * Real.exp (max s 0))) :=
    mul_le_mul_of_nonneg_left hΔ (sq_nonneg L)
  calc ((L + 2 * D) * (Δ + A)) ^ 2 = (L + 2 * D) ^ 2 * (Δ + A) ^ 2 := mul_pow _ _ _
    _ ≤ (2 * L ^ 2 + 8) * (Δ + A) ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    _ = 2 * L ^ 2 * (Δ + A) ^ 2 + 8 * (Δ + A) ^ 2 := by ring
    _ ≤ 2 * L ^ 2 * (2 * Δ ^ 2 + 2 * A ^ 2) + 8 * (8 * A ^ 2 + 2 * (Δ - A) ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_left h2 (by positivity)) (by linarith)
    _ = 4 * (L ^ 2 * Δ ^ 2) + 4 * L ^ 2 * A ^ 2 + 64 * A ^ 2 + 16 * (Δ - A) ^ 2 := by ring
    _ ≤ _ := by
        rw [hA2]
        linear_combination 4 * hL2

/-- `Hⁿe^{cH/2} ≤ (2ⁿn!/cⁿ)e^{cH}` for `H ≥ 0`, from `yⁿ/n! ≤ eʸ` at `y = cH/2`. -/
private theorem pow_mul_exp_half_le {c H : ℝ} (hc : 0 < c) (hH : 0 ≤ H) (n : ℕ) :
    H ^ n * Real.exp (c * H / 2) ≤ 2 ^ n * n.factorial / c ^ n * Real.exp (c * H) := by
  have hy : 0 ≤ c * H / 2 := by positivity
  have hf : (0 : ℝ) < n.factorial := by positivity
  have h : (c * H / 2) ^ n ≤ n.factorial * Real.exp (c * H / 2) := by
    have := Real.pow_div_factorial_le_exp _ hy n
    rwa [div_le_iff₀ hf, mul_comm (Real.exp _)] at this
  have hHn : H ^ n = 2 ^ n / c ^ n * (c * H / 2) ^ n := by
    rw [div_pow, mul_pow]
    field_simp
  calc H ^ n * Real.exp (c * H / 2)
      = 2 ^ n / c ^ n * (c * H / 2) ^ n * Real.exp (c * H / 2) := by rw [hHn]
    _ ≤ 2 ^ n / c ^ n * (n.factorial * Real.exp (c * H / 2)) * Real.exp (c * H / 2) := by
        gcongr
    _ = 2 ^ n * n.factorial / c ^ n * Real.exp (c * H / 2 + c * H / 2) := by
        rw [Real.exp_add]
        ring
    _ = _ := by rw [add_halves]

/-- `|s|ⁿe^{s⁺} ≤ tⁿ(2ⁿn!/cⁿ)e^{cH}` when `|s| ≤ tH`, `0 ≤ t ≤ c/2`, and `H ≥ 0`, since
`s⁺ ≤ |s|`. -/
private theorem abs_pow_mul_exp_le {s t c H : ℝ} (hc : 0 < c) (ht : 0 ≤ t) (htc : t ≤ c / 2)
    (hH : 0 ≤ H) (hs : |s| ≤ t * H) (n : ℕ) :
    |s| ^ n * Real.exp (max s 0) ≤
      t ^ n * (2 ^ n * n.factorial / c ^ n * Real.exp (c * H)) := by
  have h1 : |s| ^ n ≤ t ^ n * H ^ n := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hs n
  have h2 : Real.exp (max s 0) ≤ Real.exp (c * H / 2) :=
    Real.exp_le_exp.2 ((max_le (le_abs_self s) (abs_nonneg s)).trans
      (hs.trans (by linarith [mul_le_mul_of_nonneg_right htc hH])))
  calc |s| ^ n * Real.exp (max s 0) ≤ t ^ n * H ^ n * Real.exp (c * H / 2) :=
        mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
    _ = t ^ n * (H ^ n * Real.exp (c * H / 2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_mul_exp_half_le hc hH n) (by positivity)

/-- **The first-order condition from an expansion**: if
`f(θ₀ + g) − f(θ₀) = ⟪g, c⟫ + g'Ag/4 + o(‖g‖²)` and `θ₀` is a local minimizer of `f`, then
`c = 0`. -/
theorem eq_zero_of_isLocalMin_of_expansion {f : E → ℝ} {θ₀ c : E}
    {A : Matrix (Fin k) (Fin k) ℝ}
    (hf : ∀ ε > 0, ∃ η > 0, ∀ g : E, ‖g‖ < η →
      |f (θ₀ + g) - f θ₀ - ⟪g, c⟫_ℝ - quadForm A g / 4| ≤ ε * ‖g‖ ^ 2)
    (hmin : IsLocalMin f θ₀) : c = 0 := by
  by_contra hc
  have hc0 : 0 < ‖c‖ := norm_pos_iff.2 hc
  have hN : 0 < ‖c‖ ^ 2 := pow_pos hc0 2
  obtain ⟨η, hη, hexp⟩ := hf 1 one_pos
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hmin
  -- `g = −t c` with `t > 0` small: `0 ≤ f(θ₀ + g) − f(θ₀) ≤ −t‖c‖² + t²(|q|/4 + ‖c‖²)`
  set q := quadForm A c
  have ha : 0 < |q| / 4 + ‖c‖ ^ 2 := by positivity
  set t := min (min η ρ / (2 * ‖c‖)) (‖c‖ ^ 2 / (2 * (|q| / 4 + ‖c‖ ^ 2)))
  have ht : 0 < t := lt_min (by positivity) (by positivity)
  have ht1 : t * (2 * ‖c‖) ≤ min η ρ := (le_div_iff₀ (by positivity)).1 (min_le_left _ _)
  have ht2 : t * (2 * (|q| / 4 + ‖c‖ ^ 2)) ≤ ‖c‖ ^ 2 :=
    (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  have htc : 0 < t * ‖c‖ := mul_pos ht hc0
  have hg : ‖(-t) • c‖ = t * ‖c‖ := by rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos ht]
  have hgη : ‖(-t) • c‖ < η := by
    rw [hg]
    linarith [min_le_left η ρ]
  have hgρ : θ₀ + (-t) • c ∈ Metric.ball θ₀ ρ := by
    rw [mem_ball_iff_norm, add_sub_cancel_left, hg]
    linarith [min_le_right η ρ]
  have hin : ⟪(-t) • c, c⟫_ℝ = -t * ‖c‖ ^ 2 := by
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
  have hQ : quadForm A ((-t) • c) = t ^ 2 * q := by
    simp only [q, quadForm, WithLp.ofLp_smul, Matrix.mulVec_smul, dotProduct_smul,
      smul_dotProduct, smul_eq_mul]
    ring
  have h1 := (abs_le.1 (hexp _ hgη)).2
  rw [hin, hQ, hg] at h1
  have h2 := hball _ hgρ
  have h3 : t ^ 2 * q ≤ t ^ 2 * |q| := mul_le_mul_of_nonneg_left (le_abs_self q) (sq_nonneg t)
  have h4 := mul_le_mul_of_nonneg_left ht2 ht.le
  have h5 : 0 < t * ‖c‖ ^ 2 := mul_pos ht hN
  linarith

namespace Setting

variable {Ω : Type u} {𝒳 𝒵 : Type v} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
  [MeasurableSpace 𝒵] (S : Setting Ω 𝒳 𝒵 (EuclideanSpace ℝ (Fin k)))

/-- Moment conditions on `s_θ = log(p_θ/p_{θ₀})` near `θ₀`:
`P_{θ₀}|s_θ|³e^{s_θ⁺} = o(‖θ − θ₀‖²)` and `P_{θ₀}L₀²s_θ²e^{s_θ⁺} = O(‖θ − θ₀‖²)`, with
`s⁺ = max(s, 0)` and `L₀ = log(1 − D_{θ₀})`. The one-sided weight needs no moment of the
reverse likelihood ratio `e^{−s_θ}`. -/
structure LogLRMoments (θ₀ : E) (p : E → 𝒳 → ℝ) : Prop where
  cube : ∀ ε > 0, ∃ η > 0, ∀ g : E, ‖g‖ < η →
    ∫⁻ x, ENNReal.ofReal (|logLR p θ₀ (θ₀ + g) x| ^ 3 *
      Real.exp (max (logLR p θ₀ (θ₀ + g) x) 0)) ∂S.model θ₀ ≤ ENNReal.ofReal (ε * ‖g‖ ^ 2)
  mixed : ∃ C > 0, ∃ η > 0, ∀ g : E, ‖g‖ < η →
    ∫⁻ x, ENNReal.ofReal (Real.log (1 - S.oracle θ₀ x) ^ 2 * logLR p θ₀ (θ₀ + g) x ^ 2 *
      Real.exp (max (logLR p θ₀ (θ₀ + g) x) 0)) ∂S.model θ₀ ≤ ENNReal.ofReal (C * ‖g‖ ^ 2)

/-- `√p_θ` is `ν`-a.e. the square root of the density. -/
private theorem rootDens_ae_eq {ν : Measure 𝒳} [SigmaFinite ν] {θ : E} {q : 𝒳 → ℝ}
    (hqm : Measurable q) (hq : ∀ x, 0 ≤ q x)
    (hPθ : S.model θ = ν.withDensity fun x => ENNReal.ofReal (q x)) :
    S.rootDens ν θ =ᵐ[ν] fun x => Real.sqrt (q x) := by
  have h := Measure.rnDeriv_withDensity ν hqm.ennreal_ofReal
  rw [← hPθ] at h
  filter_upwards [h] with x hx
  rw [rootDens, hx, ENNReal.toReal_ofReal (hq x)]

/-- Where `p_θ > 0`, `D_θ = p₀/(p₀ + p_θ)`, `ν`-a.e. -/
private theorem oracle_ae_eq_of_pos {ν : Measure 𝒳} [SigmaFinite ν] {p₀ q : 𝒳 → ℝ}
    (hp₀m : Measurable p₀) (hp₀ : ∀ x, 0 ≤ p₀ x)
    (hP₀ : S.P₀ = ν.withDensity fun x => ENNReal.ofReal (p₀ x)) {θ : E} (hqm : Measurable q)
    (hq : ∀ x, 0 ≤ q x) (hPθ : S.model θ = ν.withDensity fun x => ENNReal.ofReal (q x)) :
    ∀ᵐ x ∂ν, 0 < q x → S.oracle θ x = p₀ x / (p₀ x + q x) := by
  have h : ∀ᵐ x ∂S.model θ, S.oracle θ x = p₀ x / (p₀ x + q x) :=
    (Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)).ae_le
      (S.oracle_ae_eq_div hp₀m hp₀ hP₀ hqm hq hPθ)
  rw [hPθ, ae_withDensity_iff hqm.ennreal_ofReal] at h
  filter_upwards [h] with x hx hx0
  exact hx (ENNReal.ofReal_pos.2 hx0).ne'

/-- `g'(Ĩ's integrand at x)g = D⟨g, ℓ̇⟩² + (g'ℓ̈g + ⟨g, ℓ̇⟩²)L₀`. -/
private theorem quadForm_adversarialInfoIntegrand (θ₀ : E) (ℓ : 𝒳 → E)
    (ℓ₂ : 𝒳 → Matrix (Fin k) (Fin k) ℝ) (x : 𝒳) (g : E) :
    quadForm (Matrix.of fun i j => S.adversarialInfoIntegrand θ₀ ℓ ℓ₂ i j x) g =
      S.oracle θ₀ x * ⟪g, ℓ x⟫_ℝ ^ 2 +
        (quadForm (ℓ₂ x) g + ⟪g, ℓ x⟫_ℝ ^ 2) * Real.log (1 - S.oracle θ₀ x) := by
  have hl : ⟪g, ℓ x⟫_ℝ ^ 2 =
      ∑ i, ∑ j, g.ofLp i * ((ℓ x).ofLp i * (ℓ x).ofLp j) * g.ofLp j := by
    rw [inner_eq_dotProduct, dotProduct, sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hl, quadForm_eq_sum, quadForm_eq_sum]
  simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, Matrix.of_apply,
    adversarialInfoIntegrand]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- The main term `m = ⟨g, L₀ℓ̇⟩ + ½ g'(Ĩ's integrand)g` is `P_{θ₀}`-integrable, with
`P_{θ₀}m = ⟪g, P_{θ₀}L₀ℓ̇⟫ + g'Ĩg/4`. -/
private theorem integral_mainTerm {θ₀ : E} {ℓ : 𝒳 → E} {ℓ₂ : 𝒳 → Matrix (Fin k) (Fin k) ℝ}
    (htilde : ∀ i j, Integrable (S.adversarialInfoIntegrand θ₀ ℓ ℓ₂ i j) (S.model θ₀))
    (hLℓ : MemLp (fun x => Real.log (1 - S.oracle θ₀ x) • ℓ x) 2 (S.model θ₀)) (g : E) :
    Integrable (fun x => ⟪g, Real.log (1 - S.oracle θ₀ x) • ℓ x⟫_ℝ +
      quadForm (Matrix.of fun i j => S.adversarialInfoIntegrand θ₀ ℓ ℓ₂ i j x) g / 2) (S.model θ₀) ∧
    ∫ x, (⟪g, Real.log (1 - S.oracle θ₀ x) • ℓ x⟫_ℝ +
      quadForm (Matrix.of fun i j => S.adversarialInfoIntegrand θ₀ ℓ ℓ₂ i j x) g / 2) ∂S.model θ₀ =
      ⟪g, ∫ x, Real.log (1 - S.oracle θ₀ x) • ℓ x ∂S.model θ₀⟫_ℝ +
        quadForm (S.adversarialInfo θ₀ ℓ ℓ₂) g / 4 := by
  have h1 := hLℓ.integrable one_le_two
  obtain ⟨hQ, hQe⟩ := integral_quadForm (μ := S.model θ₀)
    (M := fun x => Matrix.of fun i j => S.adversarialInfoIntegrand θ₀ ℓ ℓ₂ i j x) htilde g
  simp only [Matrix.of_apply] at hQe
  -- The two integrability facts carry explicit types: `integral_add` applied to the untyped
  -- terms `h1.const_inner g` and `hQ.div_const 2` times out in `whnf`.
  have hA : Integrable (fun x => ⟪g, Real.log (1 - S.oracle θ₀ x) • ℓ x⟫_ℝ) (S.model θ₀) :=
    h1.const_inner g
  have hB : Integrable (fun x =>
      quadForm (Matrix.of fun i j => S.adversarialInfoIntegrand θ₀ ℓ ℓ₂ i j x) g / 2)
      (S.model θ₀) :=
    hQ.div_const 2
  refine ⟨hA.add hB, ?_⟩
  rw [integral_add hA hB, integral_inner h1, integral_div, hQe]
  have hI : S.adversarialInfo θ₀ ℓ ℓ₂ =
      (2 : ℝ) • Matrix.of fun i j => ∫ x, S.adversarialInfoIntegrand θ₀ ℓ ℓ₂ i j x ∂S.model θ₀ := by
    ext i j
    simp [adversarialInfo]
  rw [hI]
  simp only [quadForm, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  ring

/-- **The population expansion from Assumption 5, with its linear term**:
`M(θ₀ + g) − M(θ₀) = ⟪g, P_{θ₀}L₀ℓ̇⟫ + g'Ĩg/4 + o(‖g‖²)`, `L₀ = log(1 − D_{θ₀})`. The densities
and the support condition are those of `popExpansion_of_smooth`; no derivative in `θ` is
assumed. -/
theorem oracleCrit_expansion_of_dqm {ν : Measure 𝒳} {θ₀ : E} {ℓ : 𝒳 → E}
    {ℓ₂ : 𝒳 → Matrix (Fin k) (Fin k) ℝ} (hA5 : S.LocalRegularity ν θ₀ ℓ ℓ₂)
    {p₀ : 𝒳 → ℝ} (hp₀m : Measurable p₀) (hp₀ : ∀ x, 0 ≤ p₀ x)
    (hP₀ : S.P₀ = ν.withDensity fun x => ENNReal.ofReal (p₀ x))
    {δ : ℝ} (hδ : 0 < δ) {p : E → 𝒳 → ℝ}
    (hpm : ∀ θ ∈ Metric.ball θ₀ δ, Measurable (p θ))
    (hnn : ∀ θ ∈ Metric.ball θ₀ δ, ∀ x, 0 ≤ p θ x)
    (hsupp : ∀ θ ∈ Metric.ball θ₀ δ, ∀ x, 0 < p θ x ↔ 0 < p θ₀ x)
    (hmodel : ∀ θ ∈ Metric.ball θ₀ δ, S.model θ = ν.withDensity fun x => ENNReal.ofReal (p θ x))
    (hL : MemLp (fun x => Real.log (1 - S.oracle θ₀ x)) 2 (S.model θ₀))
    (hLℓ : MemLp (fun x => Real.log (1 - S.oracle θ₀ x) • ℓ x) 2 (S.model θ₀))
    (hmom : S.LogLRMoments θ₀ p) :
    ∀ ε > 0, ∃ η > 0, ∀ g : E, ‖g‖ < η →
      |S.oracleCrit (θ₀ + g) - S.oracleCrit θ₀ -
        ⟪g, ∫ x, Real.log (1 - S.oracle θ₀ x) • ℓ x ∂S.model θ₀⟫_ℝ -
        quadForm (S.adversarialInfo θ₀ ℓ ℓ₂) g / 4| ≤ ε * ‖g‖ ^ 2 := by
  have := hA5.sigmaFinite
  intro ε hε
  have h0 : θ₀ ∈ Metric.ball θ₀ δ := Metric.mem_ball_self hδ
  have hℓm := hA5.measurable_score
  have hq₀m := hpm θ₀ h0
  have hq₀ := hnn θ₀ h0
  have hDm : Measurable (S.oracle θ₀) := measurable_oracleDisc
  have hLm : Measurable fun x => Real.log (1 - S.oracle θ₀ x) :=
    (measurable_const.sub hDm).log
  -- the constants: `K₁ = P_{θ₀}L₀²`, `K₂ = P_{θ₀}‖L₀ℓ̇‖²`, `K₃ = P_{θ₀}‖ℓ̇‖²`
  set K₁ := ∫ x, Real.log (1 - S.oracle θ₀ x) ^ 2 ∂S.model θ₀
  set K₂ := ∫ x, ‖Real.log (1 - S.oracle θ₀ x) • ℓ x‖ ^ 2 ∂S.model θ₀
  set K₃ := ∫ x, ‖ℓ x‖ ^ 2 ∂S.model θ₀
  have hK₁ : 0 ≤ K₁ := integral_nonneg fun x => sq_nonneg _
  have hK₂ : 0 ≤ K₂ := integral_nonneg fun x => sq_nonneg _
  have hK₃ : 0 ≤ K₃ := integral_nonneg fun x => sq_nonneg _
  have hK₁' : ∫⁻ x, ENNReal.ofReal (Real.log (1 - S.oracle θ₀ x) ^ 2) ∂S.model θ₀ ≤
      ENNReal.ofReal K₁ :=
    (ofReal_integral_eq_lintegral_ofReal hL.integrable_sq
      (ae_of_all _ fun x => sq_nonneg _)).ge
  have hK₂' : ∫⁻ x, ENNReal.ofReal (‖Real.log (1 - S.oracle θ₀ x) • ℓ x‖ ^ 2) ∂S.model θ₀ ≤
      ENNReal.ofReal K₂ :=
    (ofReal_integral_eq_lintegral_ofReal
      ((memLp_two_iff_integrable_sq_norm hLℓ.aestronglyMeasurable).1 hLℓ)
      (ae_of_all _ fun x => sq_nonneg _)).ge
  have hK₃' : ∫⁻ x, ENNReal.ofReal (‖ℓ x‖ ^ 2) ∂S.model θ₀ ≤ ENNReal.ofReal K₃ :=
    (ofReal_integral_eq_lintegral_ofReal
      ((memLp_two_iff_integrable_sq_norm hA5.memLp_score.aestronglyMeasurable).1
        hA5.memLp_score) (ae_of_all _ fun x => sq_nonneg _)).ge
  obtain ⟨Cm, hCm, ηm, hηm, hmix⟩ := hmom.mixed
  set B := Cm + K₂ + 16 * K₃ + 16
  have hB : 0 ≤ B := by show 0 ≤ Cm + K₂ + 16 * K₃ + 16; linarith
  set τ₁ := ε / (12 * (K₁ + 1)) with hτ₁def
  set τ₂ := ε / (3 * (B + 1)) with hτ₂def
  have hτ₁ : 0 < τ₁ := by positivity
  have hτ₂ : 0 < τ₂ := by positivity
  set ε₁ := min 1 (τ₂ * (ε / 3))
  have hε₁ : 0 < ε₁ := lt_min one_pos (by positivity)
  obtain ⟨δ₁, hδ₁, hun⟩ := hA5.uniformDQM ε₁ hε₁
  obtain ⟨δ₂, hδ₂, htw⟩ := hA5.twiceDQM (τ₁ * (ε / 3)) (by positivity)
  obtain ⟨δ₃, hδ₃, hcube⟩ := hmom.cube (ε / 3) (by positivity)
  refine ⟨min (min δ ηm) (min δ₁ (min δ₂ δ₃)), by positivity, fun g hg => ?_⟩
  have hgδ : ‖g‖ < δ := hg.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hgm : ‖g‖ < ηm := hg.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hg1 : ‖g‖ < δ₁ := hg.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hg2 : ‖g‖ < δ₂ :=
    hg.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hg3 : ‖g‖ < δ₃ :=
    hg.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  rcases eq_or_ne g 0 with rfl | hg0
  · simp [quadForm]
  have hN : 0 < ‖g‖ ^ 2 := pow_pos (norm_pos_iff.2 hg0) 2
  have hθ : θ₀ + g ∈ Metric.ball θ₀ δ := by
    rwa [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
  have hqm := hpm _ hθ
  have hq := hnn _ hθ
  -- `M(θ₀ + g) − M(θ₀) − ⟪g, P_{θ₀}L₀ℓ̇⟫ − g'Ĩg/4 = ν(φ(p₀, p_θ) − φ(p₀, p_{θ₀}) − p_{θ₀}m)`
  obtain ⟨hI1, hM1⟩ := S.oracleCrit_eq_integral hp₀m hp₀ hP₀ hqm hq (hmodel _ hθ)
  obtain ⟨hI0, hM0⟩ := S.oracleCrit_eq_integral hp₀m hp₀ hP₀ hq₀m hq₀ (hmodel _ h0)
  obtain ⟨hmI, hmE⟩ := S.integral_mainTerm hA5.integrable_adversarialInfoIntegrand hLℓ g
  rw [hmodel θ₀ h0] at hmI
  obtain ⟨hqmI, hqmE⟩ := integral_withDensity_ofReal hq₀m hq₀ hmI
  rw [← hmodel θ₀ h0, hmE] at hqmE
  have hI10 : Integrable
      (fun x => crossEnt (p₀ x) (p (θ₀ + g) x) - crossEnt (p₀ x) (p θ₀ x)) ν := hI1.sub hI0
  rw [sub_sub (S.oracleCrit (θ₀ + g) - S.oracleCrit θ₀), hqmE, hM1, hM0,
    ← integral_sub hI1 hI0, ← integral_sub hI10 hqmI, ← Real.norm_eq_abs]
  refine (norm_integral_le_lintegral_norm _).trans
    (ENNReal.toReal_le_of_le_ofReal (by positivity) ?_)
  -- the a.e. identities on `ν`
  have hr1 := S.rootDens_ae_eq hqm hq (hmodel _ hθ)
  have hr0 := S.rootDens_ae_eq hq₀m hq₀ (hmodel _ h0)
  have hD := S.oracle_ae_eq_of_pos hp₀m hp₀ hP₀ hq₀m hq₀ (hmodel _ h0)
  -- the remainders `r₂`, `r₁` and their weights
  have hlm : Measurable fun x => ⟪g, ℓ x⟫_ℝ := (StronglyMeasurable.inner (f := fun _ => g)
    stronglyMeasurable_const hℓm.stronglyMeasurable).measurable
  set r₂ : 𝒳 → ℝ := fun x => Real.sqrt (p (θ₀ + g) x) - Real.sqrt (p θ₀ x) -
    (1 / 2 * ⟪g, ℓ x⟫_ℝ + 1 / 4 * quadForm (ℓ₂ x) g + 1 / 8 * ⟪g, ℓ x⟫_ℝ ^ 2) *
      Real.sqrt (p θ₀ x) with hr₂
  set w₂ : 𝒳 → ℝ := fun x => 2 * Real.sqrt (p θ₀ x) * Real.log (1 - S.oracle θ₀ x) with hw₂
  set r₁ : 𝒳 → ℝ := fun x => Real.sqrt (p (θ₀ + g) x) - Real.sqrt (p θ₀ x) -
    1 / 2 * ⟪g, ℓ x⟫_ℝ * Real.sqrt (p θ₀ x) with hr₁
  set w₁ : 𝒳 → ℝ := fun x => (Real.log (1 - S.oracle θ₀ x) + 2 * S.oracle θ₀ x) *
    (Real.sqrt (p (θ₀ + g) x) - Real.sqrt (p θ₀ x) + 1 / 2 * ⟪g, ℓ x⟫_ℝ * Real.sqrt (p θ₀ x))
    with hw₁
  set c : 𝒳 → ℝ := fun x =>
    |logLR p θ₀ (θ₀ + g) x| ^ 3 * Real.exp (max (logLR p θ₀ (θ₀ + g) x) 0) with hc
  have hsm : Measurable (logLR p θ₀ (θ₀ + g)) := (hqm.div hq₀m).log
  have hr₁m : Measurable r₁ :=
    (hqm.sqrt.sub hq₀m.sqrt).sub ((hlm.const_mul _).mul hq₀m.sqrt)
  have hw₁m : Measurable w₁ := (hLm.add (hDm.const_mul 2)).mul
    ((hqm.sqrt.sub hq₀m.sqrt).add ((hlm.const_mul _).mul hq₀m.sqrt))
  have hw₂m : Measurable w₂ := (measurable_const.mul hq₀m.sqrt).mul hLm
  have hsa : Measurable fun x => |logLR p θ₀ (θ₀ + g) x| := continuous_abs.measurable.comp hsm
  have hcm : Measurable c := (hsa.pow_const 3).mul (hsm.max measurable_const).exp
  -- the linear remainder, by twice DQM and Young's inequality against `P_{θ₀}L₀²`
  have hb₂ : ∫⁻ x, ENNReal.ofReal |r₂ x * w₂ x| ∂ν ≤ ENNReal.ofReal
      ((2 * (τ₁ * ‖g‖ ^ 2))⁻¹ * (τ₁ * (ε / 3) * ‖g‖ ^ 4) + τ₁ * ‖g‖ ^ 2 / 2 * (4 * K₁)) := by
    refine lintegral_abs_mul_le hw₂m.aemeasurable (mul_pos hτ₁ hN)
      (mul_nonneg (mul_nonneg hτ₁.le (div_nonneg hε.le zero_le_three))
        (pow_nonneg (norm_nonneg g) 4)) (mul_nonneg zero_le_four hK₁) ?_ ?_
    · calc ∫⁻ x, ENNReal.ofReal (r₂ x ^ 2) ∂ν
          = ∫⁻ x, ENNReal.ofReal ((S.rootDens ν (θ₀ + g) x - S.rootDens ν θ₀ x -
              ((1 / 2) * ⟪g, ℓ x⟫_ℝ + (1 / 4) * quadForm (ℓ₂ x) g +
                (1 / 8) * ⟪g, ℓ x⟫_ℝ ^ 2) * S.rootDens ν θ₀ x) ^ 2) ∂ν := by
            refine lintegral_congr_ae ?_
            filter_upwards [hr1, hr0] with x h1 h2
            rw [h1, h2]
        _ ≤ _ := htw g hg2
    · calc ∫⁻ x, ENNReal.ofReal (w₂ x ^ 2) ∂ν
          = ∫⁻ x, ENNReal.ofReal (p θ₀ x * (4 * Real.log (1 - S.oracle θ₀ x) ^ 2)) ∂ν := by
            refine lintegral_congr fun x => ?_
            rw [hw₂, mul_pow, mul_pow, Real.sq_sqrt (hq₀ x)]
            ring_nf
        _ = ∫⁻ x, ENNReal.ofReal (4 * Real.log (1 - S.oracle θ₀ x) ^ 2) ∂S.model θ₀ := by
            rw [lintegral_ofReal_mul_eq hq₀m hq₀, hmodel θ₀ h0]
        _ ≤ _ := lintegral_ofReal_const_mul_le (by norm_num) hK₁'
  -- the quadratic remainder, by uniform DQM and Young's inequality against `hmom.mixed`,
  -- `L₀ℓ̇ ∈ L²`, and `ℓ̇ ∈ L²`
  have hr₁b : ∫⁻ x, ENNReal.ofReal (r₁ x ^ 2) ∂ν ≤ ENNReal.ofReal (ε₁ * ‖g‖ ^ 2) := by
    have h := hun g 0 hg1 (by simpa using hδ₁)
    simp only [sub_zero, add_zero] at h
    calc ∫⁻ x, ENNReal.ofReal (r₁ x ^ 2) ∂ν
        = ∫⁻ x, ENNReal.ofReal ((S.rootDens ν (θ₀ + g) x - S.rootDens ν θ₀ x -
            1 / 2 * ⟪g, ℓ x⟫_ℝ * S.rootDens ν θ₀ x) ^ 2) ∂ν := by
          refine lintegral_congr_ae ?_
          filter_upwards [hr1, hr0] with x h1 h2
          rw [h1, h2]
      _ ≤ _ := h
  have hb₁ : ∫⁻ x, ENNReal.ofReal |r₁ x * w₁ x| ∂ν ≤ ENNReal.ofReal
      ((2 * τ₂)⁻¹ * (ε₁ * ‖g‖ ^ 2) + τ₂ / 2 * (B * ‖g‖ ^ 2)) := by
    refine lintegral_abs_mul_le hw₁m.aemeasurable hτ₂ (mul_nonneg hε₁.le hN.le)
      (mul_nonneg hB hN.le) hr₁b ?_
    calc ∫⁻ x, ENNReal.ofReal (w₁ x ^ 2) ∂ν
        ≤ ∫⁻ x, ENNReal.ofReal (p θ₀ x * (Real.log (1 - S.oracle θ₀ x) ^ 2 *
            logLR p θ₀ (θ₀ + g) x ^ 2 * Real.exp (max (logLR p θ₀ (θ₀ + g) x) 0) +
            ‖g‖ ^ 2 * ‖Real.log (1 - S.oracle θ₀ x) • ℓ x‖ ^ 2 + 16 * ‖g‖ ^ 2 * ‖ℓ x‖ ^ 2) +
            16 * r₁ x ^ 2) ∂ν := by
          refine lintegral_mono_ae ?_
          filter_upwards [hD] with x hx
          refine ENNReal.ofReal_le_ofReal
            ((sq_weight_le (hp₀ x) (hq₀ x) (hq x) (hsupp _ hθ x) hx).trans ?_)
          have h1 : (Real.log (1 - S.oracle θ₀ x) * ⟪g, ℓ x⟫_ℝ) ^ 2 ≤
              ‖g‖ ^ 2 * ‖Real.log (1 - S.oracle θ₀ x) • ℓ x‖ ^ 2 := by
            rw [← real_inner_smul_right]
            exact inner_sq_le_norm_sq_mul_norm_sq _ _
          have h1' := mul_le_mul_of_nonneg_left h1 (hq₀ x)
          have h2' := mul_le_mul_of_nonneg_left (inner_sq_le_norm_sq_mul_norm_sq g (ℓ x)) (hq₀ x)
          simp only [hr₁, logLR]
          linarith
      _ ≤ ENNReal.ofReal ((Cm * ‖g‖ ^ 2 + ‖g‖ ^ 2 * K₂ + 16 * ‖g‖ ^ 2 * K₃) +
            16 * (ε₁ * ‖g‖ ^ 2)) := by
          have h16 : (0 : ℝ) ≤ 16 := by norm_num
          have hn1 := mul_nonneg hCm.le hN.le
          have hn2 := mul_nonneg hN.le hK₂
          have hn3 := mul_nonneg (mul_nonneg h16 hN.le) hK₃
          refine lintegral_ofReal_add_le ((hr₁m.pow_const 2).const_mul 16).aemeasurable
            (add_nonneg (add_nonneg hn1 hn2) hn3) (mul_nonneg h16 (mul_nonneg hε₁.le hN.le)) ?_
            (lintegral_ofReal_const_mul_le h16 hr₁b)
          rw [lintegral_ofReal_mul_eq hq₀m hq₀, ← hmodel θ₀ h0]
          refine lintegral_ofReal_add_le (by fun_prop) (add_nonneg hn1 hn2) hn3
            (lintegral_ofReal_add_le (by fun_prop) hn1 hn2 (hmix g hgm)
              (lintegral_ofReal_const_mul_le hN.le hK₂'))
            (lintegral_ofReal_const_mul_le (mul_nonneg h16 hN.le) hK₃')
      _ ≤ ENNReal.ofReal (B * ‖g‖ ^ 2) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have := mul_le_mul_of_nonneg_right (min_le_left 1 (τ₂ * (ε / 3))) hN.le
          linarith
  -- the cubic remainder, by `hmom.cube`
  have hb₃ : ∫⁻ x, ENNReal.ofReal (3 / 4 * (p θ₀ x * c x)) ∂ν ≤
      ENNReal.ofReal (3 / 4 * (ε / 3 * ‖g‖ ^ 2)) := by
    refine lintegral_ofReal_const_mul_le (by norm_num) ?_
    rw [lintegral_ofReal_mul_eq hq₀m hq₀, ← hmodel θ₀ h0]
    exact hcube g hg3
  -- the constants add up to at most `ε`
  have harith : (2 * (τ₁ * ‖g‖ ^ 2))⁻¹ * (τ₁ * (ε / 3) * ‖g‖ ^ 4) +
      τ₁ * ‖g‖ ^ 2 / 2 * (4 * K₁) + ((2 * τ₂)⁻¹ * (ε₁ * ‖g‖ ^ 2) + τ₂ / 2 * (B * ‖g‖ ^ 2)) +
      3 / 4 * (ε / 3 * ‖g‖ ^ 2) ≤ ε * ‖g‖ ^ 2 := by
    have e1 : (2 * (τ₁ * ‖g‖ ^ 2))⁻¹ * (τ₁ * (ε / 3) * ‖g‖ ^ 4) = ε / 6 * ‖g‖ ^ 2 := by
      field_simp
      ring
    have e2 : τ₁ * (12 * (K₁ + 1)) = ε := div_mul_cancel₀ _ (by linarith)
    have e3 : τ₂ * (3 * (B + 1)) = ε := div_mul_cancel₀ _ (by linarith)
    have h4 : (2 * τ₂)⁻¹ * (ε₁ * ‖g‖ ^ 2) ≤ ε / 6 * ‖g‖ ^ 2 :=
      calc (2 * τ₂)⁻¹ * (ε₁ * ‖g‖ ^ 2) ≤ (2 * τ₂)⁻¹ * (τ₂ * (ε / 3) * ‖g‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (min_le_right _ _) hN.le)
              (inv_nonneg.2 (mul_nonneg zero_le_two hτ₂.le))
        _ = ε / 6 * ‖g‖ ^ 2 := by
            field_simp
            ring
    have h5 : τ₁ * K₁ * 12 ≤ ε := by linarith
    have h6 : τ₂ * B * 3 ≤ ε := by linarith
    have h5' := mul_le_mul_of_nonneg_right h5 hN.le
    have h6' := mul_le_mul_of_nonneg_right h6 hN.le
    have h7 := mul_pos hε hN
    rw [e1]
    linarith
  -- the nonnegativity side goals, by explicit terms (`positivity` here is slow)
  have hb₂0 : 0 ≤ (2 * (τ₁ * ‖g‖ ^ 2))⁻¹ * (τ₁ * (ε / 3) * ‖g‖ ^ 4) +
      τ₁ * ‖g‖ ^ 2 / 2 * (4 * K₁) :=
    add_nonneg (mul_nonneg (inv_nonneg.2 (mul_nonneg zero_le_two (mul_nonneg hτ₁.le hN.le)))
        (mul_nonneg (mul_nonneg hτ₁.le (div_nonneg hε.le zero_le_three))
          (pow_nonneg (norm_nonneg g) 4)))
      (mul_nonneg (div_nonneg (mul_nonneg hτ₁.le hN.le) zero_le_two)
        (mul_nonneg zero_le_four hK₁))
  have hb₁0 : 0 ≤ (2 * τ₂)⁻¹ * (ε₁ * ‖g‖ ^ 2) + τ₂ / 2 * (B * ‖g‖ ^ 2) :=
    add_nonneg (mul_nonneg (inv_nonneg.2 (mul_nonneg zero_le_two hτ₂.le))
        (mul_nonneg hε₁.le hN.le))
      (mul_nonneg (div_nonneg hτ₂.le zero_le_two) (mul_nonneg hB hN.le))
  have hb₃0 : 0 ≤ 3 / 4 * (ε / 3 * ‖g‖ ^ 2) := by have := mul_pos hε hN; linarith
  calc ∫⁻ x, ENNReal.ofReal ‖crossEnt (p₀ x) (p (θ₀ + g) x) - crossEnt (p₀ x) (p θ₀ x) -
        p θ₀ x * (⟪g, Real.log (1 - S.oracle θ₀ x) • ℓ x⟫_ℝ +
          quadForm (Matrix.of fun i j => S.adversarialInfoIntegrand θ₀ ℓ ℓ₂ i j x) g / 2)‖ ∂ν
      ≤ ∫⁻ x, ENNReal.ofReal (|r₂ x * w₂ x| + |r₁ x * w₁ x| + 3 / 4 * (p θ₀ x * c x)) ∂ν := by
        refine lintegral_mono_ae ?_
        filter_upwards [hD] with x hx
        refine ENNReal.ofReal_le_ofReal ?_
        simp only [Real.norm_eq_abs, real_inner_smul_right, S.quadForm_adversarialInfoIntegrand]
        exact abs_crossEnt_sub_le (hp₀ x) (hq₀ x) (hq x) (hsupp _ hθ x) hx
    _ ≤ _ := lintegral_ofReal_add_le (by fun_prop) (add_nonneg hb₂0 hb₁0) hb₃0
        (lintegral_ofReal_add_le (by fun_prop) hb₂0 hb₁0 hb₂ hb₁) hb₃
    _ ≤ ENNReal.ofReal (ε * ‖g‖ ^ 2) := ENNReal.ofReal_le_ofReal harith

/-- **The population expansion from Assumption 5**: under the hypotheses of
`oracleCrit_expansion_of_dqm` and local minimality of `M(θ) = M_θ(D_θ)` at `θ₀`,
`M(θ₀ + g) − M(θ₀) = g'Ĩg/4 + o(‖g‖²)` (`PopExpansion`). The linear term `⟪g, P_{θ₀}L₀ℓ̇⟫` vanishes
by local minimality (`eq_zero_of_isLocalMin_of_expansion`); no first-order condition is assumed. -/
theorem popExpansion_of_dqm {ν : Measure 𝒳} {θ₀ : E} {ℓ : 𝒳 → E}
    {ℓ₂ : 𝒳 → Matrix (Fin k) (Fin k) ℝ} (hA5 : S.LocalRegularity ν θ₀ ℓ ℓ₂)
    {p₀ : 𝒳 → ℝ} (hp₀m : Measurable p₀) (hp₀ : ∀ x, 0 ≤ p₀ x)
    (hP₀ : S.P₀ = ν.withDensity fun x => ENNReal.ofReal (p₀ x))
    {δ : ℝ} (hδ : 0 < δ) {p : E → 𝒳 → ℝ}
    (hpm : ∀ θ ∈ Metric.ball θ₀ δ, Measurable (p θ))
    (hnn : ∀ θ ∈ Metric.ball θ₀ δ, ∀ x, 0 ≤ p θ x)
    (hsupp : ∀ θ ∈ Metric.ball θ₀ δ, ∀ x, 0 < p θ x ↔ 0 < p θ₀ x)
    (hmodel : ∀ θ ∈ Metric.ball θ₀ δ, S.model θ = ν.withDensity fun x => ENNReal.ofReal (p θ x))
    (hL : MemLp (fun x => Real.log (1 - S.oracle θ₀ x)) 2 (S.model θ₀))
    (hLℓ : MemLp (fun x => Real.log (1 - S.oracle θ₀ x) • ℓ x) 2 (S.model θ₀))
    (hmom : S.LogLRMoments θ₀ p) (hmin : IsLocalMin S.oracleCrit θ₀) :
    S.PopExpansion θ₀ (S.adversarialInfo θ₀ ℓ ℓ₂) := by
  have hexp := S.oracleCrit_expansion_of_dqm hA5 hp₀m hp₀ hP₀ hδ hpm hnn hsupp hmodel hL hLℓ hmom
  rw [eq_zero_of_isLocalMin_of_expansion hexp hmin] at hexp
  intro ε hε
  obtain ⟨η, hη, h⟩ := hexp ε hε
  exact ⟨η, hη, fun g hg => by simpa only [inner_zero_right, sub_zero] using h g hg⟩

/-- **Theorem 3** (PDF p. 31) with the population expansion derived from Assumption 5, the
log-likelihood-ratio moments, and local minimality (`popExpansion_of_dqm`):
`normality_of_popExpansion` with `hpop` replaced. No derivative of `p_θ` in `θ` is assumed.
Only the population part is primitive; `hX`, `hZ`, `hA3`, and `hrate` stay high level. -/
theorem normality_of_dqm {κ : ℝ}
    (hm : GrowingSynthetic S.m κ) (θ₀ : E) {D : E → 𝒳 → ℝ} (hDm : ∀ θ, Measurable (D θ))
    (hD : ∀ θ x, D θ x ∈ Set.Icc 0 1) (hDae : ∀ θ, D θ =ᵐ[S.P₀ + S.model θ] S.oracle θ)
    {ν : Measure 𝒳} {ℓ : 𝒳 → E} {ℓ₂ : 𝒳 → Matrix (Fin k) (Fin k) ℝ}
    (hA5 : S.LocalRegularity ν θ₀ ℓ ℓ₂) {τ : 𝒵 → E} (hτm : Measurable τ) (hτ : MemLp τ 2 S.Pz)
    (hτ0 : ∫ z, τ z ∂S.Pz = 0)
    {p₀ : 𝒳 → ℝ} (hp₀m : Measurable p₀) (hp₀ : ∀ x, 0 ≤ p₀ x)
    (hP₀ : S.P₀ = ν.withDensity fun x => ENNReal.ofReal (p₀ x))
    {δ : ℝ} (hδ : 0 < δ) {p : E → 𝒳 → ℝ}
    (hpm : ∀ θ ∈ Metric.ball θ₀ δ, Measurable (p θ))
    (hnn : ∀ θ ∈ Metric.ball θ₀ δ, ∀ x, 0 ≤ p θ x)
    (hsupp : ∀ θ ∈ Metric.ball θ₀ δ, ∀ x, 0 < p θ x ↔ 0 < p θ₀ x)
    (hmodel : ∀ θ ∈ Metric.ball θ₀ δ, S.model θ = ν.withDensity fun x => ENNReal.ofReal (p θ x))
    (hL : MemLp (fun x => Real.log (1 - S.oracle θ₀ x)) 2 (S.model θ₀))
    (hLℓ : MemLp (fun x => Real.log (1 - S.oracle θ₀ x) • ℓ x) 2 (S.model θ₀))
    (hmom : S.LogLRMoments θ₀ p)
    (hmin : IsLocalMin S.oracleCrit θ₀)
    (hX : S.UniformNegligible (S.remX D θ₀ ℓ)) (hZ : S.UniformNegligible (S.remZ D θ₀ ℓ τ))
    {Dhat : ℕ → Ω → E → 𝒳 → ℝ} (hDhat : ∀ n ω θ, IsDisc (Dhat n ω θ))
    {θhat : ℕ → Ω → E} (hA3 : S.NearMinOrth θ₀ D Dhat θhat)
    (hrate : BoundedOuterProb (fun _ => S.μ) fun n ω =>
      Real.sqrt n * ‖θhat n ω - θ₀‖) :
    DistTendstoOuterProb (fun _ => S.μ) (fun (n : ℕ) ω => Real.sqrt n • (θhat n ω - θ₀))
        (fun n ω => matVec (2 • (S.adversarialInfo θ₀ ℓ ℓ₂)⁻¹) (S.linTerm D θ₀ ℓ τ n ω)) atTop ∧
      WeakConv (fun _ => S.μ) (fun (n : ℕ) ω => Real.sqrt n • (θhat n ω - θ₀)) atTop
        (ProbabilityTheory.multivariateGaussian 0 ((S.adversarialInfo θ₀ ℓ ℓ₂)⁻¹ *
          (4 • S.linVar D θ₀ ℓ τ κ) * (S.adversarialInfo θ₀ ℓ ℓ₂)⁻¹)) := by
  exact S.normality_of_popExpansion hm θ₀ hDm hD hDae hA5 hτm hτ hτ0
    (S.popExpansion_of_dqm hA5 hp₀m hp₀ hP₀ hδ hpm hnn hsupp hmodel hL hLℓ hmom hmin) hX hZ
    hDhat hA3 hrate

/-- **A Lipschitz sufficient condition for `LogLRMoments`**: if `|s_θ| ≤ ‖θ − θ₀‖H` near `θ₀`
for some `H ≥ 0` with `P_{θ₀}(1 + L₀²)e^{cH} < ∞`, `c > 0`, then `LogLRMoments` holds. For
`‖g‖ ≤ c/2`, `|s|³e^{s⁺} ≤ (48/c³)‖g‖³e^{cH}` and `L₀²s²e^{s⁺} ≤ (8/c²)‖g‖²L₀²e^{cH}`. -/
theorem logLRMoments_of_lipschitz {θ₀ : E} {p : E → 𝒳 → ℝ} {H : 𝒳 → ℝ} {c η : ℝ}
    (hc : 0 < c) (hη : 0 < η) (hH : ∀ x, 0 ≤ H x)
    (hlip : ∀ θ ∈ Metric.ball θ₀ η, ∀ x, |logLR p θ₀ θ x| ≤ ‖θ - θ₀‖ * H x)
    (hint : Integrable (fun x => (1 + Real.log (1 - S.oracle θ₀ x) ^ 2) * Real.exp (c * H x))
      (S.model θ₀)) :
    S.LogLRMoments θ₀ p := by
  have hF0 : ∀ x, 0 ≤ (1 + Real.log (1 - S.oracle θ₀ x) ^ 2) * Real.exp (c * H x) :=
    fun x => by positivity
  have hF1 : ∀ x, Real.exp (c * H x) ≤
      (1 + Real.log (1 - S.oracle θ₀ x) ^ 2) * Real.exp (c * H x) := fun x =>
    le_mul_of_one_le_left (Real.exp_pos _).le (le_add_of_nonneg_right (sq_nonneg _))
  set I := ∫ x, (1 + Real.log (1 - S.oracle θ₀ x) ^ 2) * Real.exp (c * H x) ∂S.model θ₀
  have hI : 0 ≤ I := integral_nonneg hF0
  -- the pointwise bound `|s|ⁿe^{s⁺} ≤ ‖g‖ⁿ(2ⁿn!/cⁿ)e^{cH}` at `θ₀ + g`, `‖g‖ ≤ c/2`
  have hpt : ∀ g : E, ‖g‖ < η → ‖g‖ ≤ c / 2 → ∀ (n : ℕ) x,
      |logLR p θ₀ (θ₀ + g) x| ^ n * Real.exp (max (logLR p θ₀ (θ₀ + g) x) 0) ≤
        ‖g‖ ^ n * (2 ^ n * n.factorial / c ^ n * Real.exp (c * H x)) := fun g hg hgc n x => by
    have hθ : θ₀ + g ∈ Metric.ball θ₀ η := by rwa [mem_ball_iff_norm, add_sub_cancel_left]
    have h := hlip _ hθ x
    rw [add_sub_cancel_left] at h
    exact abs_pow_mul_exp_le hc (norm_nonneg _) hgc (hH x) h n
  refine ⟨fun ε hε => ?_, ?_⟩
  · have hK : (0 : ℝ) < 2 ^ 3 * (Nat.factorial 3 : ℝ) / c ^ 3 := by positivity
    set K := 2 ^ 3 * (Nat.factorial 3 : ℝ) / c ^ 3
    refine ⟨min (min η (c / 2)) (ε / (K * (I + 1))), by positivity, fun g hg => ?_⟩
    have hgη : ‖g‖ < η := hg.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hgc : ‖g‖ ≤ c / 2 := (hg.trans_le ((min_le_left _ _).trans (min_le_right _ _))).le
    have hgε : ‖g‖ * (K * (I + 1)) ≤ ε :=
      ((lt_div_iff₀ (by positivity)).1 (hg.trans_le (min_le_right _ _))).le
    refine (lintegral_ofReal_le_of_le (K := ‖g‖ ^ 3 * K) hint (by positivity) hF0
      fun x => ?_).trans
      (ENNReal.ofReal_le_ofReal ?_)
    · calc |logLR p θ₀ (θ₀ + g) x| ^ 3 * Real.exp (max (logLR p θ₀ (θ₀ + g) x) 0)
          ≤ ‖g‖ ^ 3 * (K * Real.exp (c * H x)) := hpt g hgη hgc 3 x
        _ ≤ ‖g‖ ^ 3 * (K * ((1 + Real.log (1 - S.oracle θ₀ x) ^ 2) * Real.exp (c * H x))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hF1 x) hK.le) (by positivity)
        _ = _ := by ring
    · have h1 : ‖g‖ ^ 3 * K * I ≤ ‖g‖ ^ 3 * K * (I + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h2 : ‖g‖ ^ 2 * (‖g‖ * (K * (I + 1))) ≤ ‖g‖ ^ 2 * ε :=
        mul_le_mul_of_nonneg_left hgε (by positivity)
      linarith
  · have hK : (0 : ℝ) < 2 ^ 2 * (Nat.factorial 2 : ℝ) / c ^ 2 := by positivity
    set K := 2 ^ 2 * (Nat.factorial 2 : ℝ) / c ^ 2
    refine ⟨K * (I + 1), by positivity, min η (c / 2), lt_min hη (by positivity), fun g hg => ?_⟩
    have hgη : ‖g‖ < η := hg.trans_le (min_le_left _ _)
    have hgc : ‖g‖ ≤ c / 2 := (hg.trans_le (min_le_right _ _)).le
    refine (lintegral_ofReal_le_of_le (K := ‖g‖ ^ 2 * K) hint (by positivity) hF0
      fun x => ?_).trans
      (ENNReal.ofReal_le_ofReal ?_)
    · have h := hpt g hgη hgc 2 x
      rw [sq_abs] at h
      have h0 : 0 ≤ ‖g‖ ^ 2 * (K * Real.exp (c * H x)) := by positivity
      calc Real.log (1 - S.oracle θ₀ x) ^ 2 * logLR p θ₀ (θ₀ + g) x ^ 2 *
            Real.exp (max (logLR p θ₀ (θ₀ + g) x) 0)
          = Real.log (1 - S.oracle θ₀ x) ^ 2 *
            (logLR p θ₀ (θ₀ + g) x ^ 2 * Real.exp (max (logLR p θ₀ (θ₀ + g) x) 0)) := by ring
        _ ≤ Real.log (1 - S.oracle θ₀ x) ^ 2 * (‖g‖ ^ 2 * (K * Real.exp (c * H x))) :=
            mul_le_mul_of_nonneg_left h (sq_nonneg _)
        _ ≤ ‖g‖ ^ 2 * K * ((1 + Real.log (1 - S.oracle θ₀ x) ^ 2) * Real.exp (c * H x)) := by
            linarith
    · have h1 : ‖g‖ ^ 2 * K * I ≤ ‖g‖ ^ 2 * K * (I + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      linarith

end Setting

end Adversarial
