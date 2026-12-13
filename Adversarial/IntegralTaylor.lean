/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/

import Adversarial.LocalAsymptotics
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Second-order expansion of a parametric integral at a local minimum

`integral_taylor_two_of_isLocalMin`: if `θ ↦ ψ(θ, x)` is twice differentiable near `θ₀` for each
`x`, with the second derivative continuous at `θ₀` and dominated by an integrable envelope, and
`θ₀` is a local minimizer of `F(θ) = ∫ ψ(θ, ·) dν`, then
`F(θ₀ + g) − F(θ₀) = ½ g'(∫ ψ''(θ₀, ·) dν)g + o(‖g‖²)`. The first-order term vanishes by local
minimality, so no first-order condition is assumed.
-/

namespace Adversarial

open MeasureTheory Set Filter Topology Matrix
open scoped InnerProductSpace

variable {k : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin k)

/-- `h'Ah = ∑ᵢ ∑ⱼ hᵢ Aᵢⱼ hⱼ`. -/
theorem quadForm_eq_sum (A : Matrix (Fin k) (Fin k) ℝ) (h : E) :
    quadForm A h = ∑ i, ∑ j, h.ofLp i * A i j * h.ofLp j := by
  simp only [quadForm, dotProduct, mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- `|h'Ah| ≤ k² b ‖h‖²` when every entry of `A` is at most `b` in absolute value. -/
private theorem abs_quadForm_le {A : Matrix (Fin k) (Fin k) ℝ} {b : ℝ}
    (hA : ∀ i j, |A i j| ≤ b) (h : E) : |quadForm A h| ≤ (k : ℝ) ^ 2 * b * ‖h‖ ^ 2 := by
  have hh : ∀ i, |h.ofLp i| ≤ ‖h‖ := fun i => by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le h i
  rw [quadForm_eq_sum]
  calc |∑ i, ∑ j, h.ofLp i * A i j * h.ofLp j|
      ≤ ∑ i, ∑ j, |h.ofLp i * A i j * h.ofLp j| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _i : Fin k, ∑ _j : Fin k, ‖h‖ * b * ‖h‖ := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul, abs_mul]
        have hb : 0 ≤ b := (abs_nonneg _).trans (hA i j)
        exact mul_le_mul (mul_le_mul (hh i) (hA i j) (abs_nonneg _) (norm_nonneg _)) (hh j)
          (abs_nonneg _) (mul_nonneg (norm_nonneg _) hb)
    _ = (k : ℝ) ^ 2 * b * ‖h‖ ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

private theorem add_smul_mem_ball {θ₀ g : E} {r t : ℝ} (hg : ‖g‖ < r)
    (ht : t ∈ Icc (0 : ℝ) 1) : θ₀ + t • g ∈ Metric.ball θ₀ r := by
  rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (norm_nonneg g) ht.2).trans_lt hg

/-- The Taylor bound along the segment `[θ₀, θ₀ + g]`: if the second derivative moves by at most
`b` entrywise on the segment, the second-order remainder is at most `k² b ‖g‖²`. -/
private theorem abs_taylor_two_le {f : E → ℝ} {f' : E → E}
    {f'' : E → Matrix (Fin k) (Fin k) ℝ} {θ₀ g : E} {b : ℝ}
    (h1 : ∀ t ∈ Icc (0 : ℝ) 1, HasGradientAt f (f' (θ₀ + t • g)) (θ₀ + t • g))
    (h2 : ∀ t ∈ Icc (0 : ℝ) 1,
      HasFDerivAt f' (Matrix.toEuclideanCLM (𝕜 := ℝ) (f'' (θ₀ + t • g))) (θ₀ + t • g))
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, ∀ i j, |f'' (θ₀ + t • g) i j - f'' θ₀ i j| ≤ b) :
    |f (θ₀ + g) - f θ₀ - ⟪f' θ₀, g⟫_ℝ - quadForm (f'' θ₀) g / 2| ≤
      (k : ℝ) ^ 2 * b * ‖g‖ ^ 2 := by
  have hline : ∀ t : ℝ, HasDerivAt (fun s : ℝ => θ₀ + s • g) g t := fun t => by
    simpa using ((hasDerivAt_id t).smul_const g).const_add θ₀
  have hφ : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => f (θ₀ + s • g)) ⟪f' (θ₀ + t • g), g⟫_ℝ t := fun t ht => by
    have h := (h1 t ht).hasFDerivAt.comp_hasDerivAt t (hline t)
    rw [InnerProductSpace.toDual_apply_apply] at h
    exact h
  have hφ1 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => ⟪f' (θ₀ + s • g), g⟫_ℝ)
      (quadForm (f'' (θ₀ + t • g)) g) t := fun t ht => by
    have := ((h2 t ht).comp_hasDerivAt t (hline t)).inner ℝ (hasDerivAt_const t g)
    refine this.congr_deriv ?_
    rw [inner_zero_right, zero_add, real_inner_comm, Matrix.inner_toEuclideanCLM]
    rfl
  have hφ2 : ∀ t ∈ Icc (0 : ℝ) 1, |quadForm (f'' (θ₀ + t • g)) g - quadForm (f'' θ₀) g| ≤
      (k : ℝ) ^ 2 * b * ‖g‖ ^ 2 := fun t ht => by
    have e : quadForm (f'' (θ₀ + t • g)) g - quadForm (f'' θ₀) g =
        quadForm (f'' (θ₀ + t • g) - f'' θ₀) g := by
      simp only [quadForm, sub_mulVec, dotProduct_sub]
    rw [e]
    exact abs_quadForm_le (fun i j => hb t ht i j) g
  have hC : 0 ≤ (k : ℝ) ^ 2 * b * ‖g‖ ^ 2 :=
    (abs_nonneg _).trans (hφ2 0 (left_mem_Icc.2 zero_le_one))
  -- the first derivative moves by at most `C t`
  have hmv1 : ∀ t ∈ Icc (0 : ℝ) 1,
      |⟪f' (θ₀ + t • g), g⟫_ℝ - t * quadForm (f'' θ₀) g - ⟪f' θ₀, g⟫_ℝ| ≤
        (k : ℝ) ^ 2 * b * ‖g‖ ^ 2 := by
    have := norm_image_sub_le_of_norm_deriv_le_segment'
      (f := fun s : ℝ => ⟪f' (θ₀ + s • g), g⟫_ℝ - s * quadForm (f'' θ₀) g)
      (f' := fun s => quadForm (f'' (θ₀ + s • g)) g - quadForm (f'' θ₀) g)
      (fun t ht => ((hφ1 t ht).sub (hasDerivAt_mul_const _)).hasDerivWithinAt)
      (fun t ht => hφ2 t (Ico_subset_Icc_self ht))
    intro t ht
    have h := this t ht
    simp only [zero_smul, add_zero, zero_mul, sub_zero, Real.norm_eq_abs] at h
    exact h.trans (mul_le_of_le_one_right hC ht.2)
  have := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun s : ℝ => f (θ₀ + s • g) - s ^ 2 / 2 * quadForm (f'' θ₀) g - s * ⟪f' θ₀, g⟫_ℝ)
    (f' := fun s => ⟪f' (θ₀ + s • g), g⟫_ℝ - s * quadForm (f'' θ₀) g - ⟪f' θ₀, g⟫_ℝ)
    (fun t ht => ?_) (fun t ht => hmv1 t (Ico_subset_Icc_self ht)) 1 (right_mem_Icc.2 zero_le_one)
  · simp only [one_smul, zero_smul, add_zero, one_pow, zero_pow two_ne_zero, zero_div, zero_mul,
      one_mul, mul_one, sub_zero, Real.norm_eq_abs] at this
    convert this using 2
    ring
  · refine (((hφ t ht).sub (((hasDerivAt_pow 2 t).div_const 2).mul_const _)).sub
      (hasDerivAt_mul_const _)).hasDerivWithinAt.congr_deriv ?_
    simp only [Nat.cast_ofNat]
    ring

/-- If `θ ↦ ψ(θ, x)` is twice differentiable on a ball around `θ₀` for each `x`, with the second
derivative continuous at `θ₀` and dominated by an integrable envelope on the ball, and `θ₀` is a
local minimizer of `F(θ) = ∫ ψ(θ, ·) dν`, then
`F(θ₀ + g) − F(θ₀) = ½ g'(∫ ψ''(θ₀, ·) dν)g + o(‖g‖²)`. The first-order term vanishes by local
minimality. -/
theorem integral_taylor_two_of_isLocalMin {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {ψ : E → α → ℝ} {ψ' : E → α → E} {ψ'' : E → α → Matrix (Fin k) (Fin k) ℝ} {θ₀ : E}
    {δ : ℝ} (hδ : 0 < δ) (hψ : ∀ θ ∈ Metric.ball θ₀ δ, Integrable (ψ θ) ν)
    (hψ'm : AEStronglyMeasurable (ψ' θ₀) ν)
    (hψ''m : ∀ i j, AEStronglyMeasurable (fun x => ψ'' θ₀ x i j) ν)
    (hd1 : ∀ θ ∈ Metric.ball θ₀ δ, ∀ x, HasGradientAt (fun θ' => ψ θ' x) (ψ' θ x) θ)
    (hd2 : ∀ θ ∈ Metric.ball θ₀ δ, ∀ x,
      HasFDerivAt (fun θ' => ψ' θ' x) (Matrix.toEuclideanCLM (𝕜 := ℝ) (ψ'' θ x)) θ)
    (hcont : ∀ x, ContinuousAt (fun θ => ψ'' θ x) θ₀)
    {G : α → ℝ} (hG : Integrable G ν)
    (hbound : ∀ θ ∈ Metric.ball θ₀ δ, ∀ x i j, |ψ'' θ x i j| ≤ G x)
    (hmin : IsLocalMin (fun θ => ∫ x, ψ θ x ∂ν) θ₀) :
    ∀ ε > 0, ∃ η > 0, ∀ g : E, ‖g‖ < η →
      |∫ x, ψ (θ₀ + g) x ∂ν - ∫ x, ψ θ₀ x ∂ν -
        quadForm (Matrix.of fun i j => ∫ x, ψ'' θ₀ x i j ∂ν) g / 2| ≤ ε * ‖g‖ ^ 2 := by
  set M := Matrix.of fun i j => ∫ x, ψ'' θ₀ x i j ∂ν with hM
  -- the second-order remainder `r_g` and the first-order term `L g`
  obtain ⟨r, hr⟩ : ∃ r : E → α → ℝ, ∀ g x, r g x =
      ψ (θ₀ + g) x - ψ θ₀ x - ⟪ψ' θ₀ x, g⟫_ℝ - quadForm (ψ'' θ₀ x) g / 2 :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : E → ℝ, ∀ g, L g = ∫ x, ⟪ψ' θ₀ x, g⟫_ℝ ∂ν := ⟨_, fun _ => rfl⟩
  have h0 : θ₀ ∈ Metric.ball θ₀ δ := Metric.mem_ball_self hδ
  have hball : ∀ g : E, ‖g‖ < δ → θ₀ + g ∈ Metric.ball θ₀ δ := fun g hg => by
    simpa using add_smul_mem_ball (θ₀ := θ₀) hg (right_mem_Icc.2 zero_le_one)
  -- Step 2: the pointwise Taylor bound
  have htaylor : ∀ g : E, ‖g‖ < δ → ∀ x {b : ℝ},
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ i j, |ψ'' (θ₀ + t • g) x i j - ψ'' θ₀ x i j| ≤ b) →
      |r g x| ≤ (k : ℝ) ^ 2 * b * ‖g‖ ^ 2 := fun g hg x b hb => by
    rw [hr]
    exact abs_taylor_two_le (f := fun θ => ψ θ x) (f' := fun θ => ψ' θ x)
      (f'' := fun θ => ψ'' θ x) (fun t ht => hd1 _ (add_smul_mem_ball hg ht) x)
      (fun t ht => hd2 _ (add_smul_mem_ball hg ht) x) hb
  have hr_le : ∀ g : E, ‖g‖ < δ → ∀ x, |r g x| ≤ (k : ℝ) ^ 2 * 2 * ‖g‖ ^ 2 * G x :=
    fun g hg x => (htaylor g hg x (b := 2 * G x) fun t ht i j => by
      have h1 := hbound _ (add_smul_mem_ball hg ht) x i j
      have h2 := hbound θ₀ h0 x i j
      have h3 := abs_sub (ψ'' (θ₀ + t • g) x i j) (ψ'' θ₀ x i j)
      linarith).trans_eq (by ring)
  -- Step 3: integrability
  have hent : ∀ i j, Integrable (fun x => ψ'' θ₀ x i j) ν := fun i j =>
    hG.mono' (hψ''m i j) (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs]
      exact hbound θ₀ h0 x i j)
  have hQint : ∀ g : E, Integrable (fun x => quadForm (ψ'' θ₀ x) g) ν := fun g => by
    simp_rw [quadForm_eq_sum]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      ((hent i j).const_mul _).mul_const _
  have hQ : ∀ g : E, ∫ x, quadForm (ψ'' θ₀ x) g ∂ν = quadForm M g := fun g => by
    simp_rw [quadForm_eq_sum]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      ((hent i j).const_mul _).mul_const _]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => ((hent i j).const_mul _).mul_const _]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_mul_const, integral_const_mul, hM, Matrix.of_apply]
  have hrint : ∀ g : E, ‖g‖ < δ → Integrable (r g) ν := fun g hg => by
    refine (hG.const_mul ((k : ℝ) ^ 2 * 2 * ‖g‖ ^ 2)).mono' ?_ (ae_of_all _ fun x => ?_)
    · rw [show r g = fun x => ψ (θ₀ + g) x - ψ θ₀ x - ⟪ψ' θ₀ x, g⟫_ℝ -
          quadForm (ψ'' θ₀ x) g / 2 from funext (hr g)]
      exact ((((hψ _ (hball g hg)).sub (hψ θ₀ h0)).aestronglyMeasurable.sub
        hψ'm.inner_const).sub ((hQint g).div_const 2).aestronglyMeasurable)
    · rw [Real.norm_eq_abs]
      exact hr_le g hg x
  have hLint : ∀ g : E, ‖g‖ < δ → Integrable (fun x => ⟪ψ' θ₀ x, g⟫_ℝ) ν := fun g hg => by
    refine ((((hψ _ (hball g hg)).sub (hψ θ₀ h0)).sub ((hQint g).div_const 2)).sub
      (hrint g hg)).congr (ae_of_all _ fun x => ?_)
    simp only [Pi.sub_apply, hr]
    ring
  -- the expansion `F(θ₀ + g) − F(θ₀) − ½ g'Mg = L g + ∫ r_g`
  have hexp : ∀ g : E, ‖g‖ < δ → ∫ x, ψ (θ₀ + g) x ∂ν - ∫ x, ψ θ₀ x ∂ν - quadForm M g / 2 =
      L g + ∫ x, r g x ∂ν := fun g hg => by
    have e : ∫ x, ψ (θ₀ + g) x ∂ν = ∫ x, (ψ θ₀ x + ⟪ψ' θ₀ x, g⟫_ℝ +
        quadForm (ψ'' θ₀ x) g / 2 + r g x) ∂ν :=
      integral_congr_ae (ae_of_all _ fun x => by simp only [hr]; ring)
    have i1 : ∫ x, (ψ θ₀ x + ⟪ψ' θ₀ x, g⟫_ℝ + quadForm (ψ'' θ₀ x) g / 2 + r g x) ∂ν =
        ∫ x, (ψ θ₀ x + ⟪ψ' θ₀ x, g⟫_ℝ + quadForm (ψ'' θ₀ x) g / 2) ∂ν + ∫ x, r g x ∂ν :=
      integral_add (((hψ θ₀ h0).add (hLint g hg)).add ((hQint g).div_const 2)) (hrint g hg)
    have i2 : ∫ x, (ψ θ₀ x + ⟪ψ' θ₀ x, g⟫_ℝ + quadForm (ψ'' θ₀ x) g / 2) ∂ν =
        ∫ x, (ψ θ₀ x + ⟪ψ' θ₀ x, g⟫_ℝ) ∂ν + ∫ x, quadForm (ψ'' θ₀ x) g / 2 ∂ν :=
      integral_add ((hψ θ₀ h0).add (hLint g hg)) ((hQint g).div_const 2)
    have i3 : ∫ x, (ψ θ₀ x + ⟪ψ' θ₀ x, g⟫_ℝ) ∂ν = ∫ x, ψ θ₀ x ∂ν + ∫ x, ⟪ψ' θ₀ x, g⟫_ℝ ∂ν :=
      integral_add (hψ θ₀ h0) (hLint g hg)
    rw [e, i1, i2, i3, integral_div, hQ, hL]
    ring
  -- `|F(θ₀ + g) − F(θ₀) − L g| ≤ K ‖g‖²`
  have hMent : ∀ i j, |M i j| ≤ ∫ x, G x ∂ν := fun i j => by
    have h := norm_integral_le_of_norm_le hG (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs]
      exact hbound θ₀ h0 x i j)
    rwa [Real.norm_eq_abs] at h
  have hrI : ∀ g : E, ‖g‖ < δ →
      |∫ x, r g x ∂ν| ≤ (k : ℝ) ^ 2 * 2 * ‖g‖ ^ 2 * ∫ x, G x ∂ν := fun g hg => by
    have h := norm_integral_le_of_norm_le (hG.const_mul ((k : ℝ) ^ 2 * 2 * ‖g‖ ^ 2))
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs]
        exact hr_le g hg x)
    rwa [integral_const_mul, Real.norm_eq_abs] at h
  set K := (k : ℝ) ^ 2 * (∫ x, G x ∂ν) / 2 + (k : ℝ) ^ 2 * 2 * ∫ x, G x ∂ν with hK
  have hup : ∀ g : E, ‖g‖ < δ →
      ∫ x, ψ (θ₀ + g) x ∂ν - ∫ x, ψ θ₀ x ∂ν ≤ L g + K * ‖g‖ ^ 2 := fun g hg => by
    have h1 := hexp g hg
    have h2 := abs_le.1 (abs_quadForm_le hMent g)
    have h3 := abs_le.1 (hrI g hg)
    rw [hK]
    linarith [h2.2, h3.2]
  -- Step 5: the first-order condition `L g = 0`
  have hL0 : ∀ g : E, L g = 0 := by
    intro g
    have hLs : ∀ s : ℝ, L (s • g) = s * L g := fun s => by
      rw [hL, hL, ← integral_const_mul]
      simp only [inner_smul_right]
    have hev : ∀ v : E, ∀ᶠ s in 𝓝 (0 : ℝ), ∫ x, ψ θ₀ x ∂ν ≤ ∫ x, ψ (θ₀ + s • v) x ∂ν ∧
        θ₀ + s • v ∈ Metric.ball θ₀ δ := fun v => by
      have ht : Tendsto (fun s : ℝ => θ₀ + s • v) (𝓝 0) (𝓝 θ₀) := by
        have := (continuous_const.add (continuous_id.smul continuous_const)).tendsto (0 : ℝ)
          (f := fun s : ℝ => θ₀ + s • v)
        simpa using this
      exact (ht.eventually hmin).and (ht.eventually (Metric.ball_mem_nhds θ₀ hδ))
    have hbd : ∀ᶠ s in 𝓝[>] (0 : ℝ), |L g| ≤ K * ‖g‖ ^ 2 * s := by
      filter_upwards [nhdsWithin_le_nhds (hev g), nhdsWithin_le_nhds (hev (-g)),
        self_mem_nhdsWithin] with s h1 h2 hs
      have hs' : (0 : ℝ) < s := hs
      have hn : ∀ v : E, θ₀ + s • v ∈ Metric.ball θ₀ δ → ‖s • v‖ < δ := fun v hv => by
        rwa [mem_ball_iff_norm, add_sub_cancel_left] at hv
      have hsq : ∀ (c : ℝ) (v : E), ‖c • v‖ ^ 2 = c ^ 2 * ‖v‖ ^ 2 := fun c v => by
        rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      have u1 := hup _ (hn g h1.2)
      have u2 := hup _ (hn (-g) h2.2)
      rw [hLs, hsq] at u1
      rw [smul_neg, ← neg_smul, hLs, hsq, neg_sq] at u2
      rw [smul_neg, ← neg_smul] at h2
      refine abs_le.2 ⟨?_, ?_⟩
      · nlinarith [h1.1]
      · nlinarith [h2.1]
    have hlim : Tendsto (fun s : ℝ => K * ‖g‖ ^ 2 * s) (𝓝[>] 0) (𝓝 0) := by
      have := (tendsto_id (x := 𝓝 (0 : ℝ))).const_mul (K * ‖g‖ ^ 2)
      simpa using this.mono_left nhdsWithin_le_nhds
    exact abs_nonpos_iff.1 (ge_of_tendsto hlim hbd)
  -- Step 4: `∫ r_g / ‖g‖² → 0` as `g → 0`, by dominated convergence
  have hδev : ∀ᶠ g : E in 𝓝[≠] 0, ‖g‖ < δ ∧ g ≠ 0 := by
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : E) hδ), self_mem_nhdsWithin]
      with g hg hg0
    exact ⟨mem_ball_zero_iff.1 hg, hg0⟩
  have hD : Tendsto (fun g : E => ∫ x, r g x / ‖g‖ ^ 2 ∂ν) (𝓝[≠] 0) (𝓝 0) := by
    have := tendsto_integral_filter_of_dominated_convergence (μ := ν) (l := 𝓝[≠] (0 : E))
      (F := fun g x => r g x / ‖g‖ ^ 2) (f := fun _ => (0 : ℝ))
      (fun x => (k : ℝ) ^ 2 * 2 * G x)
      (hδev.mono fun g hg => ((hrint g hg.1).div_const _).aestronglyMeasurable)
      (hδev.mono fun g hg => ae_of_all _ fun x => ?_) (hG.const_mul _) (ae_of_all _ fun x => ?_)
    · simpa using this
    · have hn : 0 < ‖g‖ ^ 2 := by have := norm_pos_iff.2 hg.2; positivity
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hn, div_le_iff₀ hn]
      exact (hr_le g hg.1 x).trans_eq (by ring)
    · rw [Metric.tendsto_nhds]
      intro ε hε
      set b := ε / ((k : ℝ) ^ 2 + 1) with hb_def
      have hb : 0 < b := by positivity
      have hkb : (k : ℝ) ^ 2 * b < ε := by
        rw [hb_def, ← mul_div_assoc, div_lt_iff₀ (by positivity)]
        linarith
      have hc : ∀ᶠ θ in 𝓝 θ₀, ∀ i j, |ψ'' θ x i j - ψ'' θ₀ x i j| < b := by
        refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
        have hij : Tendsto (fun θ => ψ'' θ x i j) (𝓝 θ₀) (𝓝 (ψ'' θ₀ x i j)) :=
          (continuous_id.matrix_elem i j).continuousAt.comp (hcont x)
        exact (Metric.tendsto_nhds.1 hij b hb).mono fun θ h => by rwa [Real.dist_eq] at h
      obtain ⟨ρ, hρ, hρball⟩ := Metric.eventually_nhds_iff_ball.1 hc
      filter_upwards [hδev, nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : E) hρ)] with g hg hgρ
      have hn : 0 < ‖g‖ ^ 2 := by have := norm_pos_iff.2 hg.2; positivity
      have h := htaylor g hg.1 x fun t ht i j =>
        (hρball _ (add_smul_mem_ball (mem_ball_zero_iff.1 hgρ) ht) i j).le
      rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hn, div_lt_iff₀ hn]
      exact h.trans_lt (mul_lt_mul_of_pos_right hkb hn)
  -- conclusion
  intro ε hε
  obtain ⟨η, hη, hηD⟩ := Metric.tendsto_nhdsWithin_nhds.1 hD ε hε
  refine ⟨min η δ, lt_min hη hδ, fun g hg => ?_⟩
  have hgη : ‖g‖ < η := hg.trans_le (min_le_left _ _)
  have hgδ : ‖g‖ < δ := hg.trans_le (min_le_right _ _)
  rcases eq_or_ne g 0 with rfl | hg0
  · simp [quadForm]
  rw [hexp g hgδ, hL0 g, zero_add]
  have hn : 0 < ‖g‖ ^ 2 := by have := norm_pos_iff.2 hg0; positivity
  have h := hηD (show g ∈ ({0}ᶜ : Set E) from hg0) (by rwa [dist_zero_right])
  rw [Real.dist_eq, sub_zero, integral_div, abs_div, abs_of_pos hn, div_lt_iff₀ hn] at h
  exact h.le

end Adversarial
