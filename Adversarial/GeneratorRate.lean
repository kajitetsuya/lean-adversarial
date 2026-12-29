/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/

import Adversarial.GeneratorModulus
import Adversarial.OuterProbability
import Adversarial.Setting
import Adversarial.HellingerMetric

/-!
# Theorems 2′ and 2: rate of convergence of the generator

The paper's Theorem 2′ (PDF pp. 41–42), by E2 (the rate theorem, VdVW Theorem 3.2.5) applied to
`θ ↦ −𝕄_θ(D_θ)` with drift `θ ↦ −M_θ(D_θ)` and discrepancy `h(θ, θ₀)`, at
`rₙ = 1/max(κₙ, n^{−1/2})`.

* `Setting.exists_mul_hellDist_sq_le_popCrit_sub`: curvature on an `h`-ball plus Theorem 1's
  identification condition give the global curvature that `generator_rate_of_boundedOuterProb`
  assumes (item 1 of `docs/Deviations.md`).
* `Setting.generator_rate_of_boundedOuterProb`: **Theorem 2′**.
* `Setting.NearMinOrth`: **Assumption 3** (near-minimization and one-sided orthogonality on
  `G_n`, with one remainder `o*_P(n⁻¹)`).
* `Setting.generator_rate`: **Theorem 2**, Theorem 2′ at `κ_n = n^{−1/2}`.
-/

universe u v w

namespace Adversarial

open MeasureTheory Set Filter
open scoped ENNReal NNReal
open EmpiricalProcess (outerLIntegral bBracketingIntegral)
open EmpiricalProcess.MEstimators (BoundedOuterProb TendstoZeroOuterProb locSup)

/-- The near-minimization step of Theorem 2′, for one `n` and `ω`: with `x − y` the difference of
`𝕄(D)` and `p − q` that of `𝕄(D̂)`, `r² (x − y)⁺ ≤ ((p − q)/a²)⁺ + (−((p − q) − (x − y))/a²)⁺`
for `r = 1/max(a, u)` and `a > 0`. -/
private theorem abs_max_zero_rate_le {a u x y p q : ℝ} (ha : 0 < a) :
    |max 0 ((max a u)⁻¹ ^ 2 * (-y - -x))| ≤
      1 * |max 0 ((p - q) / a ^ 2) + max 0 (-((p - q) - (x - y)) / a ^ 2)| := by
  have hr : (max a u)⁻¹ ^ 2 ≤ (a ^ 2)⁻¹ := by
    rw [← inv_pow]
    exact pow_le_pow_left₀ (inv_nonneg.2 (ha.le.trans (le_max_left _ _)))
      (inv_anti₀ ha (le_max_left _ _)) 2
  have h0 : 0 ≤ max 0 ((p - q) / a ^ 2) + max 0 (-((p - q) - (x - y)) / a ^ 2) :=
    add_nonneg (le_max_left _ _) (le_max_left _ _)
  rw [one_mul, abs_of_nonneg (le_max_left _ _), abs_of_nonneg h0]
  refine max_le h0 ?_
  rcases le_or_gt (-y - -x) 0 with hG | hG
  · linarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (max a u)⁻¹) hG]
  · have h1 : (max a u)⁻¹ ^ 2 * (-y - -x) ≤ (a ^ 2)⁻¹ * (-y - -x) :=
      mul_le_mul_of_nonneg_right hr hG.le
    have h2 : (a ^ 2)⁻¹ * (-y - -x) =
        (p - q) / a ^ 2 + -((p - q) - (x - y)) / a ^ 2 := by
      ring
    have h3 := le_max_right 0 ((p - q) / a ^ 2)
    have h4 := le_max_right 0 (-((p - q) - (x - y)) / a ^ 2)
    linarith

namespace Setting

variable {Ω : Type u} {𝒳 𝒵 : Type v} {Θ : Type w} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
  [MeasurableSpace 𝒵] (S : Setting Ω 𝒳 𝒵 Θ)

/-- `h(θ, θ₀)² ≤ 2` on the model. -/
private theorem hellDist_model_sq_le_two (θ θ₀ : Θ) :
    hellDist (S.model θ) (S.model θ₀) ^ 2 ≤ 2 := by
  have := S.isProbabilityMeasure_model θ
  have := S.isProbabilityMeasure_model θ₀
  rw [hellDist_sq]
  calc (hellSq (S.model θ) (S.model θ₀)).toReal ≤ (2 : ℝ≥0∞).toReal :=
        ENNReal.toReal_mono ENNReal.ofNat_ne_top (hellSq_le_two _ _)
    _ = 2 := by simp

/-- Item 1 of `docs/Deviations.md`: curvature on an `h`-ball and Theorem 1's identification
condition give the global curvature of Theorem 2′ (`h² ≤ 2`). -/
theorem exists_mul_hellDist_sq_le_popCrit_sub (θ₀ : Θ) {c η : ℝ} (hc : 0 < c) (hη : 0 < η)
    (hloc : ∀ θ, hellDist (S.model θ) (S.model θ₀) < η →
      c * hellDist (S.model θ) (S.model θ₀) ^ 2 ≤
        popCrit S.P₀ (S.model θ) (S.oracle θ) - popCrit S.P₀ (S.model θ₀) (S.oracle θ₀))
    (hident : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ θ, ε ≤ hellDist (S.model θ) (S.model θ₀) →
      popCrit S.P₀ (S.model θ₀) (S.oracle θ₀) + δ ≤ popCrit S.P₀ (S.model θ) (S.oracle θ)) :
    ∃ c' : ℝ, 0 < c' ∧ ∀ θ, c' * hellDist (S.model θ) (S.model θ₀) ^ 2 ≤
      popCrit S.P₀ (S.model θ) (S.oracle θ) - popCrit S.P₀ (S.model θ₀) (S.oracle θ₀) := by
  obtain ⟨δ, hδ, hδ'⟩ := hident η hη
  refine ⟨min c (δ / 2), lt_min hc (half_pos hδ), fun θ => ?_⟩
  have h0 : 0 ≤ hellDist (S.model θ) (S.model θ₀) ^ 2 := sq_nonneg _
  rcases lt_or_ge (hellDist (S.model θ) (S.model θ₀)) η with h | h
  · calc min c (δ / 2) * hellDist (S.model θ) (S.model θ₀) ^ 2
        ≤ c * hellDist (S.model θ) (S.model θ₀) ^ 2 :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) h0
      _ ≤ _ := hloc θ h
  · have h2 := S.hellDist_model_sq_le_two θ θ₀
    have h3 := hδ' θ h
    have h4 := mul_le_mul_of_nonneg_right (min_le_right c (δ / 2)) h0
    have h5 := mul_le_mul_of_nonneg_left h2 (half_pos hδ).le
    linarith

-- `hDhat` is unused: by the library's convention (`docs/Deviations.md`, (e)), sieve
-- discriminators satisfy `IsDisc`.
set_option linter.unusedVariables false in
/-- **Theorem 2′** (rate of convergence of the generator, PDF p. 41). `an` is the paper's `κ_n`
(the `κ` of `hm` is the limit of `n/m`). `hnear` and `horth` are the two displayed conditions;
`hA1`, `hC` are Assumption 1 (`ParamEntropy`, in the integral form, and
`h̃ = O(h)` globally; see `invertedHellDist_le_of_local`); `hm` is Assumption 2; `hcurv` is
Assumption 4's curvature, globally (item 1 of `docs/Deviations.md`; see
`exists_mul_hellDist_sq_le_popCrit_sub`). -/
theorem generator_rate_of_boundedOuterProb {κ : ℝ} (hm : GrowingSynthetic S.m κ) (θ₀ : Θ)
    {D : Θ → 𝒳 → ℝ} (hDm : ∀ θ, Measurable (D θ)) (hD : ∀ θ x, D θ x ∈ Set.Icc 0 1)
    (hDae : ∀ θ, D θ =ᵐ[S.P₀ + S.model θ] S.oracle θ)
    (hA1 : S.ParamEntropy D θ₀) {C : ℝ}
    (hC : ∀ θ, S.invertedHellDist θ θ₀ ≤ C * hellDist (S.model θ) (S.model θ₀))
    {c : ℝ} (hc : 0 < c)
    (hcurv : ∀ θ, c * hellDist (S.model θ) (S.model θ₀) ^ 2 ≤
      popCrit S.P₀ (S.model θ) (S.oracle θ) - popCrit S.P₀ (S.model θ₀) (S.oracle θ₀))
    {Dhat : ℕ → Ω → Θ → 𝒳 → ℝ} (hDhat : ∀ n ω θ, IsDisc (Dhat n ω θ))
    {θhat : ℕ → Ω → Θ} {an : ℕ → ℝ} (han : ∀ᶠ n in atTop, 0 < an n)
    (hnear : BoundedOuterProb (fun _ => S.μ) fun n ω =>
      max 0 ((S.sampleCrit n (θhat n ω) (Dhat n ω (θhat n ω)) ω -
        S.sampleCrit n θ₀ (Dhat n ω θ₀) ω) / an n ^ 2))
    (horth : BoundedOuterProb (fun _ => S.μ) fun n ω =>
      max 0 (-((S.sampleCrit n (θhat n ω) (Dhat n ω (θhat n ω)) ω -
          S.sampleCrit n θ₀ (Dhat n ω θ₀) ω) -
        (S.sampleCrit n (θhat n ω) (D (θhat n ω)) ω - S.sampleCrit n θ₀ (D θ₀) ω)) /
          an n ^ 2)) :
    BoundedOuterProb (fun _ => S.μ) fun n ω =>
      max (hellDist (S.model (θhat n ω)) (S.model θ₀)) (S.invertedHellDist (θhat n ω) θ₀) /
        max (an n) (Real.sqrt n)⁻¹ := by
  have : IsProbabilityMeasure S.μ := S.prob_μ
  obtain ⟨A, hA⟩ := hA1
  obtain ⟨hκ, hmpos, hlim⟩ := hm
  set A' := max A 0
  set C' := max C 0
  have hA'0 : 0 ≤ A' := le_max_right _ _
  have hC'0 : 0 ≤ C' := le_max_right _ _
  -- The constant of `outerLIntegral_modulus_le` at `n/m ≤ κ + 1`.
  set K := (80 * A' + 20 * A' ^ 2) *
    (1 + (C' + 1) * Real.sqrt (κ + 1) + (C' + 1) * (κ + 1)) with hK
  have hK0 : 0 ≤ K := by positivity
  have hJ : ∀ δ : ℝ, 0 < δ →
      bBracketingIntegral S.P₀ (2 * δ) (S.paramClass D θ₀ δ) ≤
        ENNReal.ofReal (A' * δ) ∧
      bBracketingIntegral S.Pz (2 * δ) (S.paramClassZ D θ₀ δ) ≤
        ENNReal.ofReal (A' * δ) := by
    intro δ hδ
    have h : ENNReal.ofReal (A * δ) ≤ ENNReal.ofReal (A' * δ) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) hδ.le)
    exact ⟨(hA δ hδ).1.trans h, (hA δ hδ).2.trans h⟩
  have hCθ : ∀ θ, S.invertedHellDist θ θ₀ ≤ C' * hellDist (S.model θ) (S.model θ₀) := fun θ =>
    (hC θ).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hellDist_nonneg _ _))
  have hev : ∀ᶠ n : ℕ in atTop, 0 < n ∧ 0 < S.m n ∧ (n : ℝ) / S.m n < κ + 1 := by
    filter_upwards [eventually_gt_atTop 0, hmpos,
      hlim.eventually (gt_mem_nhds (by linarith : κ < κ + 1))] with n h1 h2 h3
    exact ⟨h1, h2, h3⟩
  have hu : ∀ n : ℕ, 0 < n → 0 < (Real.sqrt (n : ℝ))⁻¹ := fun n hn =>
    inv_pos.2 (Real.sqrt_pos.2 (Nat.cast_pos.2 hn))
  -- The conditions of E2.
  have hr : ∀ᶠ n : ℕ in atTop, 0 < (max (an n) (Real.sqrt n)⁻¹)⁻¹ := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact inv_pos.2 (lt_max_of_lt_right (hu n hn))
  have hs : ∀ᶠ n : ℕ in atTop, 0 < Real.sqrt (n : ℝ) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact Real.sqrt_pos.2 (Nat.cast_pos.2 hn)
  have hMb : ∀ᶠ _ : ℕ in atTop, ∀ (_ : Ω) (θ : Θ),
      ENNReal.ofReal (hellDist (S.model θ) (S.model θ₀)) < ⊤ →
      -popCrit S.P₀ (S.model θ) (S.oracle θ) - -popCrit S.P₀ (S.model θ₀) (S.oracle θ₀) ≤
        -c * hellDist (S.model θ) (S.model θ₀) ^ 2 :=
    Eventually.of_forall fun _ _ θ _ => by linarith [hcurv θ]
  have hmod : ∀ᶠ n : ℕ in atTop, ∀ δ, 1 / (max (an n) (Real.sqrt n)⁻¹)⁻¹ < δ →
      ENNReal.ofReal δ < ⊤ →
      outerLIntegral S.μ (fun ω => ENNReal.ofReal (Real.sqrt n) *
        locSup
          (fun θ => -S.sampleCrit n θ (D θ) ω - -popCrit S.P₀ (S.model θ) (S.oracle θ))
          (fun θ => hellDist (S.model θ) (S.model θ₀)) θ₀ δ) ≤
        ENNReal.ofReal (2 * K * ((δ + (Real.sqrt n)⁻¹) / 2)) := by
    filter_upwards [hev] with n hn δ hδ _
    obtain ⟨hn, hmn, hq⟩ := hn
    have hδ0 : 0 < δ := by
      rw [one_div, inv_inv] at hδ
      exact (lt_max_of_lt_right (hu n hn)).trans hδ
    simp only [sub_neg_eq_add]
    refine (S.outerLIntegral_modulus_le θ₀ hDm hD hDae hA'0 hC'0 hJ hCθ hn hmn hδ0).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have hq' := hq.le
    have hKn : (80 * A' + 20 * A' ^ 2) *
        (1 + (C' + 1) * Real.sqrt ((n : ℝ) / S.m n) + (C' + 1) * ((n : ℝ) / S.m n)) ≤ K := by
      rw [hK]
      gcongr
    calc _ ≤ K * (δ + (Real.sqrt n)⁻¹) :=
          mul_le_mul_of_nonneg_right hKn (by linarith [hu n hn])
      _ = _ := by ring
  have hφ : ∀ᶠ n : ℕ in atTop, ∀ t : ℝ, 1 < t →
      (t * (1 / (max (an n) (Real.sqrt n)⁻¹)⁻¹) + (Real.sqrt n)⁻¹) / 2 ≤
        t ^ (1 : ℝ) * ((1 / (max (an n) (Real.sqrt n)⁻¹)⁻¹ + (Real.sqrt n)⁻¹) / 2) := by
    refine Eventually.of_forall fun n t ht => ?_
    rw [Real.rpow_one]
    have h := mul_nonneg (sub_nonneg.2 ht.le) (inv_nonneg.2 (Real.sqrt_nonneg (n : ℝ)))
    linarith
  have hrate : ∀ᶠ n : ℕ in atTop, (max (an n) (Real.sqrt n)⁻¹)⁻¹ ^ 2 *
      ((1 / (max (an n) (Real.sqrt n)⁻¹)⁻¹ + (Real.sqrt n)⁻¹) / 2) ≤ Real.sqrt n := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hun := hu n hn
    have hM : 0 < max (an n) (Real.sqrt n)⁻¹ := lt_max_of_lt_right hun
    have huM : (Real.sqrt n)⁻¹ ≤ max (an n) (Real.sqrt n)⁻¹ := le_max_right _ _
    have hr0 : 0 < (max (an n) (Real.sqrt n)⁻¹)⁻¹ := inv_pos.2 hM
    have hr1 : (max (an n) (Real.sqrt n)⁻¹)⁻¹ ≤ Real.sqrt n := by
      calc (max (an n) (Real.sqrt n)⁻¹)⁻¹ ≤ ((Real.sqrt n)⁻¹)⁻¹ := inv_anti₀ hun huM
        _ = Real.sqrt n := inv_inv _
    have hru : (max (an n) (Real.sqrt n)⁻¹)⁻¹ * (Real.sqrt n)⁻¹ ≤ 1 := by
      rw [inv_mul_le_iff₀ hM, mul_one]
      exact huM
    have hrM : (max (an n) (Real.sqrt n)⁻¹)⁻¹ * max (an n) (Real.sqrt n)⁻¹ = 1 :=
      inv_mul_cancel₀ hM.ne'
    have e : (max (an n) (Real.sqrt n)⁻¹)⁻¹ ^ 2 *
        ((1 / (max (an n) (Real.sqrt n)⁻¹)⁻¹ + (Real.sqrt n)⁻¹) / 2) =
        ((max (an n) (Real.sqrt n)⁻¹)⁻¹ *
            ((max (an n) (Real.sqrt n)⁻¹)⁻¹ * max (an n) (Real.sqrt n)⁻¹) +
          (max (an n) (Real.sqrt n)⁻¹)⁻¹ *
            ((max (an n) (Real.sqrt n)⁻¹)⁻¹ * (Real.sqrt n)⁻¹)) / 2 := by
      rw [one_div, inv_inv]
      ring
    rw [e, hrM]
    have h := mul_le_mul_of_nonneg_left hru hr0.le
    linarith
  have hnear' : BoundedOuterProb (fun _ => S.μ) fun n ω =>
      max 0 ((max (an n) (Real.sqrt n)⁻¹)⁻¹ ^ 2 *
        (-S.sampleCrit n θ₀ (D θ₀) ω - -S.sampleCrit n (θhat n ω) (D (θhat n ω)) ω)) := by
    refine BoundedOuterProb.of_abs_le (c := 1) (BoundedOuterProb.add hnear horth) ?_
    filter_upwards [han] with n hn ω
    exact abs_max_zero_rate_le hn
  have hcons : ∀ e : ℝ, 0 < e → ∀ᶠ n : ℕ in atTop,
      S.μ {ω | (⊤ : ℝ≥0∞) ≤ ENNReal.ofReal (4 * hellDist (S.model (θhat n ω)) (S.model θ₀))} ≤
        ENNReal.ofReal e := by
    intro e _
    refine Eventually.of_forall fun n => ?_
    have h : {ω | (⊤ : ℝ≥0∞) ≤
        ENNReal.ofReal (4 * hellDist (S.model (θhat n ω)) (S.model θ₀))} = ∅ :=
      eq_empty_of_forall_notMem fun _ hω => ENNReal.ofReal_ne_top (top_le_iff.1 hω)
    rw [h, measure_empty]
    exact zero_le
  -- E2: `rₙ h(θ̂, θ₀) = O*_P(1)`.
  have hR : BoundedOuterProb (fun _ => S.μ) fun n ω =>
      (max (an n) (Real.sqrt n)⁻¹)⁻¹ * hellDist (S.model (θhat n ω)) (S.model θ₀) :=
    EmpiricalProcess.MEstimators.boundedOuterProb_rate_mul_dist_general (fun _ => S.μ)
      (fun n ω θ => -S.sampleCrit n θ (D θ) ω)
      (fun _ _ θ => -popCrit S.P₀ (S.model θ) (S.oracle θ))
      (fun _ _ θ => hellDist (S.model θ) (S.model θ₀)) (fun _ => θ₀)
      (Eventually.of_forall fun _ _ _ => hellDist_nonneg _ _) θhat
      (fun n => (max (an n) (Real.sqrt n)⁻¹)⁻¹) (fun n => Real.sqrt n)
      (fun n δ => (δ + (Real.sqrt n)⁻¹) / 2) (α := 1) (c := c) (C := 2 * K) (η0 := ⊤)
      (by norm_num) hc (by positivity) hr hs hMb hmod hφ hrate hnear' hcons
  -- `max(h, h̃) ≤ (1 + C') h`.
  refine BoundedOuterProb.of_abs_le (c := 1 + C') hR ?_
  filter_upwards [eventually_gt_atTop 0] with n hn ω
  have hM : 0 < max (an n) (Real.sqrt n)⁻¹ := lt_max_of_lt_right (hu n hn)
  have h0 := hellDist_nonneg (S.model (θhat n ω)) (S.model θ₀)
  have h1 := hCθ (θhat n ω)
  have h2 : max (hellDist (S.model (θhat n ω)) (S.model θ₀)) (S.invertedHellDist (θhat n ω) θ₀) ≤
      (1 + C') * hellDist (S.model (θhat n ω)) (S.model θ₀) :=
    max_le (by nlinarith [mul_nonneg hC'0 h0]) (by linarith)
  have h3 : 0 ≤ max (hellDist (S.model (θhat n ω)) (S.model θ₀))
      (S.invertedHellDist (θhat n ω) θ₀) :=
    h0.trans (le_max_left _ _)
  rw [abs_of_nonneg (div_nonneg h3 hM.le), abs_of_nonneg (mul_nonneg (inv_nonneg.2 hM.le) h0),
    div_eq_inv_mul]
  calc (max (an n) (Real.sqrt n)⁻¹)⁻¹ *
        max (hellDist (S.model (θhat n ω)) (S.model θ₀)) (S.invertedHellDist (θhat n ω) θ₀)
      ≤ (max (an n) (Real.sqrt n)⁻¹)⁻¹ * ((1 + C') * hellDist (S.model (θhat n ω)) (S.model θ₀)) :=
        mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 hM.le)
    _ = _ := by ring

/-- **Assumption 3** (PDF p. 25), with `G_n = {θ : h(θ, θ₀) < η_n}`, `η_n √n → ∞`, and one
remainder `R_n = o*_P(n⁻¹)` for both parts: `𝕄_{θ̂}(D̂_{θ̂}) ≤ 𝕄_θ(D̂_θ) + R_n` and the
orthogonality term `≥ −R_n` for every `θ ∈ G_n`. The first is equivalent to the printed
`≤ inf_{G_n} + o*_P(n⁻¹)`; the second is the lower half of the printed `inf_{G_n}[…] = o*_P(n⁻¹)`,
the only half any proof uses. -/
def NearMinOrth (θ₀ : Θ) (D : Θ → 𝒳 → ℝ) (Dhat : ℕ → Ω → Θ → 𝒳 → ℝ) (θhat : ℕ → Ω → Θ) :
    Prop :=
  ∃ η : ℕ → ℝ, Tendsto (fun n => η n * Real.sqrt n) atTop atTop ∧
    ∃ R : ℕ → Ω → ℝ, TendstoZeroOuterProb (fun _ => S.μ) (fun n ω => n * R n ω) ∧
      ∀ n ω θ, hellDist (S.model θ) (S.model θ₀) < η n →
        S.sampleCrit n (θhat n ω) (Dhat n ω (θhat n ω)) ω ≤
            S.sampleCrit n θ (Dhat n ω θ) ω + R n ω ∧
          -R n ω ≤ (S.sampleCrit n (θhat n ω) (Dhat n ω (θhat n ω)) ω -
              S.sampleCrit n θ (Dhat n ω θ) ω) -
            (S.sampleCrit n (θhat n ω) (D (θhat n ω)) ω - S.sampleCrit n θ (D θ) ω)

/-- **Theorem 2** (PDF p. 26): under Assumptions 1–4, `h(θ̂, θ₀) = O*_P(n^{−1/2})`. Of
Assumption 4 only the curvature is used. As in `generator_rate_of_boundedOuterProb`, `hC` and
`hcurv` are the global forms (item 1 of `docs/Deviations.md`; see `invertedHellDist_le_of_local`,
`exists_mul_hellDist_sq_le_popCrit_sub`). -/
theorem generator_rate {κ : ℝ} (hm : GrowingSynthetic S.m κ) (θ₀ : Θ)
    {D : Θ → 𝒳 → ℝ} (hDm : ∀ θ, Measurable (D θ)) (hD : ∀ θ x, D θ x ∈ Set.Icc 0 1)
    (hDae : ∀ θ, D θ =ᵐ[S.P₀ + S.model θ] S.oracle θ)
    (hA1 : S.ParamEntropy D θ₀) {C : ℝ}
    (hC : ∀ θ, S.invertedHellDist θ θ₀ ≤ C * hellDist (S.model θ) (S.model θ₀))
    {c : ℝ} (hc : 0 < c)
    (hcurv : ∀ θ, c * hellDist (S.model θ) (S.model θ₀) ^ 2 ≤
      popCrit S.P₀ (S.model θ) (S.oracle θ) - popCrit S.P₀ (S.model θ₀) (S.oracle θ₀))
    {Dhat : ℕ → Ω → Θ → 𝒳 → ℝ} (hDhat : ∀ n ω θ, IsDisc (Dhat n ω θ))
    {θhat : ℕ → Ω → Θ} (hA3 : S.NearMinOrth θ₀ D Dhat θhat) :
    BoundedOuterProb (fun _ => S.μ) fun n ω =>
      Real.sqrt n * hellDist (S.model (θhat n ω)) (S.model θ₀) := by
  obtain ⟨η, hη, R, hR, hall⟩ := hA3
  have hRb := TendstoZeroOuterProb.boundedOuterProb hR
  -- `η n √n → ∞` makes `η n > 0` eventually, so `θ₀ ∈ G_n`.
  have hη0 : ∀ᶠ n : ℕ in atTop, 0 < η n := by
    filter_upwards [hη.eventually_gt_atTop 0] with n hn
    by_contra h
    have h' := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) (Real.sqrt_nonneg (n : ℝ))
    linarith
  have hG : ∀ᶠ n : ℕ in atTop, hellDist (S.model θ₀) (S.model θ₀) < η n := by
    filter_upwards [hη0] with n hn
    rwa [hellDist_self]
  -- `an n = n^{−1/2}`, so `· / an n ^ 2 = n · ·`.
  have hsq : ∀ n : ℕ, (Real.sqrt n)⁻¹ ^ 2 = (n : ℝ)⁻¹ := fun n => by
    rw [inv_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  have han : ∀ᶠ n : ℕ in atTop, 0 < (Real.sqrt n)⁻¹ := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact inv_pos.2 (Real.sqrt_pos.2 (Nat.cast_pos.2 hn))
  have hnear : BoundedOuterProb (fun _ => S.μ) fun n ω =>
      max 0 ((S.sampleCrit n (θhat n ω) (Dhat n ω (θhat n ω)) ω -
        S.sampleCrit n θ₀ (Dhat n ω θ₀) ω) / (Real.sqrt n)⁻¹ ^ 2) := by
    refine BoundedOuterProb.of_abs_le (c := 1) hRb ?_
    filter_upwards [hG] with n hn ω
    have h := (hall n ω θ₀ hn).1
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rw [hsq, div_inv_eq_mul, one_mul, abs_of_nonneg (le_max_left _ _)]
    refine max_le (abs_nonneg _) (le_trans ?_ (le_abs_self _))
    nlinarith
  have horth : BoundedOuterProb (fun _ => S.μ) fun n ω =>
      max 0 (-((S.sampleCrit n (θhat n ω) (Dhat n ω (θhat n ω)) ω -
          S.sampleCrit n θ₀ (Dhat n ω θ₀) ω) -
        (S.sampleCrit n (θhat n ω) (D (θhat n ω)) ω - S.sampleCrit n θ₀ (D θ₀) ω)) /
          (Real.sqrt n)⁻¹ ^ 2) := by
    refine BoundedOuterProb.of_abs_le (c := 1) hRb ?_
    filter_upwards [hG] with n hn ω
    have h := (hall n ω θ₀ hn).2
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rw [hsq, div_inv_eq_mul, one_mul, abs_of_nonneg (le_max_left _ _)]
    refine max_le (abs_nonneg _) (le_trans ?_ (le_abs_self _))
    nlinarith
  -- Theorem 2′ at `κ_n = n^{−1/2}`, and `h ≤ max h h̃`.
  refine BoundedOuterProb.of_abs_le (c := 1)
    (S.generator_rate_of_boundedOuterProb hm θ₀ hDm hD hDae hA1 hC hc hcurv hDhat han
    hnear horth) ?_
  refine Eventually.of_forall fun n ω => ?_
  have h0 := hellDist_nonneg (S.model (θhat n ω)) (S.model θ₀)
  have hs := Real.sqrt_nonneg (n : ℝ)
  rw [max_self, div_inv_eq_mul, one_mul, abs_of_nonneg (mul_nonneg hs h0),
    abs_of_nonneg (mul_nonneg (h0.trans (le_max_left _ _)) hs), mul_comm (max _ _)]
  exact mul_le_mul_of_nonneg_left (le_max_left _ _) hs

end Setting

end Adversarial
