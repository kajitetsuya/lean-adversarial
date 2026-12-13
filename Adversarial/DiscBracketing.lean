/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/

import Adversarial.PseudoCriterion
import Adversarial.OuterFacts
import EmpiricalProcess.Bracketing.Maximal

/-!
# Brackets for `d_θ` and Lemma S.5 (second part)

Online Appendix, proof of Lemma S.5 (PDF pp. 52–53). `𝒞` is a class of discriminators within
`d_θ`-distance `δ` of `D_θ`; `Dθ` is a version of `D_θ`.

* Brackets for `d_θ`: `DiscBracketAdm` (measurable, `0 ≤ ℓ`, `u ≤ 1`), size `d_θ(u, ℓ)`
  (`discBracketSize`) and `J_[](δ, 𝒞, d_θ)` (`discBracketingIntegral`).
* Bracket transfer: a `d_θ`-bracket `[ℓ, u]` of size `< ε` gives the Bernstein brackets
  `[m^ℓ_{Dθ}, m^u_{Dθ}]` under `P₀` and `[m^{1−u}_{1−Dθ}, m^{1−ℓ}_{1−Dθ}]` under `P_θ`, of size
  `< 2ε`, from `p · K(log((u + p)/(ℓ + p))) ≤ 4 (√u − √ℓ)²` (`mul_bernsteinKernel_log_le`).
  Hence `J_B(2δ, ·) ≤ 2 J` for both classes (`bracketingIntegral_le_of_bracketingNumber_le`).
* `Setting.outerLIntegral_sup_pseudoSampleCrit_le`: for `n, m > 0`,
  `√n (𝕄̃_θ − M̃_θ)(D) = 𝔾_n m^D_{Dθ} + √(n/m) 𝔾_m m^{1−D}_{1−Dθ}` exactly; E4 with radius
  `2δ` bounds each supremum, and the two bounds add up to
  `160 J (1 + √(n/m) + (1 + n/m) J / (2δ²√n))`.
-/

universe u v

namespace Adversarial

open MeasureTheory Set
open scoped ENNReal NNReal
open EmpiricalProcess (outerLIntegral bracketingNumber bracketingIntegral bernsteinKernel
    bernsteinFunSq bernsteinFun BernsteinAdmissible bernsteinBracketSize bBracketingIntegral
    empProc empProcSup outerLIntegral_mono outerLIntegral_add_le outerLIntegral_const_mul_le)
open EmpiricalProcess.MaximumLikelihood (bracketingIntegral_le_of_bracketingNumber_le)

variable {𝒳 : Type v} [MeasurableSpace 𝒳]

/-- Brackets for discriminators: measurable, with `0 ≤ ℓ` and `u ≤ 1`. -/
def DiscBracketAdm (ℓ u : 𝒳 → ℝ) : Prop :=
  Measurable ℓ ∧ Measurable u ∧ (∀ x, 0 ≤ ℓ x) ∧ ∀ x, u x ≤ 1

/-- Bracket size `d_θ(u, ℓ)`, with `Q = P₀ + P_θ`. -/
noncomputable def discBracketSize (Q : Measure 𝒳) (ℓ u : 𝒳 → ℝ) : ℝ≥0∞ :=
  discDistSq Q u ℓ ^ (1 / 2 : ℝ)

/-- `J_[](δ, 𝒞, d_θ)` with admissible brackets `adm`. -/
noncomputable def discBracketingIntegral (Q : Measure 𝒳) (adm : (𝒳 → ℝ) → (𝒳 → ℝ) → Prop)
    (δ : ℝ) (𝒞 : Set (𝒳 → ℝ)) : ℝ≥0∞ :=
  bracketingIntegral adm (discBracketSize Q) δ 𝒞

/-! ### Pointwise and scalar facts -/

/-- `log((a + p)/(2p)) ≤ log((b + p)/(2p))` for `0 ≤ a ≤ b` and `p ≥ 0` (at `p = 0` both sides
are `log 0 = 0`). -/
private theorem log_mix_mono {a b p : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hp : 0 ≤ p) :
    Real.log ((a + p) / (2 * p)) ≤ Real.log ((b + p) / (2 * p)) := by
  rcases hp.eq_or_lt with rfl | hp
  · simp
  · exact Real.log_le_log (div_pos (by linarith) (by positivity))
      (div_le_div_of_nonneg_right (by linarith) (by positivity))

/-- `p · K(log((b + p)/(2p)) − log((a + p)/(2p))) ≤ 4 (√b − √a)²`: for `p > 0` the difference is
`log((b + p)/(a + p))` (PDF p. 53). -/
private theorem mul_bernsteinKernel_mix_sub_le {p a b : ℝ} (hp : 0 ≤ p) (ha : 0 ≤ a)
    (hb : 0 ≤ b) :
    p * bernsteinKernel 1
        (Real.log ((b + p) / (2 * p)) - Real.log ((a + p) / (2 * p))) ≤
      4 * (Real.sqrt b - Real.sqrt a) ^ 2 := by
  rcases hp.eq_or_lt with rfl | hp
  · rw [zero_mul]
    positivity
  have e : Real.log ((b + p) / (2 * p)) - Real.log ((a + p) / (2 * p)) =
      Real.log (p / (p + a) / (p / (p + b))) := by
    rw [← Real.log_div (by positivity) (by positivity)]
    congr 1
    field_simp
    ring
  rw [e, sub_sq_comm]
  exact mul_bernsteinKernel_log_le hp ha hb

/-- Under `μ = p · Q` with `p ≥ 0`: `‖m^b_p − m^a_p‖²_{μ,B} ≤ 4 h(b, a)²` for `a, b ≥ 0`. -/
private theorem bernsteinFunSq_mixLogRatio_sub_le {μ Q : Measure 𝒳} {p a b : 𝒳 → ℝ}
    (hp : Measurable p) (hp0 : ∀ x, 0 ≤ p x) (ha0 : ∀ x, 0 ≤ a x) (hb0 : ∀ x, 0 ≤ b x)
    (e : Q.withDensity (fun x => ENNReal.ofReal (p x)) = μ) :
    bernsteinFunSq μ (mixLogRatio b p - mixLogRatio a p) ≤ 4 * discHellSq Q b a := by
  calc bernsteinFunSq μ (mixLogRatio b p - mixLogRatio a p)
      = ∫⁻ x, ENNReal.ofReal (p x) * ENNReal.ofReal
          (bernsteinKernel 1 (mixLogRatio b p x - mixLogRatio a p x)) ∂Q := by
        rw [bernsteinFunSq, ← e, lintegral_withDensity_eq_lintegral_mul_non_measurable _
          hp.ennreal_ofReal (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
        rfl
    _ ≤ ∫⁻ x, 4 * ENNReal.ofReal ((Real.sqrt (b x) - Real.sqrt (a x)) ^ 2) ∂Q := by
        refine lintegral_mono fun x => ?_
        rw [← ENNReal.ofReal_mul (hp0 x), ← ENNReal.ofReal_ofNat 4,
          ← ENNReal.ofReal_mul (by norm_num)]
        exact ENNReal.ofReal_le_ofReal (mul_bernsteinKernel_mix_sub_le (hp0 x) (ha0 x) (hb0 x))
    _ = 4 * discHellSq Q b a := by
        rw [lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
        rfl

/-- `4^{1/2} = 2` in `ℝ≥0∞`. -/
private theorem four_rpow_half : (4 : ℝ≥0∞) ^ (1 / 2 : ℝ) = 2 := by
  rw [show (4 : ℝ≥0∞) = ENNReal.ofReal (2 ^ 2) by norm_num,
    ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by norm_num), ← Real.sqrt_eq_rpow,
    Real.sqrt_sq (by norm_num), ENNReal.ofReal_ofNat]

/-- `x ≤ 4y` and `y^{1/2} < r` give `x^{1/2} < 2r`. -/
private theorem rpow_half_lt_two_mul {x y : ℝ≥0∞} {r : ℝ} (h : x ≤ 4 * y)
    (hy : y ^ (1 / 2 : ℝ) < ENNReal.ofReal r) : x ^ (1 / 2 : ℝ) < ENNReal.ofReal (2 * r) := by
  have hr : 0 < r := ENNReal.ofReal_pos.1 (lt_of_le_of_lt zero_le hy)
  calc x ^ (1 / 2 : ℝ) ≤ (4 * y) ^ (1 / 2 : ℝ) := ENNReal.rpow_le_rpow h (by norm_num)
    _ = 2 * y ^ (1 / 2 : ℝ) := by rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), four_rpow_half]
    _ < 2 * ENNReal.ofReal r := ENNReal.mul_lt_mul_right (by norm_num) (by norm_num) hy
    _ = ENNReal.ofReal (2 * r) := by rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]

/-- `x ≤ 4y` and `y ≤ r²` give `x^{1/2} ≤ 2r`. -/
theorem rpow_half_le_two_mul {x y : ℝ≥0∞} {r : ℝ} (hr : 0 ≤ r) (h : x ≤ 4 * y)
    (hy : y ≤ ENNReal.ofReal (r ^ 2)) : x ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal (2 * r) := by
  calc x ^ (1 / 2 : ℝ) ≤ (4 * ENNReal.ofReal (r ^ 2)) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow (h.trans (by gcongr)) (by norm_num)
    _ = 2 * ENNReal.ofReal r := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), four_rpow_half,
          ENNReal.ofReal_rpow_of_nonneg (sq_nonneg r) (by norm_num), ← Real.sqrt_eq_rpow,
          Real.sqrt_sq hr]
    _ = ENNReal.ofReal (2 * r) := by rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]

/-! ### Bracket transfer -/

/-- Bracketing numbers compare along a map of brackets that keeps admissibility, order and size
bounds, and covers each member of `F₁` whenever it bracket-covers some member of `F₂`. -/
theorem bracketingNumber_le_of_map {𝒳₁ 𝒳₂ β₁ β₂ : Type*} [Preorder β₁] [Preorder β₂]
    {adm₁ : (𝒳₁ → β₁) → (𝒳₁ → β₁) → Prop} {size₁ : (𝒳₁ → β₁) → (𝒳₁ → β₁) → ℝ≥0∞}
    {adm₂ : (𝒳₂ → β₂) → (𝒳₂ → β₂) → Prop} {size₂ : (𝒳₂ → β₂) → (𝒳₂ → β₂) → ℝ≥0∞}
    {ε₁ ε₂ : ℝ≥0∞} {F₁ : Set (𝒳₁ → β₁)} {F₂ : Set (𝒳₂ → β₂)}
    (φ : (𝒳₂ → β₂) → (𝒳₂ → β₂) → (𝒳₁ → β₁) × (𝒳₁ → β₁))
    (hφ : ∀ ℓ u, adm₂ ℓ u → ℓ ≤ u → size₂ ℓ u < ε₂ →
      adm₁ (φ ℓ u).1 (φ ℓ u).2 ∧ (φ ℓ u).1 ≤ (φ ℓ u).2 ∧ size₁ (φ ℓ u).1 (φ ℓ u).2 < ε₁)
    (hcov : ∀ f ∈ F₁, ∃ g ∈ F₂, ∀ ℓ u, adm₂ ℓ u → ℓ ≤ g → g ≤ u →
      (φ ℓ u).1 ≤ f ∧ f ≤ (φ ℓ u).2) :
    bracketingNumber adm₁ size₁ ε₁ F₁ ≤ bracketingNumber adm₂ size₂ ε₂ F₂ := by
  refine le_iInf₂ fun k hk => ?_
  obtain ⟨b, hb, hcv⟩ := hk
  refine iInf₂_le k ⟨fun i => φ (b i).1 (b i).2,
    ⟨fun i => hφ _ _ (hb i).1 (hb i).2.1 (hb i).2.2, fun f hf => ?_⟩⟩
  obtain ⟨g, hg, hgb⟩ := hcov f hf
  obtain ⟨i, hi₁, hi₂⟩ := hcv g hg
  exact ⟨i, hgb _ _ (hb i).1 hi₁ hi₂⟩

section Transfer

variable {P₀ P : Measure 𝒳} [IsFiniteMeasure P₀] [IsFiniteMeasure P] {q : 𝒳 → ℝ}

/-- A `d_θ`-bracket `[ℓ, u]` of size `< ε` gives the Bernstein bracket `[m^ℓ_q, m^u_q]` of size
`< 2ε` (PDF p. 53). -/
private theorem bracketingNumber_mixLogRatio_le
    (hqm : Measurable q) (hq : ∀ x, q x ∈ Set.Icc 0 1) (hqae : q =ᵐ[P₀ + P] oracleDisc P₀ P)
    (𝒞 : Set (𝒳 → ℝ)) (ε : ℝ) :
    bracketingNumber (BernsteinAdmissible P₀)
        (bernsteinBracketSize P₀) (ENNReal.ofReal (2 * ε))
        ((fun D => mixLogRatio D q) '' 𝒞) ≤
      bracketingNumber DiscBracketAdm (discBracketSize (P₀ + P)) (ENNReal.ofReal ε) 𝒞 := by
  have e := withDensity_of_ae_eq_oracleDisc hqae
  have hfin : ∀ D : 𝒳 → ℝ, Measurable D → (∀ x, D x ∈ Set.Icc 0 1) →
      bernsteinFun P₀ (mixLogRatio D q) < ∞ := fun D hDm hD =>
    ENNReal.rpow_lt_top_of_nonneg (by norm_num) (ne_top_of_le_ne_top
      (ENNReal.mul_ne_top ENNReal.ofNat_ne_top
        (ne_top_of_le_ne_top (discDistSq_ne_top hD hq) le_self_add))
      (bernsteinFunSq_mixLogRatio_le hqm hq hqae hDm fun x => (hD x).1))
  refine bracketingNumber_le_of_map (fun ℓ u => (mixLogRatio ℓ q, mixLogRatio u q)) ?_ ?_
  · rintro ℓ u ⟨hℓm, hum, hℓ0, hu1⟩ hℓu hsize
    have hℓ : ∀ x, ℓ x ∈ Set.Icc 0 1 := fun x => ⟨hℓ0 x, (hℓu x).trans (hu1 x)⟩
    have hu : ∀ x, u x ∈ Set.Icc 0 1 := fun x => ⟨(hℓ0 x).trans (hℓu x), hu1 x⟩
    refine ⟨⟨measurable_mixLogRatio hℓm hqm, measurable_mixLogRatio hum hqm,
      hfin ℓ hℓm hℓ, hfin u hum hu⟩, fun x => log_mix_mono (hℓ0 x) (hℓu x) (hq x).1,
      rpow_half_lt_two_mul ?_ hsize⟩
    calc bernsteinFunSq P₀ (mixLogRatio u q - mixLogRatio ℓ q)
        ≤ 4 * discHellSq (P₀ + P) u ℓ :=
          bernsteinFunSq_mixLogRatio_sub_le hqm (fun x => (hq x).1) hℓ0 (fun x => (hu x).1) e
      _ ≤ 4 * discDistSq (P₀ + P) u ℓ := by
          gcongr
          exact le_self_add
  · rintro f ⟨D, hD, rfl⟩
    exact ⟨D, hD, fun ℓ u hadm hℓD hDu =>
      ⟨fun x => log_mix_mono (hadm.2.2.1 x) (hℓD x) (hq x).1,
        fun x => log_mix_mono ((hadm.2.2.1 x).trans (hℓD x)) (hDu x) (hq x).1⟩⟩

/-- A `d_θ`-bracket `[ℓ, u]` of size `< ε` gives the Bernstein bracket
`[m^{1−u}_{1−q}, m^{1−ℓ}_{1−q}]` of size `< 2ε`. -/
private theorem bracketingNumber_mixLogRatio_one_sub_le
    (hqm : Measurable q) (hq : ∀ x, q x ∈ Set.Icc 0 1) (hqae : q =ᵐ[P₀ + P] oracleDisc P₀ P)
    (𝒞 : Set (𝒳 → ℝ)) (ε : ℝ) :
    bracketingNumber (BernsteinAdmissible P)
        (bernsteinBracketSize P) (ENNReal.ofReal (2 * ε))
        ((fun D => mixLogRatio (fun y => 1 - D y) (fun y => 1 - q y)) '' 𝒞) ≤
      bracketingNumber DiscBracketAdm (discBracketSize (P₀ + P)) (ENNReal.ofReal ε) 𝒞 := by
  have e := withDensity_one_sub_of_ae_eq_oracleDisc hqae
  have hq1 : ∀ x, 0 ≤ 1 - q x := fun x => sub_nonneg.2 (hq x).2
  have hfin : ∀ D : 𝒳 → ℝ, Measurable D → (∀ x, D x ∈ Set.Icc 0 1) →
      bernsteinFun P (mixLogRatio (fun y => 1 - D y) (fun y => 1 - q y)) < ∞ :=
    fun D hDm hD =>
    ENNReal.rpow_lt_top_of_nonneg (by norm_num) (ne_top_of_le_ne_top
      (ENNReal.mul_ne_top ENNReal.ofNat_ne_top
        (ne_top_of_le_ne_top (discDistSq_ne_top hD hq) le_add_self))
      (bernsteinFunSq_mixLogRatio_one_sub_le hqm hq hqae hDm fun x => (hD x).2))
  refine bracketingNumber_le_of_map (fun ℓ u => (mixLogRatio (fun y => 1 - u y)
    (fun y => 1 - q y), mixLogRatio (fun y => 1 - ℓ y) (fun y => 1 - q y))) ?_ ?_
  · rintro ℓ u ⟨hℓm, hum, hℓ0, hu1⟩ hℓu hsize
    have hℓ : ∀ x, ℓ x ∈ Set.Icc 0 1 := fun x => ⟨hℓ0 x, (hℓu x).trans (hu1 x)⟩
    have hu : ∀ x, u x ∈ Set.Icc 0 1 := fun x => ⟨(hℓ0 x).trans (hℓu x), hu1 x⟩
    refine ⟨⟨measurable_mixLogRatio (measurable_const.sub hum) (measurable_const.sub hqm),
      measurable_mixLogRatio (measurable_const.sub hℓm) (measurable_const.sub hqm),
      hfin u hum hu, hfin ℓ hℓm hℓ⟩,
      fun x => log_mix_mono (sub_nonneg.2 (hu1 x)) (by linarith [hℓu x]) (hq1 x),
      rpow_half_lt_two_mul ?_ hsize⟩
    calc bernsteinFunSq P (mixLogRatio (fun y => 1 - ℓ y) (fun y => 1 - q y) -
          mixLogRatio (fun y => 1 - u y) (fun y => 1 - q y))
        ≤ 4 * discHellSq (P₀ + P) (fun y => 1 - ℓ y) (fun y => 1 - u y) :=
          bernsteinFunSq_mixLogRatio_sub_le (measurable_const.sub hqm) hq1
            (fun x => sub_nonneg.2 (hu1 x)) (fun x => sub_nonneg.2 (hℓ x).2) e
      _ ≤ 4 * discDistSq (P₀ + P) u ℓ := by
          rw [discHellSq_comm]
          gcongr
          exact le_add_self
  · rintro f ⟨D, hD, rfl⟩
    refine ⟨D, hD, fun ℓ u hadm hℓD hDu =>
      ⟨fun x => log_mix_mono (sub_nonneg.2 (hadm.2.2.2 x)) (by linarith [hDu x]) (hq1 x),
        fun x => log_mix_mono (sub_nonneg.2 ((hDu x).trans (hadm.2.2.2 x)))
          (by linarith [hℓD x]) (hq1 x)⟩⟩

end Transfer

/-! ### Lemma S.5, second inequality -/

/-- `√n (𝕄̃ − M̃) = 𝔾_n f + √(n/m) 𝔾_m g`, as an identity of sums. -/
theorem sqrt_mul_twoSampleMean_sub_eq {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (x : Fin n → ℝ)
    (y : Fin m → ℝ) (a b : ℝ) :
    Real.sqrt n * ((n : ℝ)⁻¹ * ∑ i, x i + (m : ℝ)⁻¹ * ∑ j, y j - (a + b)) =
      (Real.sqrt n)⁻¹ * ∑ i, (x i - a) +
        Real.sqrt ((n : ℝ) / m) * ((Real.sqrt m)⁻¹ * ∑ j, (y j - b)) := by
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  rw [Real.sqrt_div (Nat.cast_nonneg _)]
  have hs := Real.sq_sqrt (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  have ht := Real.sq_sqrt (Nat.cast_nonneg m : (0 : ℝ) ≤ m)
  have hs0 : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hn)
  have ht0 : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hm)
  generalize Real.sqrt (n : ℝ) = s at hs hs0 ⊢
  generalize Real.sqrt (m : ℝ) = t at ht ht0 ⊢
  rw [← hs, ← ht]
  field_simp
  ring

/-- The final bound, with `J` the `d_θ`-bracketing integral. -/
private theorem final_bound {J : ℝ≥0∞} {δ : ℝ} (hδ : 0 < δ) {n m : ℕ} (hn : 0 < n)
    (hm : 0 < m) :
    ((80 : ℝ≥0) : ℝ≥0∞) * (ENNReal.ofReal 2 * J) *
        (1 + ENNReal.ofReal 2 * J / ENNReal.ofReal ((2 * δ) ^ 2 * Real.sqrt n)) +
      ENNReal.ofReal (Real.sqrt ((n : ℝ) / m)) * (((80 : ℝ≥0) : ℝ≥0∞) * (ENNReal.ofReal 2 * J) *
        (1 + ENNReal.ofReal 2 * J / ENNReal.ofReal ((2 * δ) ^ 2 * Real.sqrt m))) ≤
      160 * J * (1 + ENNReal.ofReal (Real.sqrt ((n : ℝ) / m)) +
        (1 + ENNReal.ofReal ((n : ℝ) / m)) * J / ENNReal.ofReal (2 * δ ^ 2 * Real.sqrt n)) := by
  rcases eq_or_ne J ⊤ with rfl | hJ
  · have h : (1 + ENNReal.ofReal (Real.sqrt ((n : ℝ) / m)) + (1 + ENNReal.ofReal ((n : ℝ) / m)) *
        ⊤ / ENNReal.ofReal (2 * δ ^ 2 * Real.sqrt n)) ≠ 0 :=
      ne_of_gt (lt_of_lt_of_le one_pos (le_self_add.trans le_self_add))
    have e : (160 : ℝ≥0∞) * ⊤ * (1 + ENNReal.ofReal (Real.sqrt ((n : ℝ) / m)) +
        (1 + ENNReal.ofReal ((n : ℝ) / m)) * ⊤ / ENNReal.ofReal (2 * δ ^ 2 * Real.sqrt n)) = ⊤ := by
      rw [ENNReal.mul_top (by norm_num), ENNReal.top_mul h]
    rw [e]
    exact le_top
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hsn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hn'
  have hsm : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.2 hm'
  rw [← ENNReal.ofReal_toReal hJ]
  have hj : 0 ≤ J.toReal := ENNReal.toReal_nonneg
  generalize J.toReal = j at hj ⊢
  have key : 80 * (2 * j) * (1 + 2 * j / ((2 * δ) ^ 2 * Real.sqrt n)) +
      Real.sqrt ((n : ℝ) / m) * (80 * (2 * j) * (1 + 2 * j / ((2 * δ) ^ 2 * Real.sqrt m))) =
      160 * j * (1 + Real.sqrt ((n : ℝ) / m) +
        (1 + (n : ℝ) / m) * j / (2 * δ ^ 2 * Real.sqrt n)) := by
    rw [Real.sqrt_div hn'.le]
    have hs := Real.sq_sqrt hn'.le
    have ht := Real.sq_sqrt hm'.le
    generalize Real.sqrt (n : ℝ) = s at hs hsn ⊢
    generalize Real.sqrt (m : ℝ) = t at ht hsm ⊢
    rw [← hs, ← ht]
    field_simp
    ring
  have key' := ENNReal.ofReal_le_ofReal key.le
  simp (disch := positivity) only [ENNReal.ofReal_add, ENNReal.ofReal_mul,
    ENNReal.ofReal_div_of_pos, ENNReal.ofReal_one, ENNReal.ofReal_ofNat, ENNReal.coe_ofNat]
    at key' ⊢
  exact key'

namespace Setting

variable {Ω : Type u} {𝒵 Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒵]
  (S : Setting Ω 𝒳 𝒵 Θ)

/-- **Lemma S.5**, second inequality, for any class `𝒞` of discriminators within `d_θ`-distance
`δ` of `D_θ`; `J = J_[](δ, 𝒞, d_θ)`. -/
theorem outerLIntegral_sup_pseudoSampleCrit_le (θ : Θ) {Dθ : 𝒳 → ℝ} (hDθm : Measurable Dθ)
    (hDθ : ∀ x, Dθ x ∈ Set.Icc 0 1) (hDθae : Dθ =ᵐ[S.P₀ + S.model θ] S.oracle θ)
    {𝒞 : Set (𝒳 → ℝ)} {δ : ℝ} (hδ : 0 < δ)
    (h𝒞 : ∀ D ∈ 𝒞, IsDisc D ∧
      discDistSq (S.P₀ + S.model θ) D (S.oracle θ) ≤ ENNReal.ofReal (δ ^ 2))
    {n : ℕ} (hn : 0 < n) (hmn : 0 < S.m n) :
    outerLIntegral S.μ (fun ω => ⨆ D ∈ 𝒞, ENNReal.ofReal (Real.sqrt n *
        |S.pseudoSampleCrit n θ Dθ D ω - pseudoPopCrit S.P₀ (S.model θ) Dθ D|)) ≤
      160 * discBracketingIntegral (S.P₀ + S.model θ) DiscBracketAdm δ 𝒞 *
        (1 + ENNReal.ofReal (Real.sqrt ((n : ℝ) / S.m n)) +
          (1 + ENNReal.ofReal ((n : ℝ) / S.m n)) *
            discBracketingIntegral (S.P₀ + S.model θ) DiscBracketAdm δ 𝒞 /
              ENNReal.ofReal (2 * δ ^ 2 * Real.sqrt n)) := by
  set J := discBracketingIntegral (S.P₀ + S.model θ) DiscBracketAdm δ 𝒞 with hJ
  set F₁ : Set (𝒳 → ℝ) := (fun D => mixLogRatio D Dθ) '' 𝒞 with hF₁
  set F₂ : Set (𝒳 → ℝ) :=
    (fun D => mixLogRatio (fun y => 1 - D y) (fun y => 1 - Dθ y)) '' 𝒞 with hF₂
  set c := ENNReal.ofReal (Real.sqrt ((n : ℝ) / S.m n)) with hc
  -- Pointwise: the supremum is at most `‖𝔾_n‖_{F₁} + √(n/m) ‖𝔾_m‖_{F₂}`.
  have hpt : ∀ ω, (⨆ D ∈ 𝒞, ENNReal.ofReal (Real.sqrt n *
      |S.pseudoSampleCrit n θ Dθ D ω - pseudoPopCrit S.P₀ (S.model θ) Dθ D|)) ≤
      empProcSup S.P₀ F₁ (fun i : Fin n => S.X i ω) +
        c * empProcSup (S.model θ) F₂ (fun j : Fin (S.m n) => S.T θ (S.Z j ω)) := by
    intro ω
    refine iSup₂_le fun D hD => ?_
    set E := empProc S.P₀ (mixLogRatio D Dθ) (fun i : Fin n => S.X i ω)
    set G := empProc (S.model θ) (mixLogRatio (fun y => 1 - D y) (fun y => 1 - Dθ y))
      (fun j : Fin (S.m n) => S.T θ (S.Z j ω))
    have key : Real.sqrt n *
        |S.pseudoSampleCrit n θ Dθ D ω - pseudoPopCrit S.P₀ (S.model θ) Dθ D| ≤
        |E| + Real.sqrt ((n : ℝ) / S.m n) * |G| := by
      calc Real.sqrt n *
            |S.pseudoSampleCrit n θ Dθ D ω - pseudoPopCrit S.P₀ (S.model θ) Dθ D|
          = |Real.sqrt n *
            (S.pseudoSampleCrit n θ Dθ D ω - pseudoPopCrit S.P₀ (S.model θ) Dθ D)| := by
            rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        _ = |E + Real.sqrt ((n : ℝ) / S.m n) * G| := by
            rw [pseudoSampleCrit, pseudoPopCrit, sqrt_mul_twoSampleMean_sub_eq hn hmn]
            rfl
        _ ≤ |E| + |Real.sqrt ((n : ℝ) / S.m n) * G| := abs_add_le _ _
        _ = |E| + Real.sqrt ((n : ℝ) / S.m n) * |G| := by
            rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    calc ENNReal.ofReal (Real.sqrt n *
          |S.pseudoSampleCrit n θ Dθ D ω - pseudoPopCrit S.P₀ (S.model θ) Dθ D|)
        ≤ ENNReal.ofReal (|E| + Real.sqrt ((n : ℝ) / S.m n) * |G|) :=
          ENNReal.ofReal_le_ofReal key
      _ = ENNReal.ofReal |E| + c * ENNReal.ofReal |G| := by
          rw [ENNReal.ofReal_add (abs_nonneg _) (by positivity),
            ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
      _ ≤ empProcSup S.P₀ F₁ (fun i : Fin n => S.X i ω) +
            c * empProcSup (S.model θ) F₂ (fun j : Fin (S.m n) => S.T θ (S.Z j ω)) := by
          gcongr
          · exact le_iSup₂_of_le (f := fun f (_ : f ∈ F₁) => ENNReal.ofReal
              |empProc S.P₀ f (fun i : Fin n => S.X i ω)|) _
              (mem_image_of_mem _ hD) le_rfl
          · exact le_iSup₂_of_le (f := fun f (_ : f ∈ F₂) => ENNReal.ofReal
              |empProc (S.model θ) f (fun j : Fin (S.m n) => S.T θ (S.Z j ω))|) _
              (mem_image_of_mem _ hD) le_rfl
  -- Each class lies in the Bernstein ball of radius `2δ`.
  have hB₁ : ∀ f ∈ F₁, Measurable f ∧ bernsteinFun S.P₀ f ≤ ENNReal.ofReal (2 * δ) := by
    rintro f ⟨D, hD, rfl⟩
    obtain ⟨hDd, hDδ⟩ := h𝒞 D hD
    rw [← discDistSq_congr_ae hDθae D] at hDδ
    refine ⟨measurable_mixLogRatio hDd.1 hDθm, rpow_half_le_two_mul hδ.le ?_ hDδ⟩
    calc bernsteinFunSq S.P₀ (mixLogRatio D Dθ)
        ≤ 4 * discHellSq (S.P₀ + S.model θ) D Dθ :=
          bernsteinFunSq_mixLogRatio_le hDθm hDθ hDθae hDd.1 fun x => (hDd.2 x).1.le
      _ ≤ 4 * discDistSq (S.P₀ + S.model θ) D Dθ := by
          gcongr
          exact le_self_add
  have hB₂ : ∀ f ∈ F₂, Measurable f ∧
      bernsteinFun (S.model θ) f ≤ ENNReal.ofReal (2 * δ) := by
    rintro f ⟨D, hD, rfl⟩
    obtain ⟨hDd, hDδ⟩ := h𝒞 D hD
    rw [← discDistSq_congr_ae hDθae D] at hDδ
    refine ⟨measurable_mixLogRatio (measurable_const.sub hDd.1)
      (measurable_const.sub hDθm), rpow_half_le_two_mul hδ.le ?_ hDδ⟩
    calc bernsteinFunSq (S.model θ)
          (mixLogRatio (fun y => 1 - D y) (fun y => 1 - Dθ y))
        ≤ 4 * discHellSq (S.P₀ + S.model θ) (fun y => 1 - D y) (fun y => 1 - Dθ y) :=
          bernsteinFunSq_mixLogRatio_one_sub_le hDθm hDθ hDθae hDd.1
            fun x => (hDd.2 x).2.le
      _ ≤ 4 * discDistSq (S.P₀ + S.model θ) D Dθ := by
          gcongr
          exact le_add_self
  -- E4 on the actual and on the synthetic sample.
  have h2δ : (0 : ℝ) < 2 * δ := by positivity
  have hE₁ := EmpiricalProcess.outerLIntegral_sample_empProcSup_le S.measurable_X S.indep_X
    S.law_X F₁ hn h2δ hB₁
  have hE₂ := EmpiricalProcess.outerLIntegral_sample_empProcSup_le (X := fun j ω => S.T θ (S.Z j ω))
    (fun j => (S.measurable_T θ).comp (S.measurable_Z j)) (S.iIndepFun_synthetic θ)
    (S.law_synthetic θ) F₂ hmn h2δ hB₂
  -- Bracket transfer: `J_B(2δ, F_i) ≤ 2 J`.
  have hJ₁ : bBracketingIntegral S.P₀ (2 * δ) F₁ ≤ ENNReal.ofReal 2 * J :=
    bracketingIntegral_le_of_bracketingNumber_le two_pos (t := δ) fun ε _ =>
      bracketingNumber_mixLogRatio_le hDθm hDθ hDθae 𝒞 ε
  have hJ₂ : bBracketingIntegral (S.model θ) (2 * δ) F₂ ≤ ENNReal.ofReal 2 * J :=
    bracketingIntegral_le_of_bracketingNumber_le two_pos (t := δ) fun ε _ =>
      bracketingNumber_mixLogRatio_one_sub_le hDθm hDθ hDθae 𝒞 ε
  calc outerLIntegral S.μ (fun ω => ⨆ D ∈ 𝒞, ENNReal.ofReal (Real.sqrt n *
        |S.pseudoSampleCrit n θ Dθ D ω - pseudoPopCrit S.P₀ (S.model θ) Dθ D|))
      ≤ outerLIntegral S.μ (fun ω =>
          empProcSup S.P₀ F₁ (fun i : Fin n => S.X i ω) +
          c * empProcSup (S.model θ) F₂ (fun j : Fin (S.m n) => S.T θ (S.Z j ω))) :=
        outerLIntegral_mono hpt
    _ ≤ outerLIntegral S.μ (fun ω =>
          empProcSup S.P₀ F₁ (fun i : Fin n => S.X i ω)) +
        outerLIntegral S.μ (fun ω =>
          c * empProcSup (S.model θ) F₂ (fun j : Fin (S.m n) => S.T θ (S.Z j ω))) :=
        outerLIntegral_add_le _ _
    _ ≤ outerLIntegral S.μ (fun ω =>
          empProcSup S.P₀ F₁ (fun i : Fin n => S.X i ω)) +
        c * outerLIntegral S.μ (fun ω =>
          empProcSup (S.model θ) F₂ (fun j : Fin (S.m n) => S.T θ (S.Z j ω))) :=
        add_le_add le_rfl (outerLIntegral_const_mul_le _ _)
    _ ≤ ((80 : ℝ≥0) : ℝ≥0∞) * bBracketingIntegral S.P₀ (2 * δ) F₁ *
          (1 + bBracketingIntegral S.P₀ (2 * δ) F₁ /
            ENNReal.ofReal ((2 * δ) ^ 2 * Real.sqrt n)) +
        c * (((80 : ℝ≥0) : ℝ≥0∞) * bBracketingIntegral (S.model θ) (2 * δ) F₂ *
          (1 + bBracketingIntegral (S.model θ) (2 * δ) F₂ /
            ENNReal.ofReal ((2 * δ) ^ 2 * Real.sqrt (S.m n)))) :=
        add_le_add hE₁ (mul_le_mul_of_nonneg_left hE₂ zero_le)
    _ ≤ ((80 : ℝ≥0) : ℝ≥0∞) * (ENNReal.ofReal 2 * J) *
          (1 + ENNReal.ofReal 2 * J / ENNReal.ofReal ((2 * δ) ^ 2 * Real.sqrt n)) +
        c * (((80 : ℝ≥0) : ℝ≥0∞) * (ENNReal.ofReal 2 * J) *
          (1 + ENNReal.ofReal 2 * J / ENNReal.ofReal ((2 * δ) ^ 2 * Real.sqrt (S.m n)))) := by
        gcongr
    _ ≤ _ := final_bound hδ hn hmn

end Setting

end Adversarial
