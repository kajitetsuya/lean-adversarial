/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/

import Adversarial.DiscriminatorRate
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import EmpiricalProcess.Bracketing.PowerMajorant

/-!
# Brackets of a class Lipschitz in a bounded parameter

Core of Lemma S.6 (Online Appendix, PDF p. 61). A `[0, 1]`-valued class `{f w : |w i| ≤ C}`
with `|f w − f w'| ≤ A ‖w − w'‖ G` is covered by the clipped brackets
`[max 0 (f c − ArG), min 1 (f c + ArG)]` around the centres `c` of a grid of mesh `2r` in the
cube `[−C, C]^ι`. Each has `d_θ(u, ℓ)² ≤ 2 Q(u − ℓ) ≤ 4Ar·QG` (`discDistSq_le_two_integral`).

A bracketing bound `(⌈a/η²⌉₊ + 1)^s` gives `J_[](δ) ≤ J̄(δ) = δ(φ(δ) + √(2s))` with
`φ(δ) = √(1 + s log(a/δ² + 2))` (`discBracketingIntegral_le_entropyMajorant`), and with the rate
condition of the proof of Proposition S.3 (PDF p. 58) Assumption S.1
(`Setting.sieveEntropy_of_bracketingNumber_le`, with `α = 1`).

The bound `J_[] ≤ J̄` itself is `bracketingIntegral_le_entropyMajorant`, for any bracket size, and
`tendsto_entropyMajorant_zero` shows `J̄(δ) → 0`. The cell lemma `exists_abs_sub_center_le` is
public and is shared with `RemEntropy.lean`.
-/

universe u v

namespace Adversarial

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
open EmpiricalProcess (bracketingNumber bracketingIntegral
    bracketingNumber_mono_set bracketingIntegral_le_powerMajorant)

/-- `(√b − √a)² ≤ b − a` for `0 ≤ a ≤ b`. -/
private theorem sqrt_sub_sqrt_sq_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (Real.sqrt b - Real.sqrt a) ^ 2 ≤ b - a := by
  have h1 := Real.sqrt_le_sqrt hab
  have h2 := Real.sq_sqrt ha
  have h3 := Real.sq_sqrt (ha.trans hab)
  nlinarith [mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg a)]

/-- For `0 ≤ ℓ ≤ u ≤ 1` with `u − ℓ` integrable, `d_θ(u, ℓ)² ≤ 2 Q(u − ℓ)`. -/
private theorem discDistSq_le_two_integral {𝒳 : Type*} [MeasurableSpace 𝒳] {Q : Measure 𝒳}
    {ℓ u : 𝒳 → ℝ} (hℓ : ∀ x, 0 ≤ ℓ x) (hℓu : ∀ x, ℓ x ≤ u x) (hu : ∀ x, u x ≤ 1)
    (hi : Integrable (fun x => u x - ℓ x) Q) :
    discDistSq Q u ℓ ≤ ENNReal.ofReal (2 * ∫ x, (u x - ℓ x) ∂Q) := by
  have hI : ENNReal.ofReal (∫ x, (u x - ℓ x) ∂Q) = ∫⁻ x, ENNReal.ofReal (u x - ℓ x) ∂Q :=
    ofReal_integral_eq_lintegral_ofReal hi
      (Filter.Eventually.of_forall fun x => sub_nonneg.2 (hℓu x))
  have h1 : discHellSq Q u ℓ ≤ ∫⁻ x, ENNReal.ofReal (u x - ℓ x) ∂Q :=
    lintegral_mono fun x => ENNReal.ofReal_le_ofReal (sqrt_sub_sqrt_sq_le (hℓ x) (hℓu x))
  have h2 : discHellSq Q (fun x => 1 - u x) (fun x => 1 - ℓ x) ≤
      ∫⁻ x, ENNReal.ofReal (u x - ℓ x) ∂Q := by
    refine lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_
    rw [sub_sq_comm]
    have := sqrt_sub_sqrt_sq_le (sub_nonneg.2 (hu x)) (sub_le_sub_left (hℓu x) 1)
    linarith
  have h0 : 0 ≤ ∫ x, (u x - ℓ x) ∂Q := integral_nonneg fun x => sub_nonneg.2 (hℓu x)
  calc discDistSq Q u ℓ ≤ ∫⁻ x, ENNReal.ofReal (u x - ℓ x) ∂Q +
        ∫⁻ x, ENNReal.ofReal (u x - ℓ x) ∂Q := add_le_add h1 h2
    _ = ENNReal.ofReal (2 * ∫ x, (u x - ℓ x) ∂Q) := by
        rw [← hI, ← ENNReal.ofReal_add h0 h0, two_mul]

/-- The centres `−C + (2k + 1)r`, `k < N`, with `C = Nr`, cover `[−C, C]` by intervals of
half-width `r`. -/
theorem exists_abs_sub_center_le {C r t : ℝ} {N : ℕ} (hN : 0 < N) (hr : 0 ≤ r) (hCr : C = N * r)
    (ht : |t| ≤ C) : ∃ k : Fin N, |t - (-C + (2 * (k : ℝ) + 1) * r)| ≤ r := by
  rcases hr.eq_or_lt with rfl | hr
  · refine ⟨⟨0, hN⟩, ?_⟩
    have hC : C = 0 := by simpa using hCr
    have : t = 0 := abs_nonpos_iff.1 (hC ▸ ht)
    simp [this, hC]
  set s := (t + C) / (2 * r) with hs
  have hts : s * (2 * r) = t + C := by rw [hs]; field_simp
  have hs0 : 0 ≤ s := div_nonneg (by linarith [neg_abs_le t]) (by positivity)
  have hsN : s ≤ N := by
    rw [hs, div_le_iff₀ (by positivity)]
    nlinarith [le_abs_self t]
  refine ⟨⟨min ⌊s⌋₊ (N - 1), lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hN one_pos)⟩, ?_⟩
  have hk1 : ((min ⌊s⌋₊ (N - 1) : ℕ) : ℝ) ≤ s :=
    (Nat.cast_le.2 (min_le_left _ _)).trans (Nat.floor_le hs0)
  have hk2 : s ≤ ((min ⌊s⌋₊ (N - 1) : ℕ) : ℝ) + 1 := by
    rcases le_total ⌊s⌋₊ (N - 1) with h | h
    · rw [min_eq_left h]
      exact (Nat.lt_floor_add_one s).le
    · rw [min_eq_right h, Nat.cast_sub (Nat.one_le_of_lt hN)]
      push_cast
      linarith
  simp only
  rw [abs_le]
  constructor <;> nlinarith [mul_le_mul_of_nonneg_right hk1 (by positivity : (0 : ℝ) ≤ 2 * r),
    mul_le_mul_of_nonneg_right hk2 (by positivity : (0 : ℝ) ≤ 2 * r)]

/-- A `[0, 1]`-valued class, Lipschitz in a parameter in the cube `[−C, C]^ι`, has at most
`(⌈8ACQG/η²⌉₊ + 1)^|ι|` brackets of `d_θ`-size `η` (the core of Lemma S.6, PDF p. 61). -/
theorem bracketingNumber_le_of_lipschitzParam {𝒳 ι : Type*} [MeasurableSpace 𝒳] [Fintype ι]
    (Q : Measure 𝒳) {f : (ι → ℝ) → 𝒳 → ℝ} (hfm : ∀ w, Measurable (f w))
    (hf : ∀ w x, f w x ∈ Set.Icc 0 1) {C A : ℝ} (hC : 0 ≤ C) (hA : 0 ≤ A) {G : 𝒳 → ℝ}
    (hGm : Measurable G) (hG : ∀ x, 0 ≤ G x) (hGi : Integrable G Q)
    (hlip : ∀ w w', (∀ i, |w i| ≤ C) → (∀ i, |w' i| ≤ C) → ∀ x,
      |f w x - f w' x| ≤ A * ‖w - w'‖ * G x)
    {η : ℝ} (hη : 0 < η) :
    bracketingNumber DiscBracketAdm (discBracketSize Q) (ENNReal.ofReal η)
        (f '' {w | ∀ i, |w i| ≤ C}) ≤
      ((⌈8 * A * C * (∫ x, G x ∂Q) / η ^ 2⌉₊ + 1) ^ Fintype.card ι : ℕ) := by
  classical
  set I := ∫ x, G x ∂Q with hI
  set N := ⌈8 * A * C * I / η ^ 2⌉₊ + 1 with hN
  have hNpos : 0 < N := Nat.succ_pos _
  have hNr : (0 : ℝ) < N := Nat.cast_pos.2 hNpos
  set r := C / N with hr
  have hr0 : 0 ≤ r := div_nonneg hC hNr.le
  have hCr : C = N * r := by rw [hr]; field_simp
  have hI0 : 0 ≤ I := integral_nonneg hG
  -- the bracket half-width `ArG` and the size bound `4Ar·QG < η²`
  have hd : ∀ x, 0 ≤ A * r * G x := fun x => mul_nonneg (mul_nonneg hA hr0) (hG x)
  have hsmall : 2 * (2 * A * r * I) < η ^ 2 := by
    have hX := Nat.le_ceil (8 * A * C * I / η ^ 2)
    have hX' : 8 * A * C * I / η ^ 2 < N := by rw [hN]; push_cast; linarith
    rw [div_lt_iff₀ (by positivity)] at hX'
    have h8 : 0 ≤ 8 * A * C * I := by positivity
    rw [show 2 * (2 * A * r * I) = 4 * A * C * I / N by rw [hr]; ring,
      div_lt_iff₀ hNr]
    nlinarith
  -- the grid cells, indexed by `ι → Fin N`
  have hcard : Fintype.card (ι → Fin N) = N ^ Fintype.card ι := by simp
  let e : (ι → Fin N) ≃ Fin (N ^ Fintype.card ι) := Fintype.equivFinOfCardEq hcard
  let c : (ι → Fin N) → ι → ℝ := fun k j => -C + (2 * (k j : ℝ) + 1) * r
  have hc : ∀ k j, |c k j| ≤ C := by
    intro k j
    have hk : (k j : ℝ) + 1 ≤ N := by exact_mod_cast (k j).isLt
    have hk0 : (0 : ℝ) ≤ k j := Nat.cast_nonneg _
    rw [abs_le]
    constructor <;> nlinarith
  let b : Fin (N ^ Fintype.card ι) → (𝒳 → ℝ) × (𝒳 → ℝ) := fun i =>
    (fun x => max 0 (f (c (e.symm i)) x - A * r * G x),
      fun x => min 1 (f (c (e.symm i)) x + A * r * G x))
  refine iInf₂_le (N ^ Fintype.card ι) ⟨b, fun i => ⟨?_, ?_, ?_⟩, ?_⟩
  · exact ⟨measurable_const.max ((hfm _).sub (measurable_const.mul hGm)),
      measurable_const.min ((hfm _).add (measurable_const.mul hGm)),
      fun x => le_max_left _ _, fun x => min_le_left _ _⟩
  · intro x
    have := hf (c (e.symm i)) x
    exact max_le (le_min zero_le_one (by linarith [hd x, this.1]))
      (le_min (by linarith [hd x, this.2]) (by linarith [hd x]))
  · -- size: `d_θ(u, ℓ)² ≤ 2 Q(u − ℓ) ≤ 4Ar·QG < η²`
    have hle : ∀ x, (b i).2 x - (b i).1 x ≤ 2 * (A * r * G x) := fun x => by
      have h1 := min_le_right (1 : ℝ) (f (c (e.symm i)) x + A * r * G x)
      have h2 := le_max_right (0 : ℝ) (f (c (e.symm i)) x - A * r * G x)
      dsimp only [b]
      linarith
    have hord : ∀ x, (b i).1 x ≤ (b i).2 x := fun x => by
      have := hf (c (e.symm i)) x
      exact max_le (le_min zero_le_one (by linarith [hd x, this.1]))
        (le_min (by linarith [hd x, this.2]) (by linarith [hd x]))
    have hmeas : Measurable fun x => (b i).2 x - (b i).1 x :=
      (measurable_const.min ((hfm _).add (measurable_const.mul hGm))).sub
        (measurable_const.max ((hfm _).sub (measurable_const.mul hGm)))
    have hbound : Integrable (fun x => 2 * (A * r * G x)) Q := (hGi.const_mul _).const_mul _
    have hi : Integrable (fun x => (b i).2 x - (b i).1 x) Q :=
      hbound.mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 (hord x))]
        exact hle x)
    have hint : ∫ x, ((b i).2 x - (b i).1 x) ∂Q ≤ 2 * A * r * I := by
      calc ∫ x, ((b i).2 x - (b i).1 x) ∂Q ≤ ∫ x, 2 * (A * r * G x) ∂Q :=
            integral_mono hi hbound hle
        _ = 2 * A * r * I := by rw [integral_const_mul, integral_const_mul, hI]; ring
    have hD : discDistSq Q (b i).2 (b i).1 ≤ ENNReal.ofReal (2 * (2 * A * r * I)) :=
      (discDistSq_le_two_integral (fun x => le_max_left _ _) hord (fun x => min_le_left _ _)
        hi).trans (ENNReal.ofReal_le_ofReal (by linarith))
    have hy0 : 0 ≤ 2 * (2 * A * r * I) := by
      have := mul_nonneg (mul_nonneg hA hr0) hI0
      linarith
    calc discBracketSize Q (b i).1 (b i).2
        ≤ ENNReal.ofReal (2 * (2 * A * r * I)) ^ (1 / 2 : ℝ) :=
          ENNReal.rpow_le_rpow hD (by norm_num)
      _ = ENNReal.ofReal (Real.sqrt (2 * (2 * A * r * I))) := by
          rw [ENNReal.ofReal_rpow_of_nonneg hy0 (by norm_num), Real.sqrt_eq_rpow]
      _ < ENNReal.ofReal η :=
          (ENNReal.ofReal_lt_ofReal_iff hη).2 ((Real.sqrt_lt' hη).2 hsmall)
  · rintro _ ⟨w, hw, rfl⟩
    choose k hk using fun j => exists_abs_sub_center_le hNpos hr0 hCr (hw j)
    refine ⟨e k, fun x => ?_, fun x => ?_⟩ <;>
    · have hwc : ‖w - c k‖ ≤ r := (pi_norm_le_iff_of_nonneg hr0).2 fun j => by
        rw [Pi.sub_apply, Real.norm_eq_abs]
        exact hk j
      have hl := (hlip w (c k) hw (hc k) x).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hwc hA) (hG x))
      have hfx := hf w x
      rw [abs_le] at hl
      simp only [b, Equiv.symm_apply_apply]
      first
        | exact max_le hfx.1 (by linarith)
        | exact le_min hfx.2 (by linarith)

/-! ### The entropy majorant and Assumption S.1 -/

/-- `J̄(δ) = δ(√(1 + S log(a/δ² + 2)) + √(2S))`. -/
noncomputable def entropyMajorant (S a δ : ℝ) : ℝ :=
  δ * (Real.sqrt (1 + S * Real.log (a / δ ^ 2 + 2)) + Real.sqrt (2 * S))

/-- A bracketing bound `N_[](η) ≤ (⌈a/η²⌉₊ + 1)^s`, for any bracket size, gives
`J̃_[](δ) ≤ J̄(δ)` (`entropyMajorant`). -/
theorem bracketingIntegral_le_entropyMajorant {𝒳 : Type*}
    (adm : (𝒳 → ℝ) → (𝒳 → ℝ) → Prop) (size : (𝒳 → ℝ) → (𝒳 → ℝ) → ℝ≥0∞)
    {𝒞 : Set (𝒳 → ℝ)} {s : ℕ} {a : ℝ} (ha : 0 ≤ a)
    (hN : ∀ η : ℝ, 0 < η → bracketingNumber adm size (ENNReal.ofReal η) 𝒞 ≤
      ((⌈a / η ^ 2⌉₊ + 1) ^ s : ℕ))
    {δ : ℝ} (hδ : 0 < δ) :
    bracketingIntegral adm size δ 𝒞 ≤ ENNReal.ofReal (entropyMajorant s a δ) := by
  have h := bracketingIntegral_le_powerMajorant adm size (𝒞 := 𝒞) (s := s) (p := 2) two_pos ha hδ
    fun η hη => by simpa only [Real.rpow_two] using hN η hη.1
  simpa only [Real.rpow_two, entropyMajorant] using h

/-- `J̄(δ) → 0` as `δ → 0⁺`. -/
theorem tendsto_entropyMajorant_zero {s a : ℝ} (hs : 0 ≤ s) (ha : 0 ≤ a) :
    Tendsto (entropyMajorant s a) (𝓝[>] 0) (𝓝 0) := by
  set K := 1 + s * Real.log (a + 2) with hK
  have hlog : Tendsto (fun x : ℝ => Real.log x * x ^ (2 : ℝ)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_log_mul_rpow_nhdsGT_zero (by norm_num)
  have h1 : Tendsto (fun δ : ℝ => δ ^ 2 * K) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun δ : ℝ => δ ^ 2 * K := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have hup : Tendsto (fun δ : ℝ => δ ^ 2 * K + (-(2 * s)) * (Real.log δ * δ ^ (2 : ℝ)))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using h1.add (hlog.const_mul (-(2 * s)))
  -- `δ²(1 + s log(a/δ² + 2)) → 0`
  have hin : Tendsto (fun δ : ℝ => δ ^ 2 * (1 + s * Real.log (a / δ ^ 2 + 2))) (𝓝[>] 0)
      (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ hup
    · filter_upwards [self_mem_nhdsWithin] with δ hδ
      have : 0 ≤ Real.log (a / δ ^ 2 + 2) :=
        Real.log_nonneg (by have : 0 ≤ a / δ ^ 2 := by have := hδ.out; positivity
                            linarith)
      positivity
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with δ hδ
      obtain ⟨hδ0, hδ1⟩ := hδ
      have hδ2 : δ ^ 2 ≤ 1 := pow_le_one₀ hδ0.le hδ1.le
      have hδ2' : 0 < δ ^ 2 := by positivity
      have hle : a / δ ^ 2 + 2 ≤ (a + 2) * (δ ^ 2)⁻¹ := by
        rw [← div_eq_mul_inv, add_div]
        have : 2 ≤ 2 / δ ^ 2 := by rw [le_div_iff₀ hδ2']; linarith
        linarith
      have hL : Real.log (a / δ ^ 2 + 2) ≤ Real.log (a + 2) - 2 * Real.log δ := by
        calc Real.log (a / δ ^ 2 + 2) ≤ Real.log ((a + 2) * (δ ^ 2)⁻¹) :=
              Real.log_le_log (by positivity) hle
          _ = Real.log (a + 2) - 2 * Real.log δ := by
              rw [Real.log_mul (by positivity) (by positivity), Real.log_inv, Real.log_pow]
              push_cast
              ring
      rw [Real.rpow_two]
      calc δ ^ 2 * (1 + s * Real.log (a / δ ^ 2 + 2))
          ≤ δ ^ 2 * (1 + s * (Real.log (a + 2) - 2 * Real.log δ)) := by gcongr
        _ = δ ^ 2 * K + (-(2 * s)) * (Real.log δ * δ ^ 2) := by rw [hK]; ring
  have hsq : Tendsto (fun δ : ℝ => Real.sqrt (δ ^ 2 * (1 + s * Real.log (a / δ ^ 2 + 2))))
      (𝓝[>] 0) (𝓝 0) := by
    have := ((Real.continuous_sqrt.tendsto 0).mono_left le_rfl).comp hin
    simpa [Function.comp_def] using this
  have hlin : Tendsto (fun δ : ℝ => δ * Real.sqrt (2 * s)) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun δ : ℝ => δ * Real.sqrt (2 * s) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have hsum := hsq.add hlin
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  have hδ0 : 0 < δ := hδ
  rw [Real.sqrt_mul (sq_nonneg δ), Real.sqrt_sq hδ0.le, entropyMajorant]
  ring

/-- A polynomial bracketing bound `N_[](η) ≤ (⌈a/η²⌉₊ + 1)^s` gives
`J_[](δ, 𝒞, d_θ) ≤ J̄(δ)` (`entropyMajorant`). -/
theorem discBracketingIntegral_le_entropyMajorant {𝒳 : Type*} [MeasurableSpace 𝒳]
    (Q : Measure 𝒳) (adm : (𝒳 → ℝ) → (𝒳 → ℝ) → Prop) {𝒞 : Set (𝒳 → ℝ)} {s : ℕ} {a : ℝ}
    (ha : 0 ≤ a)
    (hN : ∀ η : ℝ, 0 < η → bracketingNumber adm (discBracketSize Q)
      (ENNReal.ofReal η) 𝒞 ≤ ((⌈a / η ^ 2⌉₊ + 1) ^ s : ℕ))
    {δ : ℝ} (hδ : 0 < δ) :
    discBracketingIntegral Q adm δ 𝒞 ≤ ENNReal.ofReal (entropyMajorant s a δ) := by
  exact bracketingIntegral_le_entropyMajorant adm (discBracketSize Q) ha hN hδ

namespace Setting

variable {Ω : Type u} {𝒳 : Type v} {𝒵 Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
  [MeasurableSpace 𝒵]

/-- Assumption S.1 from a polynomial bracketing bound and the rate condition (2) of
the proof of Proposition S.3 (PDF p. 58). -/
theorem sieveEntropy_of_bracketingNumber_le (S : Setting Ω 𝒳 𝒵 Θ)
    {𝒟 : ℕ → Set (𝒳 → ℝ)} {θ : Θ} {δn : ℕ → ℝ} {s : ℕ → ℕ} {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n)
    (hN : ∀ᶠ n in atTop, ∀ η : ℝ, 0 < η → bracketingNumber DiscBracketAdm
      (discBracketSize (S.P₀ + S.model θ)) (ENNReal.ofReal η) (𝒟 n) ≤
        ((⌈a n / η ^ 2⌉₊ + 1) ^ s n : ℕ))
    {C : ℝ} (hrate : ∀ᶠ n in atTop, entropyMajorant (s n) (a n) (δn n) ≤
      C * δn n ^ 2 * Real.sqrt n) :
    S.SieveEntropy DiscBracketAdm 𝒟 θ δn := by
  refine ⟨1, one_lt_two, fun n => entropyMajorant (s n) (a n), C, ?_, ?_, hrate⟩
  · filter_upwards [hN] with n hn δ hδ
    refine ⟨?_, discBracketingIntegral_le_entropyMajorant _ _ (ha n) (fun η hη =>
      (bracketingNumber_mono_set (by intro D hD; exact hD.1)).trans (hn η hη)) hδ⟩
    unfold entropyMajorant
    positivity
  · refine Eventually.of_forall fun n δ δ' hδ hδδ' => ?_
    have hδ' := hδ.trans_le hδδ'
    have han := ha n
    simp only [Real.rpow_one, entropyMajorant]
    rw [mul_div_cancel_left₀ _ hδ'.ne', mul_div_cancel_left₀ _ hδ.ne']
    gcongr

end Setting

end Adversarial
