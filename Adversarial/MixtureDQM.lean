/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/

import Adversarial.SmoothExpansion

/-!
# Lemma S.4, corrected: the mixture `P₀ + P_θ` is DQM

* `abs_sqrt_add_sq_sub_le`: with `f(x) = √(p + x²)` on `x ≥ 0`, the first-order Taylor remainder
  of `f` at `u₀` is at most `min(1, |u − u₀|/√p) |u − u₀|`.
* `Setting.DQM`: differentiability in quadratic mean at `θ₀`; `Setting.UniformDQM.dqm` shows that
  the locally uniform version implies it.
* `Setting.dqm_mixture`: if `P_θ` is DQM at `θ₀` with score `ℓ̇ ∈ L²(P_{θ₀})`, the mixture
  `P₀ + P_θ` is DQM at `θ₀` with score `(1 − D_{θ₀})ℓ̇`.
* `Setting.abs_hellSq_mixture_sub_integral_le`: `h(P₀ + P_{θ₀+g}, P₀ + P_{θ₀})² = ν p_{θ₀}/(p₀ +
  p_{θ₀}) (√p_{θ₀+g} − √p_{θ₀})² + o(‖g‖²)`.

Neither needs a support condition. Write `u₀ = √p_{θ₀}`, `u = √p_{θ₀+g}`, `f(x) = √(p₀ + x²)`,
`R = f(u) − f(u₀) − f'(u₀)(u − u₀)`, and `r` for the DQM residual, so that `√(p₀ + p_θ) = f(√p_θ)`
and `f'(u₀) ∈ [0, 1]`. The core estimate is `ν R² = o(‖g‖²)`. By `abs_sqrt_add_sq_sub_le`,
`R² ≤ (u − u₀)²` everywhere, `R` is `0` or `r` where `p₀ = 0`, and
`R² ≤ c²‖g‖²(u − u₀)²/2 + 2r²` where `p₀ ≥ 1/c` and `‖ℓ̇‖²u₀² ≤ c`. The rest has small
`ν(‖ℓ̇‖²u₀²)`-mass for large `c`. Then `f(u) − f(u₀) − f'(u₀)·½⟨g, ℓ̇⟩u₀ = R + f'(u₀)r` gives
`dqm_mixture`, and `(f(u) − f(u₀))² − f'(u₀)²(u − u₀)² = 2f'(u₀)(u − u₀)R + R²` gives
`abs_hellSq_mixture_sub_integral_le`.
-/

universe u v

namespace Adversarial

open MeasureTheory
open scoped ENNReal InnerProductSpace

/-- The first-order Taylor remainder of `x ↦ √(p + x²)` at `u₀ ≥ 0`, evaluated at `u ≥ 0`, is at
most `min(1, |u − u₀|/√p) |u − u₀|`. For `p = 0` the bound is `0` (Lean's `x / 0 = 0`). -/
theorem abs_sqrt_add_sq_sub_le {p u u₀ : ℝ} (hp : 0 ≤ p) (hu : 0 ≤ u) (hu₀ : 0 ≤ u₀)
    (hpos : 0 < p + u₀ ^ 2) :
    |Real.sqrt (p + u ^ 2) - Real.sqrt (p + u₀ ^ 2) - u₀ / Real.sqrt (p + u₀ ^ 2) * (u - u₀)|
      ≤ min 1 (|u - u₀| / Real.sqrt p) * |u - u₀| := by
  set s := Real.sqrt p with hs_def
  set a := Real.sqrt (p + u ^ 2) with ha_def
  set b := Real.sqrt (p + u₀ ^ 2) with hb_def
  have hs0 : 0 ≤ s := Real.sqrt_nonneg p
  have hs2 : s ^ 2 = p := Real.sq_sqrt hp
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have ha2 : a ^ 2 = p + u ^ 2 := Real.sq_sqrt (by positivity)
  have hb0 : 0 < b := Real.sqrt_pos.2 hpos
  have hb2 : b ^ 2 = p + u₀ ^ 2 := Real.sq_sqrt hpos.le
  have hua : u ≤ a := by
    calc u = Real.sqrt (u ^ 2) := (Real.sqrt_sq hu).symm
      _ ≤ a := Real.sqrt_le_sqrt (by linarith)
  have hub : u₀ ≤ b := by
    calc u₀ = Real.sqrt (u₀ ^ 2) := (Real.sqrt_sq hu₀).symm
      _ ≤ b := Real.sqrt_le_sqrt (by linarith [sq_nonneg u₀])
  have hsa : s ≤ a := Real.sqrt_le_sqrt (by linarith [sq_nonneg u])
  have hsb : s ≤ b := Real.sqrt_le_sqrt (by linarith [sq_nonneg u₀])
  have hab : 0 < b * (a + b) := mul_pos hb0 (by linarith)
  -- `R · b(a + b) = (u − u₀) X` with `X = bu − u₀a`, from `a² − b² = u² − u₀²`
  have hdiv : u₀ / b * b = u₀ := div_mul_cancel₀ u₀ hb0.ne'
  have key : (a - b - u₀ / b * (u - u₀)) * (b * (a + b)) = (u - u₀) * (b * u - u₀ * a) := by
    linear_combination b * (ha2 - hb2) - (u - u₀) * (a + b) * hdiv
  have habs : |a - b - u₀ / b * (u - u₀)| * (b * (a + b))
      = |u - u₀| * |b * u - u₀ * a| := by
    rw [← abs_of_pos hab, ← abs_mul, key, abs_mul]
  -- `|X| ≤ b(a + b)`, since `0 ≤ u ≤ a` and `0 ≤ u₀ ≤ b`
  have hX1 : |b * u - u₀ * a| ≤ b * (a + b) := by
    have h1 : u₀ * a ≤ b * a := mul_le_mul_of_nonneg_right hub ha0
    have h2 : b * u ≤ b * a := mul_le_mul_of_nonneg_left hua hb0.le
    have h3 : 0 ≤ b * u := mul_nonneg hb0.le hu
    have h4 : 0 ≤ u₀ * a := mul_nonneg hu₀ ha0
    have h5 : 0 ≤ b * b := mul_nonneg hb0.le hb0.le
    rw [abs_le]
    constructor <;> linarith
  have hA : |a - b - u₀ / b * (u - u₀)| ≤ 1 * |u - u₀| := by
    refine le_of_mul_le_mul_right ?_ hab
    rw [habs, one_mul]
    exact mul_le_mul_of_nonneg_left hX1 (abs_nonneg _)
  have hB : |a - b - u₀ / b * (u - u₀)| ≤ |u - u₀| / s * |u - u₀| := by
    rcases hs0.eq_or_lt with hs | hs
    · -- `p = 0`: then `a = u`, `b = u₀`, and `X = 0`
      have hp0 : p = 0 := by rw [← hs2, ← hs]; ring
      have hau : a = u := (pow_left_inj₀ ha0 hu two_ne_zero).1 (by rw [ha2, hp0, zero_add])
      have hbu : b = u₀ := (pow_left_inj₀ hb0.le hu₀ two_ne_zero).1 (by rw [hb2, hp0, zero_add])
      have hX : b * u - u₀ * a = 0 := by rw [hau, hbu]; ring
      rw [hX, abs_zero, mul_zero] at habs
      have h0 : |a - b - u₀ / b * (u - u₀)| = 0 :=
        (mul_eq_zero.1 habs).resolve_right hab.ne'
      rw [h0, ← hs, div_zero, zero_mul]
    · -- `p > 0`: `|X| ≤ √p |u − u₀|`, from `X (bu + u₀a) = p (u − u₀)(u + u₀)`
      have hX2 : |b * u - u₀ * a| ≤ s * |u - u₀| := by
        rcases (add_nonneg hu hu₀).eq_or_lt with h | h
        · have hu0 : u = 0 := by linarith
          have hu₀0 : u₀ = 0 := by linarith
          rw [hu0, hu₀0]
          simp
        · have key2 : (b * u - u₀ * a) * (b * u + u₀ * a) = s ^ 2 * (u - u₀) * (u + u₀) := by
            linear_combination u ^ 2 * hb2 - u₀ ^ 2 * ha2 - (u ^ 2 - u₀ ^ 2) * hs2
          have hge : s * (u + u₀) ≤ b * u + u₀ * a := by
            have h1 : s * u ≤ b * u := mul_le_mul_of_nonneg_right hsb hu
            have h2 : u₀ * s ≤ u₀ * a := mul_le_mul_of_nonneg_left hsa hu₀
            linarith
          have hpos' : 0 < s * (u + u₀) := mul_pos hs h
          have habs2 : |b * u - u₀ * a| * (b * u + u₀ * a)
              = s * |u - u₀| * (s * (u + u₀)) := by
            rw [← abs_of_pos (hpos'.trans_le hge), ← abs_mul, key2, abs_mul, abs_mul,
              abs_of_nonneg (sq_nonneg s), abs_of_pos h]
            ring
          refine le_of_mul_le_mul_right ?_ hpos'
          rw [← habs2]
          exact mul_le_mul_of_nonneg_left hge (abs_nonneg _)
      have hss : s * s ≤ b * (a + b) := by
        have h1 : s * s ≤ b * a := mul_le_mul hsb hsa hs0 hb0.le
        have h2 : 0 ≤ b * b := mul_nonneg hb0.le hb0.le
        linarith
      have hss0 : 0 < s * s := mul_pos hs hs
      refine le_of_mul_le_mul_right ?_ hss0
      calc |a - b - u₀ / b * (u - u₀)| * (s * s)
          ≤ |a - b - u₀ / b * (u - u₀)| * (b * (a + b)) :=
            mul_le_mul_of_nonneg_left hss (abs_nonneg _)
        _ = |u - u₀| * |b * u - u₀ * a| := habs
        _ ≤ |u - u₀| * (s * |u - u₀|) := mul_le_mul_of_nonneg_left hX2 (abs_nonneg _)
        _ = |u - u₀| / s * |u - u₀| * (s * s) := by field_simp
  rw [min_mul_of_nonneg _ _ (abs_nonneg _)]
  exact le_min hA hB

/-! ### Pointwise bounds -/

/-- `x/√(p + x²) ≤ 1` for `p, x ≥ 0`. -/
private theorem div_sqrt_add_sq_le_one {p a : ℝ} (hp : 0 ≤ p) (ha : 0 ≤ a) :
    a / Real.sqrt (p + a ^ 2) ≤ 1 := by
  rcases (Real.sqrt_nonneg (p + a ^ 2)).eq_or_lt with h | h
  · rw [← h, div_zero]
    exact zero_le_one
  · rw [div_le_one h]
    calc a = Real.sqrt (a ^ 2) := (Real.sqrt_sq ha).symm
      _ ≤ Real.sqrt (p + a ^ 2) := Real.sqrt_le_sqrt (by linarith)

/-- `a² ≤ 2b² + 2(a − b)²`. -/
private theorem sq_le_two_mul_add {a b : ℝ} : a ^ 2 ≤ 2 * b ^ 2 + 2 * (a - b) ^ 2 := by
  have h := sq_nonneg (2 * b - a)
  linarith

/-- `G² ≤ 2R² + 2r²` for `G = R + t r` and `0 ≤ t ≤ 1`. -/
private theorem sq_le_of_eq_add_mul {G R r t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hG : G = R + t * r) : G ^ 2 ≤ 2 * R ^ 2 + 2 * r ^ 2 := by
  rw [hG]
  have h1 : (t * r) ^ 2 ≤ r ^ 2 := by
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg r) (pow_le_one₀ ht0 ht1)
  have h2 := sq_nonneg (R - t * r)
  linarith

/-- `|G² − t²Δ²| ≤ ηΔ² + (η⁻¹ + 1)R²` for `G = tΔ + R`, `0 ≤ t ≤ 1`, and `η > 0`. -/
private theorem abs_sq_sub_sq_le {G Δ R t η : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hη : 0 < η)
    (hG : G = t * Δ + R) :
    |G ^ 2 - t ^ 2 * Δ ^ 2| ≤ η * Δ ^ 2 + (η⁻¹ + 1) * R ^ 2 := by
  have e : G ^ 2 - t ^ 2 * Δ ^ 2 = 2 * t * (Δ * R) + R ^ 2 := by rw [hG]; ring
  have h1 : |2 * t * (Δ * R)| ≤ 2 * (|Δ| * |R|) := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg zero_le_two ht0), abs_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have h2 : 2 * (|Δ| * |R|) ≤ η * Δ ^ 2 + η⁻¹ * R ^ 2 := by
    have hk : 0 ≤ η⁻¹ * (η * |Δ| - |R|) ^ 2 := mul_nonneg (inv_nonneg.2 hη.le) (sq_nonneg _)
    have e2 : η⁻¹ * (η * |Δ| - |R|) ^ 2 =
        η * |Δ| ^ 2 - 2 * (|Δ| * |R|) + η⁻¹ * |R| ^ 2 := by
      field_simp
      ring
    rw [sq_abs, sq_abs] at e2
    linarith
  rw [e]
  have h3 : |R ^ 2| = R ^ 2 := abs_of_nonneg (sq_nonneg R)
  have h4 := abs_add_le (2 * t * (Δ * R)) (R ^ 2)
  linarith

/-- The remainder bound behind `dqm_mixture`. With `R` the remainder of `abs_sqrt_add_sq_sub_le`,
`Δ = u − u₀`, and `r = Δ − A`: `R² ≤ 2sI + 2sN²Δ² + 2r²`, given `A² ≤ sw`, `A = 0` where
`u₀ = 0`, and one of `w ≤ I`, `p = 0`, or `pN ≥ 1` with `w ≤ N`. -/
private theorem sq_rem_le {p u u₀ A s w I N : ℝ} (hp : 0 ≤ p) (hu : 0 ≤ u) (hu₀ : 0 ≤ u₀)
    (hs : 0 ≤ s) (hI : 0 ≤ I) (hN : 0 ≤ N) (hA : A ^ 2 ≤ s * w) (hA0 : u₀ = 0 → A = 0)
    (hB : w ≤ I ∨ p = 0 ∨ (1 ≤ p * N ∧ w ≤ N)) :
    (Real.sqrt (p + u ^ 2) - Real.sqrt (p + u₀ ^ 2) -
        u₀ / Real.sqrt (p + u₀ ^ 2) * (u - u₀)) ^ 2 ≤
      2 * s * I + 2 * s * N ^ 2 * (u - u₀) ^ 2 + 2 * (u - u₀ - A) ^ 2 := by
  have hT1 : 0 ≤ 2 * s * I := mul_nonneg (mul_nonneg zero_le_two hs) hI
  have hT2 : 0 ≤ 2 * s * N ^ 2 * (u - u₀) ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hs) (sq_nonneg N)) (sq_nonneg _)
  have hT3 : 0 ≤ (u - u₀ - A) ^ 2 := sq_nonneg _
  have hΔ : (u - u₀) ^ 2 ≤ 2 * A ^ 2 + 2 * (u - u₀ - A) ^ 2 := sq_le_two_mul_add
  rcases (add_nonneg hp (sq_nonneg u₀)).eq_or_lt with h0 | hpos
  · -- `p = u₀ = 0`: the remainder is `u = u − u₀ − A`
    have hp0 : p = 0 := by linarith [sq_nonneg u₀]
    have hu00 : u₀ = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith [sq_nonneg u₀])
    have h1 : Real.sqrt (p + u₀ ^ 2) = 0 := by rw [← h0, Real.sqrt_zero]
    have h2 : Real.sqrt (p + u ^ 2) = u := by rw [hp0, zero_add, Real.sqrt_sq hu]
    have hR : Real.sqrt (p + u ^ 2) - Real.sqrt (p + u₀ ^ 2) -
        u₀ / Real.sqrt (p + u₀ ^ 2) * (u - u₀) = u - u₀ - A := by
      rw [h1, h2, div_zero, zero_mul, hu00, hA0 hu00]
    rw [hR]
    linarith
  · have hT := abs_sqrt_add_sq_sub_le hp hu hu₀ hpos
    set R := Real.sqrt (p + u ^ 2) - Real.sqrt (p + u₀ ^ 2) -
      u₀ / Real.sqrt (p + u₀ ^ 2) * (u - u₀) with hRdef
    set m := min 1 (|u - u₀| / Real.sqrt p) with hm
    have hm0 : 0 ≤ m := le_min zero_le_one (div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))
    have hm2 : m ^ 2 ≤ 1 := pow_le_one₀ hm0 (min_le_left _ _)
    have hR2 : R ^ 2 ≤ m ^ 2 * (u - u₀) ^ 2 := by
      have h := pow_le_pow_left₀ (abs_nonneg R) hT 2
      rwa [sq_abs, mul_pow, sq_abs] at h
    rcases hB with hwI | hp0 | ⟨hpN, hwN⟩
    · -- `w ≤ I`: `R² ≤ Δ² ≤ 2A² + 2r²`
      have h1 : m ^ 2 * (u - u₀) ^ 2 ≤ (u - u₀) ^ 2 := mul_le_of_le_one_left (sq_nonneg _) hm2
      have h2 : A ^ 2 ≤ s * I := hA.trans (mul_le_mul_of_nonneg_left hwI hs)
      linarith
    · -- `p = 0 < u₀`: `R = 0`
      have hm00 : m = 0 := by rw [hm, hp0, Real.sqrt_zero, div_zero, min_eq_right zero_le_one]
      rw [hm00, zero_pow two_ne_zero, zero_mul] at hR2
      linarith
    · -- `pN ≥ 1` and `w ≤ N`: `m² ≤ Δ²/p ≤ NΔ²`
      have hp' : 0 < p := by
        rcases hp.eq_or_lt with h | h
        · rw [← h, zero_mul] at hpN
          linarith
        · exact h
      have hmΔ : m ^ 2 ≤ N * (u - u₀) ^ 2 := by
        have h1 : m ^ 2 ≤ (u - u₀) ^ 2 / p := by
          have h := pow_le_pow_left₀ hm0 (min_le_right _ _ : m ≤ |u - u₀| / Real.sqrt p) 2
          rwa [div_pow, sq_abs, Real.sq_sqrt hp] at h
        have h2 : (u - u₀) ^ 2 / p ≤ N * (u - u₀) ^ 2 := by
          rw [div_le_iff₀ hp']
          have h := mul_le_mul_of_nonneg_left hpN (sq_nonneg (u - u₀))
          linarith
        exact h1.trans h2
      have h7 : A ^ 2 ≤ s * N := hA.trans (mul_le_mul_of_nonneg_left hwN hs)
      have h6 : m ^ 2 * A ^ 2 ≤ N * (u - u₀) ^ 2 * (s * N) :=
        mul_le_mul hmΔ h7 (sq_nonneg A) (mul_nonneg hN (sq_nonneg _))
      have h5 : m ^ 2 * (u - u₀ - A) ^ 2 ≤ (u - u₀ - A) ^ 2 :=
        mul_le_of_le_one_left (sq_nonneg _) hm2
      have h4 : m ^ 2 * (u - u₀) ^ 2 ≤ m ^ 2 * (2 * A ^ 2 + 2 * (u - u₀ - A) ^ 2) :=
        mul_le_mul_of_nonneg_left hΔ (sq_nonneg m)
      linarith

variable {k : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin k)

/-- `(½⟨g, v⟩c)² ≤ ‖g‖²/4 · ‖v‖²c²`. -/
private theorem sq_half_inner_mul_le (g v : E) (c : ℝ) :
    ((1 / 2) * ⟪g, v⟫_ℝ * c) ^ 2 ≤ ‖g‖ ^ 2 / 4 * (‖v‖ ^ 2 * c ^ 2) := by
  have h : ⟪g, v⟫_ℝ ^ 2 ≤ ‖g‖ ^ 2 * ‖v‖ ^ 2 := by
    rw [← mul_pow, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
  have e1 : ((1 / 2) * ⟪g, v⟫_ℝ * c) ^ 2 = ⟪g, v⟫_ℝ ^ 2 * (c ^ 2 / 4) := by ring
  have e2 : ‖g‖ ^ 2 / 4 * (‖v‖ ^ 2 * c ^ 2) = ‖g‖ ^ 2 * ‖v‖ ^ 2 * (c ^ 2 / 4) := by ring
  rw [e1, e2]
  exact mul_le_mul_of_nonneg_right h (div_nonneg (sq_nonneg c) zero_le_four)

/-- `½a · (t u₀) = t (½b u₀)` when `a u₀ = b u₀`. -/
private theorem half_mul_mul_eq {a b t u₀ : ℝ} (h : a * u₀ = b * u₀) :
    1 / 2 * a * (t * u₀) = t * (1 / 2 * b * u₀) :=
  calc 1 / 2 * a * (t * u₀) = t * (1 / 2) * (a * u₀) := by ring
    _ = t * (1 / 2 * b * u₀) := by rw [h]; ring

/-- The arithmetic closing `core_rem`. -/
private theorem rem_arith {G ε c W : ℝ} (hG : 0 ≤ G) (h : c ^ 2 * (W / 2 + 2) * G ≤ ε) :
    2 * (G / 4) * (ε / 2) + 2 * (G / 4) * c ^ 2 * ((W / 2 + 2) * G) + 2 * (ε / 8 * G) ≤
      ε * G := by
  have h1 := mul_le_mul_of_nonneg_left h hG
  linarith

/-- The arithmetic closing `core_hellSq`, with `η = ε/(2(C + 1))`. -/
private theorem hellSq_arith {G ε C : ℝ} (hG : 0 ≤ G) (hε : 0 < ε) (hC : 0 ≤ C) :
    ε / (2 * (C + 1)) * (C * G) +
        ((ε / (2 * (C + 1)))⁻¹ + 1) * (ε / (2 * ((ε / (2 * (C + 1)))⁻¹ + 1)) * G) ≤
      ε * G := by
  set η := ε / (2 * (C + 1)) with hη
  have hη0 : 0 < η := by positivity
  have hη1 : 0 < η⁻¹ + 1 := by positivity
  have h1 : (η⁻¹ + 1) * (ε / (2 * (η⁻¹ + 1)) * G) = ε * G / 2 := by
    field_simp
  have h2 : η * (C + 1) = ε / 2 := by
    rw [hη]
    field_simp
  have h3 : η * C ≤ ε / 2 := by linarith
  have h4 : η * (C * G) ≤ ε / 2 * G := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h3 hG
  linarith

/-! ### Bookkeeping for `∫⁻ ENNReal.ofReal` -/

section Lintegral

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- `∫⁻ ofReal (a f + b h) ≤ ofReal (a F + b H)` from `∫⁻ ofReal f ≤ ofReal F` and
`∫⁻ ofReal h ≤ ofReal H`. -/
private theorem lintegral_ofReal_add_le {f h : α → ℝ} (hf : AEMeasurable f μ) {a b F H : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hF : 0 ≤ F) (hH : 0 ≤ H)
    (hfF : ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≤ ENNReal.ofReal F)
    (hhH : ∫⁻ x, ENNReal.ofReal (h x) ∂μ ≤ ENNReal.ofReal H) :
    ∫⁻ x, ENNReal.ofReal (a * f x + b * h x) ∂μ ≤ ENNReal.ofReal (a * F + b * H) :=
  calc ∫⁻ x, ENNReal.ofReal (a * f x + b * h x) ∂μ
      ≤ ∫⁻ x, ENNReal.ofReal a * ENNReal.ofReal (f x) +
          ENNReal.ofReal b * ENNReal.ofReal (h x) ∂μ :=
        lintegral_mono fun x => by
          rw [← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul hb]
          exact ENNReal.ofReal_add_le
    _ = ENNReal.ofReal a * ∫⁻ x, ENNReal.ofReal (f x) ∂μ +
          ENNReal.ofReal b * ∫⁻ x, ENNReal.ofReal (h x) ∂μ := by
        rw [lintegral_add_left' (hf.ennreal_ofReal.const_mul _),
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal a * ENNReal.ofReal F + ENNReal.ofReal b * ENNReal.ofReal H := by
        gcongr
    _ = ENNReal.ofReal (a * F + b * H) := by
        rw [ENNReal.ofReal_add (mul_nonneg ha hF) (mul_nonneg hb hH), ENNReal.ofReal_mul ha,
          ENNReal.ofReal_mul hb]

/-- The three-term version of `lintegral_ofReal_add_le`. -/
private theorem lintegral_ofReal_add3_le {f h l : α → ℝ} (hf : AEMeasurable f μ)
    (hh : AEMeasurable h μ) {a b c F H K : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hF : 0 ≤ F) (hH : 0 ≤ H) (hK : 0 ≤ K)
    (hfF : ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≤ ENNReal.ofReal F)
    (hhH : ∫⁻ x, ENNReal.ofReal (h x) ∂μ ≤ ENNReal.ofReal H)
    (hlK : ∫⁻ x, ENNReal.ofReal (l x) ∂μ ≤ ENNReal.ofReal K) :
    ∫⁻ x, ENNReal.ofReal (a * f x + b * h x + c * l x) ∂μ ≤
      ENNReal.ofReal (a * F + b * H + c * K) :=
  calc ∫⁻ x, ENNReal.ofReal (a * f x + b * h x + c * l x) ∂μ
      = ∫⁻ x, ENNReal.ofReal (a * f x + 1 * (b * h x + c * l x)) ∂μ :=
        lintegral_congr fun x => by rw [one_mul, add_assoc]
    _ ≤ ENNReal.ofReal (a * F + 1 * (b * H + c * K)) :=
        lintegral_ofReal_add_le hf ha zero_le_one hF
          (add_nonneg (mul_nonneg hb hH) (mul_nonneg hc hK)) hfF
          (lintegral_ofReal_add_le hh hb hc hH hK hhH hlK)
    _ = ENNReal.ofReal (a * F + b * H + c * K) := by rw [one_mul, add_assoc]

/-- A measurable `f ≥ 0` with `∫⁻ ofReal f ≤ ofReal F` is integrable. -/
private theorem integrable_of_lintegral_le {f : α → ℝ} (hfm : AEStronglyMeasurable f μ)
    (hf : ∀ x, 0 ≤ f x) {F : ℝ} (hF : ∫⁻ x, ENNReal.ofReal (f x) ∂μ ≤ ENNReal.ofReal F) :
    Integrable f μ :=
  ⟨hfm, (hasFiniteIntegral_iff_ofReal (ae_of_all _ hf)).2 (hF.trans_lt ENNReal.ofReal_lt_top)⟩

/-- Truncation: if `∫⁻ w < ∞` and `η > 0`, then for some `c > 0` the integral of `w` over
`{0 < p < 1/c} ∪ {w > c}` is at most `η`. -/
private theorem exists_lintegral_indicator_le {p w : α → ℝ} (hpm : Measurable p)
    (hwm : Measurable w) (hW : ∫⁻ x, ENNReal.ofReal (w x) ∂μ ≠ ∞) {η : ℝ} (hη : 0 < η) :
    ∃ c > 0, ∫⁻ x, ENNReal.ofReal
      (({x | 0 < p x ∧ p x * c < 1} ∪ {x | c < w x}).indicator w x) ∂μ ≤ ENNReal.ofReal η := by
  have hBm : ∀ c : ℝ, MeasurableSet ({x | 0 < p x ∧ p x * c < 1} ∪ {x | c < w x}) := fun c =>
    ((measurableSet_lt (measurable_const : Measurable fun _ => (0 : ℝ)) hpm).inter
      (measurableSet_lt (hpm.mul_const c) (measurable_const : Measurable fun _ => (1 : ℝ)))).union
      (measurableSet_lt (measurable_const : Measurable fun _ => c) hwm)
  set B : ℕ → Set α :=
    fun n => {x | 0 < p x ∧ p x * ((n : ℝ) + 1) < 1} ∪ {x | (n : ℝ) + 1 < w x} with hB
  have hanti : Antitone B := by
    intro n m hnm x hx
    have hc : (n : ℝ) + 1 ≤ (m : ℝ) + 1 := by
      have : (n : ℝ) ≤ m := Nat.cast_le.2 hnm
      linarith
    rcases hx with ⟨h1, h2⟩ | h3
    · exact Or.inl ⟨h1, (mul_le_mul_of_nonneg_left hc h1.le).trans_lt h2⟩
    · exact Or.inr (hc.trans_lt h3)
  have hempty : ⋂ n, B n = ∅ := by
    refine Set.iInter_eq_empty_iff.2 fun x => ?_
    obtain ⟨n, hn⟩ := exists_nat_ge (max (1 / p x) (w x))
    refine ⟨n, fun hx => ?_⟩
    have hn1 : 1 / p x ≤ n := (le_max_left _ _).trans hn
    have hn2 : w x ≤ n := (le_max_right _ _).trans hn
    rcases hx with ⟨h1, h2⟩ | h3
    · rw [div_le_iff₀ h1] at hn1
      linarith
    · have h3' : (n : ℝ) + 1 < w x := h3
      linarith
  set μw := μ.withDensity fun x => ENNReal.ofReal (w x) with hμw
  have hfin : ∀ n, μw (B n) ≠ ∞ := fun n =>
    ne_top_of_le_ne_top (by rwa [hμw, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ]) (measure_mono (Set.subset_univ _))
  have ht := tendsto_measure_iInter_atTop (fun n => (hBm _).nullMeasurableSet) hanti
    ⟨0, hfin 0⟩
  rw [hempty, measure_empty] at ht
  obtain ⟨N, hN⟩ := ENNReal.tendsto_atTop_zero.1 ht (ENNReal.ofReal η) (ENNReal.ofReal_pos.2 hη)
  refine ⟨(N : ℝ) + 1, by positivity, ?_⟩
  calc ∫⁻ x, ENNReal.ofReal ((B N).indicator w x) ∂μ
      = ∫⁻ x, (B N).indicator (fun x => ENNReal.ofReal (w x)) x ∂μ := by
        refine lintegral_congr fun x => ?_
        by_cases hx : x ∈ B N
        · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]
        · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, ENNReal.ofReal_zero]
    _ = μw (B N) := by rw [lintegral_indicator (hBm _), hμw, withDensity_apply _ (hBm _)]
    _ ≤ ENNReal.ofReal η := hN N le_rfl

end Lintegral

/-! ### The analysis, for abstract densities

Here `p₀`, `u₀ = √p_{θ₀}`, and `u g = √p_{θ₀+g}` are measurable and nonnegative, `L` is a
measurable score, `W ≥ ν(‖L‖²u₀²)`, and `u` is DQM at `g = 0` with score `L`. -/

section Core

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- `ν(u_g − u₀)² ≤ (W/2 + 2)‖g‖²` near `g = 0`. -/
private theorem core_delta {u₀ : α → ℝ} {L : α → E} {u : E → α → ℝ} (hu₀m : Measurable u₀)
    (hLm : Measurable L) {W : ℝ} (hW0 : 0 ≤ W)
    (hW : ∫⁻ x, ENNReal.ofReal (‖L x‖ ^ 2 * u₀ x ^ 2) ∂μ ≤ ENNReal.ofReal W)
    (hdqm : ∀ ε > 0, ∃ δ > 0, ∀ g : E, ‖g‖ < δ →
      ∫⁻ x, ENNReal.ofReal ((u g x - u₀ x - (1 / 2) * ⟪g, L x⟫_ℝ * u₀ x) ^ 2) ∂μ ≤
        ENNReal.ofReal (ε * ‖g‖ ^ 2)) :
    ∃ δ > 0, ∀ g : E, ‖g‖ < δ →
      ∫⁻ x, ENNReal.ofReal ((u g x - u₀ x) ^ 2) ∂μ ≤ ENNReal.ofReal ((W / 2 + 2) * ‖g‖ ^ 2) := by
  obtain ⟨δ, hδ, hd⟩ := hdqm 1 one_pos
  refine ⟨δ, hδ, fun g hg => ?_⟩
  have hwm : Measurable fun x => ‖L x‖ ^ 2 * u₀ x ^ 2 :=
    (hLm.norm.pow_const 2).mul (hu₀m.pow_const 2)
  have hpt : ∀ x, (u g x - u₀ x) ^ 2 ≤ ‖g‖ ^ 2 / 2 * (‖L x‖ ^ 2 * u₀ x ^ 2) +
      2 * (u g x - u₀ x - (1 / 2) * ⟪g, L x⟫_ℝ * u₀ x) ^ 2 := fun x => by
    have h1 := sq_half_inner_mul_le g (L x) (u₀ x)
    have h2 := sq_le_two_mul_add (a := u g x - u₀ x) (b := (1 / 2) * ⟪g, L x⟫_ℝ * u₀ x)
    linarith
  calc ∫⁻ x, ENNReal.ofReal ((u g x - u₀ x) ^ 2) ∂μ
      ≤ ∫⁻ x, ENNReal.ofReal (‖g‖ ^ 2 / 2 * (‖L x‖ ^ 2 * u₀ x ^ 2) +
          2 * (u g x - u₀ x - (1 / 2) * ⟪g, L x⟫_ℝ * u₀ x) ^ 2) ∂μ :=
        lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hpt x)
    _ ≤ ENNReal.ofReal (‖g‖ ^ 2 / 2 * W + 2 * (1 * ‖g‖ ^ 2)) :=
        lintegral_ofReal_add_le hwm.aemeasurable (by positivity) zero_le_two hW0
          (by positivity) hW (hd g hg)
    _ = ENNReal.ofReal ((W / 2 + 2) * ‖g‖ ^ 2) := by
        congr 1
        ring

/-- The remainder `R = f(u) − f(u₀) − f'(u₀)(u − u₀)` of `f(x) = √(p₀ + x²)` is `o(‖g‖)` in
`L²(ν)`. -/
private theorem core_rem {p₀ u₀ : α → ℝ} {L : α → E} {u : E → α → ℝ} (hp₀m : Measurable p₀)
    (hp₀ : ∀ x, 0 ≤ p₀ x) (hu₀m : Measurable u₀) (hu₀ : ∀ x, 0 ≤ u₀ x) (hLm : Measurable L)
    {W : ℝ} (hW0 : 0 ≤ W)
    (hW : ∫⁻ x, ENNReal.ofReal (‖L x‖ ^ 2 * u₀ x ^ 2) ∂μ ≤ ENNReal.ofReal W)
    (hum : ∀ g, Measurable (u g)) (hu : ∀ g x, 0 ≤ u g x)
    (hdqm : ∀ ε > 0, ∃ δ > 0, ∀ g : E, ‖g‖ < δ →
      ∫⁻ x, ENNReal.ofReal ((u g x - u₀ x - (1 / 2) * ⟪g, L x⟫_ℝ * u₀ x) ^ 2) ∂μ ≤
        ENNReal.ofReal (ε * ‖g‖ ^ 2)) :
    ∀ ε > 0, ∃ δ > 0, ∀ g : E, ‖g‖ < δ →
      ∫⁻ x, ENNReal.ofReal ((Real.sqrt (p₀ x + u g x ^ 2) - Real.sqrt (p₀ x + u₀ x ^ 2) -
        u₀ x / Real.sqrt (p₀ x + u₀ x ^ 2) * (u g x - u₀ x)) ^ 2) ∂μ ≤
        ENNReal.ofReal (ε * ‖g‖ ^ 2) := by
  intro ε hε
  have hwm : Measurable fun x => ‖L x‖ ^ 2 * u₀ x ^ 2 :=
    (hLm.norm.pow_const 2).mul (hu₀m.pow_const 2)
  have hw0 : ∀ x, 0 ≤ ‖L x‖ ^ 2 * u₀ x ^ 2 := fun x => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  obtain ⟨c, hc, hI⟩ := exists_lintegral_indicator_le hp₀m hwm
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hW) (half_pos hε)
  obtain ⟨δ₀, hδ₀, hΔ⟩ := core_delta hu₀m hLm hW0 hW hdqm
  obtain ⟨δ₁, hδ₁, hr⟩ := hdqm (ε / 8) (by positivity)
  have hk : 0 < c ^ 2 * (W / 2 + 2) + 1 := by positivity
  refine ⟨min δ₀ (min δ₁ (Real.sqrt (ε / (c ^ 2 * (W / 2 + 2) + 1)))),
    lt_min hδ₀ (lt_min hδ₁ (Real.sqrt_pos.2 (div_pos hε hk))), fun g hg => ?_⟩
  have hg₀ : ‖g‖ < δ₀ := hg.trans_le (min_le_left _ _)
  have hg₁ : ‖g‖ < δ₁ := hg.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hg₂ : ‖g‖ < Real.sqrt (ε / (c ^ 2 * (W / 2 + 2) + 1)) :=
    hg.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hg2 : c ^ 2 * (W / 2 + 2) * ‖g‖ ^ 2 ≤ ε := by
    rw [Real.lt_sqrt (norm_nonneg g), lt_div_iff₀ hk] at hg₂
    have := sq_nonneg ‖g‖
    linarith
  set B := {x | 0 < p₀ x ∧ p₀ x * c < 1} ∪ {x | c < ‖L x‖ ^ 2 * u₀ x ^ 2} with hBdef
  have hBm : MeasurableSet B :=
    ((measurableSet_lt (measurable_const : Measurable fun _ => (0 : ℝ)) hp₀m).inter
      (measurableSet_lt (hp₀m.mul_const c) (measurable_const : Measurable fun _ => (1 : ℝ)))).union
      (measurableSet_lt (measurable_const : Measurable fun _ => c) hwm)
  have hpt : ∀ x, (Real.sqrt (p₀ x + u g x ^ 2) - Real.sqrt (p₀ x + u₀ x ^ 2) -
      u₀ x / Real.sqrt (p₀ x + u₀ x ^ 2) * (u g x - u₀ x)) ^ 2 ≤
      2 * (‖g‖ ^ 2 / 4) * B.indicator (fun x => ‖L x‖ ^ 2 * u₀ x ^ 2) x +
        2 * (‖g‖ ^ 2 / 4) * c ^ 2 * (u g x - u₀ x) ^ 2 +
        2 * (u g x - u₀ x - (1 / 2) * ⟪g, L x⟫_ℝ * u₀ x) ^ 2 := fun x => by
    refine sq_rem_le (hp₀ x) (hu g x) (hu₀ x) (by positivity)
      (Set.indicator_nonneg (fun y _ => hw0 y) x) hc.le (sq_half_inner_mul_le g (L x) (u₀ x))
      (fun h => by rw [h, mul_zero]) ?_
    by_cases hx : x ∈ B
    · exact Or.inl (Set.indicator_of_mem hx (fun y => ‖L y‖ ^ 2 * u₀ y ^ 2)).ge
    · right
      simp only [hBdef, Set.mem_union, Set.mem_ofPred_eq, not_or, not_and, not_lt] at hx
      rcases (hp₀ x).eq_or_lt with h0 | h0
      · exact Or.inl h0.symm
      · exact Or.inr ⟨hx.1 h0, hx.2⟩
  calc ∫⁻ x, ENNReal.ofReal ((Real.sqrt (p₀ x + u g x ^ 2) - Real.sqrt (p₀ x + u₀ x ^ 2) -
        u₀ x / Real.sqrt (p₀ x + u₀ x ^ 2) * (u g x - u₀ x)) ^ 2) ∂μ
      ≤ ∫⁻ x, ENNReal.ofReal (2 * (‖g‖ ^ 2 / 4) *
          B.indicator (fun x => ‖L x‖ ^ 2 * u₀ x ^ 2) x +
          2 * (‖g‖ ^ 2 / 4) * c ^ 2 * (u g x - u₀ x) ^ 2 +
          2 * (u g x - u₀ x - (1 / 2) * ⟪g, L x⟫_ℝ * u₀ x) ^ 2) ∂μ :=
        lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hpt x)
    _ ≤ ENNReal.ofReal (2 * (‖g‖ ^ 2 / 4) * (ε / 2) +
          2 * (‖g‖ ^ 2 / 4) * c ^ 2 * ((W / 2 + 2) * ‖g‖ ^ 2) + 2 * (ε / 8 * ‖g‖ ^ 2)) :=
        lintegral_ofReal_add3_le (hwm.indicator hBm).aemeasurable
          (((hum g).sub hu₀m).pow_const 2).aemeasurable (by positivity) (by positivity)
          zero_le_two (by positivity) (by positivity) (by positivity) hI (hΔ g hg₀) (hr g hg₁)
    _ ≤ ENNReal.ofReal (ε * ‖g‖ ^ 2) :=
        ENNReal.ofReal_le_ofReal (rem_arith (sq_nonneg _) hg2)

/-- The mixture `√(p₀ + u²)` is DQM at `u₀` with score `f'(u₀)L`:
`f(u) − f(u₀) − f'(u₀)·½⟨g, L⟩u₀ = R + f'(u₀)r`. -/
private theorem core_mix {p₀ u₀ : α → ℝ} {L : α → E} {u : E → α → ℝ} (hp₀m : Measurable p₀)
    (hp₀ : ∀ x, 0 ≤ p₀ x) (hu₀m : Measurable u₀) (hu₀ : ∀ x, 0 ≤ u₀ x) (hLm : Measurable L)
    {W : ℝ} (hW0 : 0 ≤ W)
    (hW : ∫⁻ x, ENNReal.ofReal (‖L x‖ ^ 2 * u₀ x ^ 2) ∂μ ≤ ENNReal.ofReal W)
    (hum : ∀ g, Measurable (u g)) (hu : ∀ g x, 0 ≤ u g x)
    (hdqm : ∀ ε > 0, ∃ δ > 0, ∀ g : E, ‖g‖ < δ →
      ∫⁻ x, ENNReal.ofReal ((u g x - u₀ x - (1 / 2) * ⟪g, L x⟫_ℝ * u₀ x) ^ 2) ∂μ ≤
        ENNReal.ofReal (ε * ‖g‖ ^ 2)) :
    ∀ ε > 0, ∃ δ > 0, ∀ g : E, ‖g‖ < δ →
      ∫⁻ x, ENNReal.ofReal ((Real.sqrt (p₀ x + u g x ^ 2) - Real.sqrt (p₀ x + u₀ x ^ 2) -
        u₀ x / Real.sqrt (p₀ x + u₀ x ^ 2) * ((1 / 2) * ⟪g, L x⟫_ℝ * u₀ x)) ^ 2) ∂μ ≤
        ENNReal.ofReal (ε * ‖g‖ ^ 2) := by
  intro ε hε
  obtain ⟨δ₁, hδ₁, hR⟩ :=
    core_rem hp₀m hp₀ hu₀m hu₀ hLm hW0 hW hum hu hdqm (ε / 4) (by positivity)
  obtain ⟨δ₂, hδ₂, hr⟩ := hdqm (ε / 4) (by positivity)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun g hg => ?_⟩
  have hf₀ : Measurable fun x => Real.sqrt (p₀ x + u₀ x ^ 2) :=
    (hp₀m.add (hu₀m.pow_const 2)).sqrt
  have hRm : Measurable fun x => (Real.sqrt (p₀ x + u g x ^ 2) - Real.sqrt (p₀ x + u₀ x ^ 2) -
      u₀ x / Real.sqrt (p₀ x + u₀ x ^ 2) * (u g x - u₀ x)) ^ 2 :=
    ((((hp₀m.add ((hum g).pow_const 2)).sqrt).sub hf₀).sub
      ((hu₀m.div hf₀).mul ((hum g).sub hu₀m))).pow_const 2
  calc ∫⁻ x, ENNReal.ofReal ((Real.sqrt (p₀ x + u g x ^ 2) - Real.sqrt (p₀ x + u₀ x ^ 2) -
        u₀ x / Real.sqrt (p₀ x + u₀ x ^ 2) * ((1 / 2) * ⟪g, L x⟫_ℝ * u₀ x)) ^ 2) ∂μ
      ≤ ∫⁻ x, ENNReal.ofReal (2 * (Real.sqrt (p₀ x + u g x ^ 2) -
          Real.sqrt (p₀ x + u₀ x ^ 2) - u₀ x / Real.sqrt (p₀ x + u₀ x ^ 2) *
            (u g x - u₀ x)) ^ 2 +
          2 * (u g x - u₀ x - (1 / 2) * ⟪g, L x⟫_ℝ * u₀ x) ^ 2) ∂μ := by
        refine lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_
        exact sq_le_of_eq_add_mul (div_nonneg (hu₀ x) (Real.sqrt_nonneg _))
          (div_sqrt_add_sq_le_one (hp₀ x) (hu₀ x)) (by ring)
    _ ≤ ENNReal.ofReal (2 * (ε / 4 * ‖g‖ ^ 2) + 2 * (ε / 4 * ‖g‖ ^ 2)) :=
        lintegral_ofReal_add_le hRm.aemeasurable zero_le_two zero_le_two (by positivity)
          (by positivity) (hR g (hg.trans_le (min_le_left _ _)))
          (hr g (hg.trans_le (min_le_right _ _)))
    _ ≤ ENNReal.ofReal (ε * ‖g‖ ^ 2) := ENNReal.ofReal_le_ofReal (by
        have := sq_nonneg ‖g‖
        linarith)

/-- `ν(f(u) − f(u₀))² = ν f'(u₀)²(u − u₀)² + o(‖g‖²)`. -/
private theorem core_hellSq {p₀ u₀ : α → ℝ} {L : α → E} {u : E → α → ℝ} (hp₀m : Measurable p₀)
    (hp₀ : ∀ x, 0 ≤ p₀ x) (hu₀m : Measurable u₀) (hu₀ : ∀ x, 0 ≤ u₀ x) (hLm : Measurable L)
    {W : ℝ} (hW0 : 0 ≤ W)
    (hW : ∫⁻ x, ENNReal.ofReal (‖L x‖ ^ 2 * u₀ x ^ 2) ∂μ ≤ ENNReal.ofReal W)
    (hum : ∀ g, Measurable (u g)) (hu : ∀ g x, 0 ≤ u g x)
    (hdqm : ∀ ε > 0, ∃ δ > 0, ∀ g : E, ‖g‖ < δ →
      ∫⁻ x, ENNReal.ofReal ((u g x - u₀ x - (1 / 2) * ⟪g, L x⟫_ℝ * u₀ x) ^ 2) ∂μ ≤
        ENNReal.ofReal (ε * ‖g‖ ^ 2)) :
    ∀ ε > 0, ∃ δ > 0, ∀ g : E, ‖g‖ < δ →
      |∫ x, (Real.sqrt (p₀ x + u g x ^ 2) - Real.sqrt (p₀ x + u₀ x ^ 2)) ^ 2 ∂μ -
        ∫ x, (u₀ x / Real.sqrt (p₀ x + u₀ x ^ 2)) ^ 2 * (u g x - u₀ x) ^ 2 ∂μ| ≤
        ε * ‖g‖ ^ 2 := by
  intro ε hε
  obtain ⟨δ₀, hδ₀, hΔ⟩ := core_delta hu₀m hLm hW0 hW hdqm
  have hC : 0 ≤ W / 2 + 2 := by positivity
  have hη : 0 < ε / (2 * (W / 2 + 2 + 1)) := by positivity
  obtain ⟨δ₁, hδ₁, hR⟩ := core_rem hp₀m hp₀ hu₀m hu₀ hLm hW0 hW hum hu hdqm
    (ε / (2 * ((ε / (2 * (W / 2 + 2 + 1)))⁻¹ + 1))) (by positivity)
  refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, fun g hg => ?_⟩
  have hΔg := hΔ g (hg.trans_le (min_le_left _ _))
  have hRg := hR g (hg.trans_le (min_le_right _ _))
  have hf₀ : Measurable fun x => Real.sqrt (p₀ x + u₀ x ^ 2) :=
    (hp₀m.add (hu₀m.pow_const 2)).sqrt
  have hf : Measurable fun x => Real.sqrt (p₀ x + u g x ^ 2) :=
    (hp₀m.add ((hum g).pow_const 2)).sqrt
  have ht : Measurable fun x => u₀ x / Real.sqrt (p₀ x + u₀ x ^ 2) := hu₀m.div hf₀
  have hΔm : Measurable fun x => u g x - u₀ x := (hum g).sub hu₀m
  have ht0 : ∀ x, 0 ≤ u₀ x / Real.sqrt (p₀ x + u₀ x ^ 2) :=
    fun x => div_nonneg (hu₀ x) (Real.sqrt_nonneg _)
  have ht1 : ∀ x, u₀ x / Real.sqrt (p₀ x + u₀ x ^ 2) ≤ 1 :=
    fun x => div_sqrt_add_sq_le_one (hp₀ x) (hu₀ x)
  have hsplit : ∀ x, Real.sqrt (p₀ x + u g x ^ 2) - Real.sqrt (p₀ x + u₀ x ^ 2) =
      (Real.sqrt (p₀ x + u g x ^ 2) - Real.sqrt (p₀ x + u₀ x ^ 2) -
        u₀ x / Real.sqrt (p₀ x + u₀ x ^ 2) * (u g x - u₀ x)) +
        u₀ x / Real.sqrt (p₀ x + u₀ x ^ 2) * (u g x - u₀ x) := fun x => by ring
  have hΔi : Integrable (fun x => (u g x - u₀ x) ^ 2) μ :=
    integrable_of_lintegral_le (hΔm.pow_const 2).aestronglyMeasurable
      (fun x => sq_nonneg _) hΔg
  have hRi : Integrable (fun x => (Real.sqrt (p₀ x + u g x ^ 2) -
      Real.sqrt (p₀ x + u₀ x ^ 2) - u₀ x / Real.sqrt (p₀ x + u₀ x ^ 2) *
        (u g x - u₀ x)) ^ 2) μ :=
    integrable_of_lintegral_le
      (((hf.sub hf₀).sub (ht.mul hΔm)).pow_const 2).aestronglyMeasurable
      (fun x => sq_nonneg _) hRg
  have htΔi : Integrable (fun x => (u₀ x / Real.sqrt (p₀ x + u₀ x ^ 2)) ^ 2 *
      (u g x - u₀ x) ^ 2) μ := by
    refine hΔi.mono' ((ht.pow_const 2).mul (hΔm.pow_const 2)).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (ht0 x) (ht1 x))
  have hGi : Integrable (fun x => (Real.sqrt (p₀ x + u g x ^ 2) -
      Real.sqrt (p₀ x + u₀ x ^ 2)) ^ 2) μ := by
    refine ((hRi.const_mul 2).add (hΔi.const_mul 2)).mono'
      ((hf.sub hf₀).pow_const 2).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact sq_le_of_eq_add_mul (ht0 x) (ht1 x) (hsplit x)
  rw [← integral_sub hGi htΔi, ← Real.norm_eq_abs]
  refine (norm_integral_le_lintegral_norm _).trans
    (ENNReal.toReal_le_of_le_ofReal (by positivity) ?_)
  calc ∫⁻ x, ENNReal.ofReal ‖(Real.sqrt (p₀ x + u g x ^ 2) -
        Real.sqrt (p₀ x + u₀ x ^ 2)) ^ 2 -
        (u₀ x / Real.sqrt (p₀ x + u₀ x ^ 2)) ^ 2 * (u g x - u₀ x) ^ 2‖ ∂μ
      ≤ ∫⁻ x, ENNReal.ofReal (ε / (2 * (W / 2 + 2 + 1)) * (u g x - u₀ x) ^ 2 +
          ((ε / (2 * (W / 2 + 2 + 1)))⁻¹ + 1) *
            (Real.sqrt (p₀ x + u g x ^ 2) - Real.sqrt (p₀ x + u₀ x ^ 2) -
              u₀ x / Real.sqrt (p₀ x + u₀ x ^ 2) * (u g x - u₀ x)) ^ 2) ∂μ := by
        refine lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_
        rw [Real.norm_eq_abs]
        exact abs_sq_sub_sq_le (ht0 x) (ht1 x) hη (by rw [hsplit x]; ring)
    _ ≤ ENNReal.ofReal (ε / (2 * (W / 2 + 2 + 1)) * ((W / 2 + 2) * ‖g‖ ^ 2) +
          ((ε / (2 * (W / 2 + 2 + 1)))⁻¹ + 1) *
            (ε / (2 * ((ε / (2 * (W / 2 + 2 + 1)))⁻¹ + 1)) * ‖g‖ ^ 2)) :=
        lintegral_ofReal_add_le (hΔm.pow_const 2).aemeasurable hη.le (by positivity)
          (by positivity) (by positivity) hΔg hRg
    _ ≤ ENNReal.ofReal (ε * ‖g‖ ^ 2) :=
        ENNReal.ofReal_le_ofReal (hellSq_arith (sq_nonneg _) hε hC)

end Core

/-- A finite `μ ≪ ν` is `ν.withDensity` of the real version of `dμ/dν`. -/
private theorem eq_withDensity_toReal {𝒳 : Type*} [MeasurableSpace 𝒳] {μ ν : Measure 𝒳}
    [IsFiniteMeasure μ] [SigmaFinite ν] (h : μ ≪ ν) :
    μ = ν.withDensity fun x => ENNReal.ofReal (μ.rnDeriv ν x).toReal := by
  conv_lhs => rw [← Measure.withDensity_rnDeriv_eq μ ν h]
  refine withDensity_congr_ae ?_
  filter_upwards [Measure.rnDeriv_ne_top μ ν] with x hx
  exact (ENNReal.ofReal_toReal hx).symm

namespace Setting

variable {Ω : Type u} {𝒳 𝒵 : Type v} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
  [MeasurableSpace 𝒵] (S : Setting Ω 𝒳 𝒵 (EuclideanSpace ℝ (Fin k)))

/-- Differentiability in quadratic mean at `θ₀` (van der Vaart (7.1)), with `o(‖h‖²)` as
`ε, δ`: `UniformDQM`'s display at `g = 0`. -/
def DQM (ν : Measure 𝒳) (θ₀ : E) (ℓ : 𝒳 → E) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ h : E, ‖h‖ < δ →
    ∫⁻ x, ENNReal.ofReal ((S.rootDens ν (θ₀ + h) x - S.rootDens ν θ₀ x -
      (1 / 2) * ⟪h, ℓ x⟫_ℝ * S.rootDens ν θ₀ x) ^ 2) ∂ν ≤ ENNReal.ofReal (ε * ‖h‖ ^ 2)

/-- Locally uniform DQM implies DQM: take `g = 0`. -/
theorem UniformDQM.dqm {ν : Measure 𝒳} {θ₀ : E} {ℓ : 𝒳 → E} (h : S.UniformDQM ν θ₀ ℓ) :
    S.DQM ν θ₀ ℓ := by
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := h ε hε
  refine ⟨δ, hδ, fun g hg => ?_⟩
  simpa only [add_zero, sub_zero] using hd g 0 hg (by simpa using hδ)

/-- `√(p₀ + p_θ)`. -/
noncomputable def mixRootDens (ν : Measure 𝒳) (θ : E) (x : 𝒳) : ℝ :=
  Real.sqrt ((S.P₀ + S.model θ).rnDeriv ν x).toReal

/-- `ν`-a.e., `d(P₀ + P_θ)/dν = p₀ + (√p_θ)²` with `p₀ = dP₀/dν`. -/
private theorem toReal_rnDeriv_add_ae (ν : Measure 𝒳) [SigmaFinite ν] (θ : E) :
    ∀ᵐ x ∂ν, ((S.P₀ + S.model θ).rnDeriv ν x).toReal =
      (S.P₀.rnDeriv ν x).toReal + S.rootDens ν θ x ^ 2 := by
  filter_upwards [Measure.rnDeriv_add' S.P₀ (S.model θ) ν, Measure.rnDeriv_ne_top S.P₀ ν,
    Measure.rnDeriv_ne_top (S.model θ) ν] with x hx h₀ h₁
  rw [hx, Pi.add_apply, ENNReal.toReal_add h₀ h₁, rootDens, Real.sq_sqrt ENNReal.toReal_nonneg]

/-- `ν`-a.e., `√(p₀ + p_θ) = f(√p_θ)` with `f(x) = √(p₀ + x²)`. -/
private theorem mixRootDens_ae_eq (ν : Measure 𝒳) [SigmaFinite ν] (θ : E) :
    ∀ᵐ x ∂ν, S.mixRootDens ν θ x =
      Real.sqrt ((S.P₀.rnDeriv ν x).toReal + S.rootDens ν θ x ^ 2) := by
  filter_upwards [S.toReal_rnDeriv_add_ae ν θ] with x hx
  rw [mixRootDens, hx]

/-- With densities `p₀`, `q` of `P₀`, `P_θ`: `ν`-a.e. on `{p₀ + q > 0}`, `D_θ = p₀/(p₀ + q)`. -/
private theorem oracle_ae_eq_div_of_add_pos {ν : Measure 𝒳} [SigmaFinite ν] {p₀ q : 𝒳 → ℝ}
    (hp₀m : Measurable p₀) (hp₀ : ∀ x, 0 ≤ p₀ x)
    (hP₀ : S.P₀ = ν.withDensity fun x => ENNReal.ofReal (p₀ x)) {θ : E} (hqm : Measurable q)
    (hq : ∀ x, 0 ≤ q x) (hPθ : S.model θ = ν.withDensity fun x => ENNReal.ofReal (q x)) :
    ∀ᵐ x ∂ν, 0 < p₀ x + q x → S.oracle θ x = p₀ x / (p₀ x + q x) := by
  have h := S.oracle_ae_eq_div hp₀m hp₀ hP₀ hqm hq hPθ
  have hsum : S.P₀ + S.model θ = ν.withDensity fun x => ENNReal.ofReal (p₀ x + q x) := by
    rw [hP₀, hPθ, ← withDensity_add_left hp₀m.ennreal_ofReal]
    congr 1
    funext x
    exact (ENNReal.ofReal_add (hp₀ x) (hq x)).symm
  rw [Filter.EventuallyEq, hsum, ae_withDensity_iff (f := fun x => ENNReal.ofReal (p₀ x + q x))
    (hp₀m.add hqm).ennreal_ofReal] at h
  filter_upwards [h] with x hx hpos
  exact hx (ENNReal.ofReal_pos.2 hpos).ne'

/-- `ν`-a.e., `(1 − D_{θ₀})√(p₀ + p_{θ₀}) = f'(u₀)u₀`, with `u₀ = √p_{θ₀}` and
`f'(u₀) = u₀/√(p₀ + u₀²)`. -/
private theorem one_sub_oracle_mul_ae {ν : Measure 𝒳} [SigmaFinite ν] {θ₀ : E}
    (hP₀ : S.P₀ ≪ ν) (hac : S.model θ₀ ≪ ν) :
    ∀ᵐ x ∂ν, (1 - S.oracle θ₀ x) * S.mixRootDens ν θ₀ x =
      S.rootDens ν θ₀ x / Real.sqrt ((S.P₀.rnDeriv ν x).toReal + S.rootDens ν θ₀ x ^ 2) *
        S.rootDens ν θ₀ x := by
  filter_upwards [S.oracle_ae_eq_div_of_add_pos (Measure.measurable_rnDeriv _ _).ennreal_toReal
    (fun _ => ENNReal.toReal_nonneg) (eq_withDensity_toReal hP₀)
    (Measure.measurable_rnDeriv _ _).ennreal_toReal (fun _ => ENNReal.toReal_nonneg)
    (eq_withDensity_toReal hac), S.mixRootDens_ae_eq ν θ₀] with x hx hm
  have hq : S.rootDens ν θ₀ x ^ 2 = ((S.model θ₀).rnDeriv ν x).toReal :=
    Real.sq_sqrt ENNReal.toReal_nonneg
  rw [hm, hq]
  set p := (S.P₀.rnDeriv ν x).toReal
  set q := ((S.model θ₀).rnDeriv ν x).toReal
  set u₀ := S.rootDens ν θ₀ x
  have hpq : 0 ≤ p + q := add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  rcases hpq.eq_or_lt with h0 | hpos
  · rw [← h0, Real.sqrt_zero, mul_zero, div_zero, zero_mul]
  · rw [hx hpos, one_sub_div hpos.ne', add_sub_cancel_left]
    set b := Real.sqrt (p + q)
    have hb0 : 0 < b := Real.sqrt_pos.2 hpos
    have hb2 : b ^ 2 = p + q := Real.sq_sqrt hpos.le
    have e1 : q / b ^ 2 * b = q / b := by rw [sq, ← div_div, div_mul_cancel₀ _ hb0.ne']
    have e2 : u₀ / b * u₀ = q / b := by rw [← hq]; ring
    rw [← hb2, e1, e2]

/-- `ν`-a.e., `⟨g, ℓ̇⟩√p_{θ₀}` is unchanged when `ℓ̇` is replaced by a measurable version. -/
private theorem ae_inner_mul_rootDens_eq {ν : Measure 𝒳} [SigmaFinite ν] {θ₀ : E}
    (hac : S.model θ₀ ≪ ν) {ℓ : 𝒳 → E} (hℓ : AEStronglyMeasurable ℓ (S.model θ₀)) :
    ∀ᵐ x ∂ν, ∀ g : E,
      ⟪g, ℓ x⟫_ℝ * S.rootDens ν θ₀ x = ⟪g, hℓ.mk ℓ x⟫_ℝ * S.rootDens ν θ₀ x := by
  have hae : ∀ᵐ x ∂ν.withDensity ((S.model θ₀).rnDeriv ν), ℓ x = hℓ.mk ℓ x := by
    rw [Measure.withDensity_rnDeriv_eq _ _ hac]
    exact hℓ.ae_eq_mk
  rw [ae_withDensity_iff (Measure.measurable_rnDeriv _ _)] at hae
  filter_upwards [hae] with x hx g
  by_cases h0 : (S.model θ₀).rnDeriv ν x = 0
  · simp [rootDens, h0]
  · rw [hx h0]

/-- DQM is unchanged when `ℓ̇` is replaced by a measurable version. -/
private theorem dqm_mk {ν : Measure 𝒳} [SigmaFinite ν] {θ₀ : E} (hac : S.model θ₀ ≪ ν)
    {ℓ : 𝒳 → E} (hℓ : AEStronglyMeasurable ℓ (S.model θ₀)) (hdqm : S.DQM ν θ₀ ℓ) :
    S.DQM ν θ₀ (hℓ.mk ℓ) := by
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := hdqm ε hε
  refine ⟨δ, hδ, fun g hg => (le_of_eq (lintegral_congr_ae ?_)).trans (hd g hg)⟩
  filter_upwards [S.ae_inner_mul_rootDens_eq hac hℓ] with x hx
  rw [mul_assoc (1 / 2 : ℝ) ⟪g, hℓ.mk ℓ x⟫_ℝ, mul_assoc (1 / 2 : ℝ) ⟪g, ℓ x⟫_ℝ, hx g]

/-- `ν(‖ℓ̇‖²p_{θ₀}) = P_{θ₀}‖ℓ̇‖² < ∞` for a measurable `ℓ̇ ∈ L²(P_{θ₀})`. -/
private theorem lintegral_norm_sq_mul_rootDens_sq_ne_top {ν : Measure 𝒳} [SigmaFinite ν]
    {θ₀ : E} (hac : S.model θ₀ ≪ ν) {L : 𝒳 → E} (hLm : Measurable L)
    (hL : MemLp L 2 (S.model θ₀)) :
    ∫⁻ x, ENNReal.ofReal (‖L x‖ ^ 2 * S.rootDens ν θ₀ x ^ 2) ∂ν ≠ ∞ := by
  have hi : Integrable (fun x => ‖L x‖ ^ 2) (S.model θ₀) :=
    (memLp_two_iff_integrable_sq_norm hL.aestronglyMeasurable).1 hL
  have hm : Measurable fun x => ENNReal.ofReal (‖L x‖ ^ 2) :=
    (hLm.norm.pow_const 2).ennreal_ofReal
  have e : ∫⁻ x, ENNReal.ofReal (‖L x‖ ^ 2) ∂S.model θ₀ =
      ∫⁻ x, ENNReal.ofReal (‖L x‖ ^ 2 * S.rootDens ν θ₀ x ^ 2) ∂ν := by
    conv_lhs => rw [← Measure.withDensity_rnDeriv_eq _ _ hac]
    rw [lintegral_withDensity_eq_lintegral_mul _ (Measure.measurable_rnDeriv _ _) hm]
    refine lintegral_congr_ae ?_
    filter_upwards [Measure.rnDeriv_ne_top (S.model θ₀) ν] with x hx
    rw [Pi.mul_apply, rootDens, Real.sq_sqrt ENNReal.toReal_nonneg,
      ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_toReal hx, mul_comm]
  rw [← e]
  exact hi.lintegral_lt_top.ne

/-- **Lemma S.4, corrected, first part**: the mixture `P₀ + P_θ` is DQM at `θ₀`, with score
`(1 − D_{θ₀})ℓ̇`. No support condition is needed. -/
theorem dqm_mixture {ν : Measure 𝒳} [SigmaFinite ν] {θ₀ : E} {ℓ : 𝒳 → E} (hP₀ : S.P₀ ≪ ν)
    (hac : ∀ θ, S.model θ ≪ ν) (hℓ : MemLp ℓ 2 (S.model θ₀)) (hdqm : S.DQM ν θ₀ ℓ) :
    ∀ ε > 0, ∃ δ > 0, ∀ g : E, ‖g‖ < δ →
      ∫⁻ x, ENNReal.ofReal ((S.mixRootDens ν (θ₀ + g) x - S.mixRootDens ν θ₀ x -
        (1 / 2) * ⟪g, ℓ x⟫_ℝ * (1 - S.oracle θ₀ x) * S.mixRootDens ν θ₀ x) ^ 2) ∂ν ≤
        ENNReal.ofReal (ε * ‖g‖ ^ 2) := by
  have hℓm := hℓ.aestronglyMeasurable
  have hLm : Measurable (hℓm.mk ℓ) := hℓm.stronglyMeasurable_mk.measurable
  have hW := S.lintegral_norm_sq_mul_rootDens_sq_ne_top (hac θ₀) hLm (hℓ.ae_eq hℓm.ae_eq_mk)
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := core_mix (μ := ν) (p₀ := fun x => (S.P₀.rnDeriv ν x).toReal)
    (u := fun g => S.rootDens ν (θ₀ + g)) (Measure.measurable_rnDeriv _ _).ennreal_toReal
    (fun _ => ENNReal.toReal_nonneg) (S.measurable_rootDens ν θ₀) (fun _ => Real.sqrt_nonneg _)
    hLm ENNReal.toReal_nonneg (ENNReal.ofReal_toReal hW).ge
    (fun g => S.measurable_rootDens ν (θ₀ + g)) (fun _ _ => Real.sqrt_nonneg _)
    (S.dqm_mk (hac θ₀) hℓm hdqm) ε hε
  refine ⟨δ, hδ, fun g hg => (le_of_eq (lintegral_congr_ae ?_)).trans (h g hg)⟩
  filter_upwards [S.mixRootDens_ae_eq ν (θ₀ + g), S.mixRootDens_ae_eq ν θ₀,
    S.one_sub_oracle_mul_ae hP₀ (hac θ₀), S.ae_inner_mul_rootDens_eq (hac θ₀) hℓm]
    with x h1 h2 h3 h4
  rw [mul_assoc (1 / 2 * ⟪g, ℓ x⟫_ℝ), h3, h1, h2, half_mul_mul_eq (h4 g)]

/-- **Lemma S.4, corrected** (PDF p. 50): `h(p₀ + p_{θ₀+g}, p₀ + p_{θ₀})² =
∫ p_{θ₀}/(p₀ + p_{θ₀}) (√p_{θ₀+g} − √p_{θ₀})² dν + o(‖g‖²)` along a DQM family, with the weight
`0` where `p₀ + p_{θ₀} = 0`. -/
theorem abs_hellSq_mixture_sub_integral_le {ν : Measure 𝒳} [SigmaFinite ν] {θ₀ : E} {ℓ : 𝒳 → E}
    (hP₀ : S.P₀ ≪ ν)
    (hac : ∀ θ, S.model θ ≪ ν) (hℓ : MemLp ℓ 2 (S.model θ₀)) (hdqm : S.DQM ν θ₀ ℓ) :
    ∀ ε > 0, ∃ δ > 0, ∀ g : E, ‖g‖ < δ →
      |(hellSq (S.P₀ + S.model (θ₀ + g)) (S.P₀ + S.model θ₀)).toReal -
        ∫ x, ((S.model θ₀).rnDeriv ν x).toReal / ((S.P₀ + S.model θ₀).rnDeriv ν x).toReal *
          (S.rootDens ν (θ₀ + g) x - S.rootDens ν θ₀ x) ^ 2 ∂ν| ≤
        ε * ‖g‖ ^ 2 := by
  have hℓm := hℓ.aestronglyMeasurable
  have hLm : Measurable (hℓm.mk ℓ) := hℓm.stronglyMeasurable_mk.measurable
  have hW := S.lintegral_norm_sq_mul_rootDens_sq_ne_top (hac θ₀) hLm (hℓ.ae_eq hℓm.ae_eq_mk)
  have hp₀m : Measurable fun x => (S.P₀.rnDeriv ν x).toReal :=
    (Measure.measurable_rnDeriv _ _).ennreal_toReal
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := core_hellSq (μ := ν) (u := fun g => S.rootDens ν (θ₀ + g)) hp₀m
    (fun _ => ENNReal.toReal_nonneg) (S.measurable_rootDens ν θ₀) (fun _ => Real.sqrt_nonneg _)
    hLm ENNReal.toReal_nonneg (ENNReal.ofReal_toReal hW).ge
    (fun g => S.measurable_rootDens ν (θ₀ + g)) (fun _ _ => Real.sqrt_nonneg _)
    (S.dqm_mk (hac θ₀) hℓm hdqm) ε hε
  refine ⟨δ, hδ, fun g hg => ?_⟩
  have hac' : ∀ θ, S.P₀ + S.model θ ≪ ν := fun θ => hP₀.add_left (hac θ)
  have hGm : Measurable fun x => (Real.sqrt ((S.P₀.rnDeriv ν x).toReal +
      S.rootDens ν (θ₀ + g) x ^ 2) - Real.sqrt ((S.P₀.rnDeriv ν x).toReal +
        S.rootDens ν θ₀ x ^ 2)) ^ 2 :=
    (((hp₀m.add ((S.measurable_rootDens ν (θ₀ + g)).pow_const 2)).sqrt).sub
      ((hp₀m.add ((S.measurable_rootDens ν θ₀).pow_const 2)).sqrt)).pow_const 2
  have hH : (hellSq (S.P₀ + S.model (θ₀ + g)) (S.P₀ + S.model θ₀)).toReal =
      ∫ x, (Real.sqrt ((S.P₀.rnDeriv ν x).toReal + S.rootDens ν (θ₀ + g) x ^ 2) -
        Real.sqrt ((S.P₀.rnDeriv ν x).toReal + S.rootDens ν θ₀ x ^ 2)) ^ 2 ∂ν := by
    rw [hellSq_eq_lintegral_of_withDensity (Measure.measurable_rnDeriv _ _)
      (Measure.measurable_rnDeriv _ _) (Measure.withDensity_rnDeriv_eq _ _ (hac' _)).symm
      (Measure.withDensity_rnDeriv_eq _ _ (hac' _)).symm,
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => sq_nonneg _)
        hGm.aestronglyMeasurable]
    congr 1
    refine lintegral_congr_ae ?_
    filter_upwards [S.mixRootDens_ae_eq ν (θ₀ + g), S.mixRootDens_ae_eq ν θ₀] with x h1 h2
    rw [mixRootDens] at h1 h2
    rw [h1, h2]
  have hw : ∫ x, ((S.model θ₀).rnDeriv ν x).toReal / ((S.P₀ + S.model θ₀).rnDeriv ν x).toReal *
      (S.rootDens ν (θ₀ + g) x - S.rootDens ν θ₀ x) ^ 2 ∂ν =
      ∫ x, (S.rootDens ν θ₀ x / Real.sqrt ((S.P₀.rnDeriv ν x).toReal +
        S.rootDens ν θ₀ x ^ 2)) ^ 2 * (S.rootDens ν (θ₀ + g) x - S.rootDens ν θ₀ x) ^ 2 ∂ν := by
    refine integral_congr_ae ?_
    filter_upwards [S.toReal_rnDeriv_add_ae ν θ₀] with x hx
    have hq : S.rootDens ν θ₀ x ^ 2 = ((S.model θ₀).rnDeriv ν x).toReal :=
      Real.sq_sqrt ENNReal.toReal_nonneg
    rw [hx, div_pow, Real.sq_sqrt (add_nonneg ENNReal.toReal_nonneg (sq_nonneg _)), hq]
  rw [hH, hw]
  exact h g hg

end Setting

end Adversarial
