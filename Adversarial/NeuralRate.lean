/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/

import Adversarial.HierNet

/-!
# Proposition S.3.a: rate of the neural network discriminator

Online Appendix, Assumption S.4 and Proposition S.3 with its proof (PDF pp. 57–59). The printed
calibration of the sieve `Λ(H^(l)_{M*,d*,d,α})`:

* `nnRate`: `δ_n = [(log n)^{(p + 2d*(2q+3))/p} / n]^{p/(2p+d*)}`;
* `nnWidth`: `M* = ⌈C(d*+q, d*)(q+1)([(log δ_n)^{2(2q+3)}/δ_n]^{1/p} + 1)^{d*}⌉`;
* `nnWeightBound`: `α = [(log δ_n)^{2(2q+3)}/δ_n]^{(d* + p(2q+3) + 1)/p} · log n / δ_n²`.

The calibration meets the rate condition (2) of the proof of Proposition S.3
(`eventually_entropyMajorant_nnRate_le`), and Proposition S.3.a follows from Theorem S.1
(`Setting.neuralNet_discriminator_rate`).

With `R = (log δ_n)^{2(2q+3)}/δ_n` and `λ = (log n)^{(p + 2d*(2q+3))/p}`: eventually
`1/n ≤ δ_n ≤ e⁻¹`, and `n δ_n² δ_n^{d*/p} = λ`. Hence `M* + 1 ≲ R^{d*/p}` and
`R^{d*/p} log n ≤ λ δ_n^{−d*/p} = n δ_n²`, while `hierBase`, `α`, and `δ_n⁻¹` are at most powers of
`n`, so `log(a_n/δ_n² + 2) ≲ log n`. The number `s` of coefficients is `≲ M* + 1`, so
`J̄(δ_n) = δ_n(√(1 + s log(a_n/δ_n² + 2)) + √(2s)) ≲ δ_n √(n δ_n²) = δ_n² √n`.
-/

universe u

namespace Adversarial

open MeasureTheory Filter
open EmpiricalProcess.MEstimators (BoundedOuterProb)

/-- `δ_n = [(log n)^{(p + 2d*(2q+3))/p} / n]^{p/(2p+d*)}`. -/
noncomputable def nnRate (p : ℝ) (q dstar n : ℕ) : ℝ :=
  (Real.log n ^ ((p + 2 * dstar * (2 * q + 3)) / p) / n) ^ (p / (2 * p + dstar))

/-- `M* = ⌈C(d*+q, d*)(q+1)([(log δ_n)^{2(2q+3)}/δ_n]^{1/p} + 1)^{d*}⌉`. -/
noncomputable def nnWidth (p : ℝ) (q dstar n : ℕ) : ℕ :=
  ⌈((dstar + q).choose dstar : ℝ) * (q + 1) *
    ((Real.log (nnRate p q dstar n) ^ (2 * (2 * q + 3)) / nnRate p q dstar n) ^ (1 / p) + 1) ^
      dstar⌉₊

/-- `α = [(log δ_n)^{2(2q+3)}/δ_n]^{(d* + p(2q+3) + 1)/p} · log n / δ_n²`. -/
noncomputable def nnWeightBound (p : ℝ) (q dstar n : ℕ) : ℝ :=
  (Real.log (nnRate p q dstar n) ^ (2 * (2 * q + 3)) / nnRate p q dstar n) ^
      ((dstar + p * (2 * q + 3) + 1) / p) * Real.log n / nnRate p q dstar n ^ 2

/-! ### The rate `δ_n` -/

/-- `δ_n ≥ 0` for every `n`: the base `(log n)^c / n` is nonnegative. -/
private theorem nnRate_nonneg (p : ℝ) (q dstar n : ℕ) : 0 ≤ nnRate p q dstar n :=
  Real.rpow_nonneg (div_nonneg (Real.rpow_nonneg (Real.log_natCast_nonneg n) _)
    (Nat.cast_nonneg n)) _

/-- `(log n)^c / n → 0`. -/
private theorem tendsto_log_rpow_div (c : ℝ) :
    Tendsto (fun n : ℕ => Real.log n ^ c / n) atTop (nhds 0) := by
  refine (((isLittleO_log_rpow_rpow_atTop c one_pos).tendsto_div_nhds_zero).comp
    tendsto_natCast_atTop_atTop).congr fun n => ?_
  simp only [Function.comp_apply, Real.rpow_one]

/-- Eventually `log n ≥ 1` and `1/n ≤ δ_n ≤ e⁻¹`. -/
private theorem eventually_nnRate {p : ℝ} (hp : 0 < p) (q dstar : ℕ) : ∀ᶠ n : ℕ in atTop,
    0 < n ∧ 1 ≤ Real.log n ∧ (n : ℝ)⁻¹ ≤ nnRate p q dstar n ∧
      nnRate p q dstar n ≤ Real.exp (-1) := by
  have hd : (0 : ℝ) ≤ dstar := Nat.cast_nonneg dstar
  have he : 0 ≤ (p + 2 * dstar * (2 * q + 3)) / p := by positivity
  have hβ : 0 < p / (2 * p + dstar) := by positivity
  have hβ1 : p / (2 * p + dstar) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  have hx := tendsto_log_rpow_div ((p + 2 * dstar * (2 * q + 3)) / p)
  have hδ : Tendsto (fun n : ℕ => nnRate p q dstar n) atTop (nhds 0) := by
    have := hx.rpow_const (Or.inr hβ.le)
    rwa [Real.zero_rpow hβ.ne'] at this
  filter_upwards [eventually_gt_atTop 0,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1,
    hx.eventually_lt_const one_pos, hδ.eventually_lt_const (Real.exp_pos (-1))]
    with n hn hL hx1 hδe
  refine ⟨hn, hL, ?_, hδe.le⟩
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hlam : 1 ≤ Real.log n ^ ((p + 2 * dstar * (2 * q + 3)) / p) := Real.one_le_rpow hL he
  have hx0 : 0 < Real.log n ^ ((p + 2 * dstar * (2 * q + 3)) / p) / n := by positivity
  calc (n : ℝ)⁻¹ ≤ Real.log n ^ ((p + 2 * dstar * (2 * q + 3)) / p) / n := by
        rw [inv_eq_one_div]
        exact div_le_div_of_nonneg_right hlam hn'.le
    _ = (Real.log n ^ ((p + 2 * dstar * (2 * q + 3)) / p) / n) ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ ≤ nnRate p q dstar n := Real.rpow_le_rpow_of_exponent_ge hx0 hx1.le hβ1

/-- `n δ_n² δ_n^{d*/p} = (log n)^{(p + 2d*(2q+3))/p}`, since `δ_n^{(2p+d*)/p} = (log n)^{⋯}/n`. -/
private theorem natCast_mul_nnRate_sq {p : ℝ} (hp : 0 < p) (q dstar : ℕ) {n : ℕ} (hn : 0 < n) :
    (n : ℝ) * nnRate p q dstar n ^ 2 * nnRate p q dstar n ^ ((dstar : ℝ) / p) =
      Real.log n ^ ((p + 2 * dstar * (2 * q + 3)) / p) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hx : 0 ≤ Real.log n ^ ((p + 2 * dstar * (2 * q + 3)) / p) / n :=
    div_nonneg (Real.rpow_nonneg (Real.log_natCast_nonneg n) _) hn'.le
  have hβ : p / (2 * p + dstar) * (2 + dstar / p) = 1 := by
    field_simp
  rw [mul_assoc, ← Real.rpow_two, ← Real.rpow_add' (nnRate_nonneg p q dstar n)
    (by positivity), nnRate, ← Real.rpow_mul hx, hβ, Real.rpow_one, mul_div_cancel₀ _ hn'.ne']

/-! ### The calibration -/

/-- With `R = (log δ)^{2(2q+3)}/δ`: if `log n ≥ 1`, `1/n ≤ δ ≤ e⁻¹`, and
`n δ² δ^{d*/p} = (log n)^{(p + 2d*(2q+3))/p}`, then `1 ≤ R ≤ n^{2(2q+3)+1}` and
`(R^{1/p})^{d*} log n ≤ n δ²`, since `log(1/δ) ≤ log n`. -/
private theorem ratio_facts {p δ : ℝ} (hp : 0 < p) (q dstar : ℕ) {n : ℕ} (hn : 0 < n)
    (hL : 1 ≤ Real.log n) (hδ1 : (n : ℝ)⁻¹ ≤ δ) (hδ2 : δ ≤ Real.exp (-1))
    (hid : (n : ℝ) * δ ^ 2 * δ ^ ((dstar : ℝ) / p) =
      Real.log n ^ ((p + 2 * dstar * (2 * q + 3)) / p)) :
    1 ≤ Real.log δ ^ (2 * (2 * q + 3)) / δ ∧
      Real.log δ ^ (2 * (2 * q + 3)) / δ ≤ (n : ℝ) ^ (2 * (2 * q + 3) + 1) ∧
      ((Real.log δ ^ (2 * (2 * q + 3)) / δ) ^ (1 / p)) ^ dstar * Real.log n ≤ n * δ ^ 2 := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hd : (0 : ℝ) ≤ dstar := Nat.cast_nonneg dstar
  have hδ0 : 0 < δ := (inv_pos.2 hn').trans_le hδ1
  have hδle : δ ≤ 1 := hδ2.trans (Real.exp_le_one_iff.2 (by norm_num))
  have hlogδ : Real.log δ ≤ -1 := (Real.log_le_iff_le_exp hδ0).2 hδ2
  have hlogδn : -Real.log δ ≤ Real.log n := by
    have := Real.log_le_log (inv_pos.2 hn') hδ1
    rw [Real.log_inv] at this
    linarith
  have hpow : Real.log δ ^ (2 * (2 * q + 3)) = (-Real.log δ) ^ (2 * (2 * q + 3)) :=
    ((even_two_mul _).neg_pow _).symm
  have hk : (0 : ℝ) ≤ (-Real.log δ) ^ (2 * (2 * q + 3)) := by
    have : (0 : ℝ) ≤ -Real.log δ := by linarith
    positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [hpow, le_div_iff₀ hδ0, one_mul]
    exact hδle.trans (one_le_pow₀ (by linarith))
  · have hnδ : 1 ≤ (n : ℝ) * δ := (inv_le_iff_one_le_mul₀' hn').1 hδ1
    rw [hpow, div_le_iff₀ hδ0, pow_succ, mul_assoc]
    calc (-Real.log δ) ^ (2 * (2 * q + 3)) ≤ (n : ℝ) ^ (2 * (2 * q + 3)) :=
          pow_le_pow_left₀ (by linarith) (hlogδn.trans (Real.log_le_self hn'.le)) _
      _ ≤ (n : ℝ) ^ (2 * (2 * q + 3)) * (n * δ) := le_mul_of_one_le_right (by positivity) hnδ
  · set r := (dstar : ℝ) / p with hr
    have hr0 : 0 ≤ r := by positivity
    have hδr : 0 < δ ^ r := Real.rpow_pos_of_pos hδ0 r
    have hL0 : 0 ≤ Real.log n := by linarith
    have hexp : (Real.log n ^ (2 * (2 * q + 3))) ^ r * Real.log n =
        Real.log n ^ ((p + 2 * dstar * (2 * q + 3)) / p) := by
      rw [← Real.rpow_natCast_mul hL0, ← Real.rpow_add_one (by linarith)]
      congr 1
      rw [hr]
      push_cast
      field_simp
      ring
    rw [← Real.rpow_mul_natCast (hpow ▸ div_nonneg hk hδ0.le),
      show 1 / p * (dstar : ℝ) = r by rw [hr]; ring, hpow, Real.div_rpow hk hδ0.le]
    calc ((-Real.log δ) ^ (2 * (2 * q + 3))) ^ r / δ ^ r * Real.log n ≤
          (Real.log n ^ (2 * (2 * q + 3))) ^ r / δ ^ r * Real.log n := by
          gcongr
          linarith
      _ = (n : ℝ) * δ ^ 2 := by
          rw [div_mul_eq_mul_div, hexp, ← hid, mul_div_assoc, div_self hδr.ne', mul_one]

/-- `R_n = (log δ_n)^{2(2q+3)}/δ_n ≥ 0` for every `n`. -/
private theorem nnRatio_nonneg (p : ℝ) (q dstar n : ℕ) :
    0 ≤ Real.log (nnRate p q dstar n) ^ (2 * (2 * q + 3)) / nnRate p q dstar n :=
  div_nonneg ((even_two_mul _).pow_nonneg _) (nnRate_nonneg p q dstar n)

/-- `α_n ≥ 0` for every `n`. -/
private theorem nnWeightBound_nonneg (p : ℝ) (q dstar n : ℕ) : 0 ≤ nnWeightBound p q dstar n :=
  div_nonneg (mul_nonneg (Real.rpow_nonneg (nnRatio_nonneg p q dstar n) _)
    (Real.log_natCast_nonneg n)) (sq_nonneg _)

/-- `hierBase M* d* d K α_n ≥ 0` for every `n`. -/
private theorem nnHierBase_nonneg (p : ℝ) (q dstar d K n : ℕ) :
    0 ≤ hierBase (nnWidth p q dstar n) dstar d K (nnWeightBound p q dstar n) := by
  have := nnWeightBound_nonneg p q dstar n
  unfold hierBase
  positivity

/-- `M* + 1 ≤ (C(d*+q, d*)(q+1)2^{d*} + 2) ρ^{d*}` for `ρ = R^{1/p} ≥ 1`, by
`ρ + 1 ≤ 2ρ`. -/
private theorem nnWidth_add_one_le (p : ℝ) (q dstar n : ℕ)
    (hρ : 1 ≤ (Real.log (nnRate p q dstar n) ^ (2 * (2 * q + 3)) / nnRate p q dstar n) ^
      (1 / p)) :
    (nnWidth p q dstar n : ℝ) + 1 ≤ (((dstar + q).choose dstar : ℝ) * (q + 1) * 2 ^ dstar + 2) *
      ((Real.log (nnRate p q dstar n) ^ (2 * (2 * q + 3)) / nnRate p q dstar n) ^ (1 / p)) ^
        dstar := by
  unfold nnWidth
  set ρ := (Real.log (nnRate p q dstar n) ^ (2 * (2 * q + 3)) / nnRate p q dstar n) ^ (1 / p)
  set B : ℝ := ((dstar + q).choose dstar : ℝ) * (q + 1)
  have hB0 : 0 ≤ B := by positivity
  have hρ0 : 0 ≤ ρ := by linarith
  have h1 := Nat.ceil_lt_add_one (show 0 ≤ B * (ρ + 1) ^ dstar by positivity)
  have h3 : (ρ + 1) ^ dstar ≤ 2 ^ dstar * ρ ^ dstar := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  have h4 : 1 ≤ ρ ^ dstar := one_le_pow₀ hρ
  nlinarith [mul_le_mul_of_nonneg_left h3 hB0]

/-- Eventually `0 < δ_n ≤ 1`, `log n ≥ 1`, `n δ_n² ≥ 1`, and `(M* + 1) log n ≤ c n δ_n²`. -/
private theorem eventually_nnWidth {p : ℝ} (hp : 0 < p) (q dstar : ℕ) : ∀ᶠ n : ℕ in atTop,
    0 < nnRate p q dstar n ∧ nnRate p q dstar n ≤ 1 ∧ 1 ≤ Real.log n ∧
      1 ≤ (n : ℝ) * nnRate p q dstar n ^ 2 ∧
      ((nnWidth p q dstar n : ℝ) + 1) * Real.log n ≤
        (((dstar + q).choose dstar : ℝ) * (q + 1) * 2 ^ dstar + 2) *
          (n * nnRate p q dstar n ^ 2) := by
  filter_upwards [eventually_nnRate hp q dstar] with n ⟨hn, hL, hδ1, hδ2⟩
  obtain ⟨hR1, -, hkey⟩ :=
    ratio_facts hp q dstar hn hL hδ1 hδ2 (natCast_mul_nnRate_sq hp q dstar hn)
  have hρ : 1 ≤ (Real.log (nnRate p q dstar n) ^ (2 * (2 * q + 3)) / nnRate p q dstar n) ^
      (1 / p) := Real.one_le_rpow hR1 (by positivity)
  have hM := nnWidth_add_one_le p q dstar n hρ
  have hρd := one_le_pow₀ (n := dstar) hρ
  have hL0 : 0 ≤ Real.log n := by linarith
  refine ⟨(inv_pos.2 (Nat.cast_pos.2 hn)).trans_le hδ1,
    hδ2.trans (Real.exp_le_one_iff.2 (by norm_num)), hL, by nlinarith, ?_⟩
  calc ((nnWidth p q dstar n : ℝ) + 1) * Real.log n ≤
      (((dstar + q).choose dstar : ℝ) * (q + 1) * 2 ^ dstar + 2) *
        ((Real.log (nnRate p q dstar n) ^ (2 * (2 * q + 3)) / nnRate p q dstar n) ^ (1 / p)) ^
          dstar * Real.log n := mul_le_mul_of_nonneg_right hM hL0
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hkey (by positivity)

/-! ### Polynomial bounds -/

/-- `|f n| ≤ n^N` for all large `n`, for some `N`. -/
private def PolyBound (f : ℕ → ℝ) : Prop :=
  ∃ N : ℕ, ∀ᶠ n : ℕ in atTop, |f n| ≤ (n : ℝ) ^ N

/-- Constants are polynomially bounded. -/
private theorem PolyBound.const (c : ℝ) : PolyBound fun _ => c :=
  ⟨1, (tendsto_natCast_atTop_atTop.eventually_ge_atTop |c|).mono fun n hn => by rwa [pow_one]⟩

/-- A sequence dominated in absolute value by a polynomially bounded one. -/
private theorem PolyBound.mono {f g : ℕ → ℝ} (hf : PolyBound f)
    (h : ∀ᶠ n in atTop, |g n| ≤ |f n|) : PolyBound g := by
  obtain ⟨N, hN⟩ := hf
  exact ⟨N, (h.and hN).mono fun n hn => hn.1.trans hn.2⟩

/-- Polynomial bounds pass to an equal sequence. -/
private theorem PolyBound.congr {f g : ℕ → ℝ} (hf : PolyBound f) (h : ∀ n, f n = g n) :
    PolyBound g :=
  hf.mono (Eventually.of_forall fun n => (h n).symm ▸ le_rfl)

/-- `|f + g| ≤ n^a + n^b ≤ n^{a+b+1}` for `n ≥ 2`. -/
private theorem PolyBound.add {f g : ℕ → ℝ} (hf : PolyBound f) (hg : PolyBound g) :
    PolyBound fun n => f n + g n := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  refine ⟨a + b + 1, ?_⟩
  filter_upwards [ha, hb, eventually_ge_atTop 2] with n hfn hgn hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (n : ℝ) ^ a ≤ n ^ (a + b) := pow_le_pow_right₀ hn1 (by omega)
  have h2 : (n : ℝ) ^ b ≤ n ^ (a + b) := pow_le_pow_right₀ hn1 (by omega)
  have h3 : (0 : ℝ) ≤ n ^ (a + b) := by positivity
  rw [pow_succ]
  nlinarith [mul_le_mul_of_nonneg_left hn2 h3, abs_add_le (f n) (g n)]

/-- `|fg| ≤ n^{a+b}`. -/
private theorem PolyBound.mul {f g : ℕ → ℝ} (hf : PolyBound f) (hg : PolyBound g) :
    PolyBound fun n => f n * g n := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  refine ⟨a + b, ?_⟩
  filter_upwards [ha, hb] with n h1 h2
  rw [pow_add, abs_mul]
  exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)

/-- `|f^k| ≤ n^{ak}`. -/
private theorem PolyBound.pow {f : ℕ → ℝ} (hf : PolyBound f) (k : ℕ) :
    PolyBound fun n => f n ^ k := by
  obtain ⟨a, ha⟩ := hf
  refine ⟨a * k, ?_⟩
  filter_upwards [ha] with n h1
  rw [pow_mul, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) h1 k

/-- `|f^r| ≤ |f|^r ≤ n^{ar} ≤ n^{⌈ar⌉}` for `r ≥ 0`. -/
private theorem PolyBound.rpow {f : ℕ → ℝ} (hf : PolyBound f) {r : ℝ} (hr : 0 ≤ r) :
    PolyBound fun n => f n ^ r := by
  obtain ⟨a, ha⟩ := hf
  refine ⟨⌈(a : ℝ) * r⌉₊, ?_⟩
  filter_upwards [ha, eventually_ge_atTop 1] with n h1 hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  calc |f n ^ r| ≤ |f n| ^ r := Real.abs_rpow_le_abs_rpow _ _
    _ ≤ ((n : ℝ) ^ a) ^ r := Real.rpow_le_rpow (abs_nonneg _) h1 hr
    _ = (n : ℝ) ^ ((a : ℝ) * r) := by rw [Real.rpow_natCast_mul (by positivity)]
    _ ≤ (n : ℝ) ^ (⌈(a : ℝ) * r⌉₊ : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 (Nat.le_ceil _)
    _ = (n : ℝ) ^ ⌈(a : ℝ) * r⌉₊ := Real.rpow_natCast _ _

/-- A polynomial bound on a positive sequence gives `log f ≤ c log n`. -/
private theorem PolyBound.log_le {f : ℕ → ℝ} (hf : PolyBound f)
    (hf0 : ∀ᶠ n in atTop, 0 < f n) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ᶠ n : ℕ in atTop, Real.log (f n) ≤ c * Real.log n := by
  obtain ⟨a, ha⟩ := hf
  refine ⟨a, Nat.cast_nonneg a, ?_⟩
  filter_upwards [ha, hf0] with n h1 h2
  rw [← Real.log_pow]
  exact Real.log_le_log h2 ((le_abs_self _).trans h1)

/-- `log(a_n/δ_n² + 2) ≤ c log n`: `hierBase`, `α_n`, and `δ_n⁻¹` are at most powers of `n`. -/
private theorem eventually_log_le {p : ℝ} (hp : 0 < p) (q dstar d K l : ℕ) {c₀ : ℝ}
    (hc₀ : 0 ≤ c₀) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ᶠ n : ℕ in atTop,
      Real.log (8 * (4 * hierBase (nnWidth p q dstar n) dstar d K (nnWeightBound p q dstar n)) ^
          (4 * (l + 1)) * nnWeightBound p q dstar n * c₀ / nnRate p q dstar n ^ 2 + 2) ≤
        c * Real.log n := by
  have hev := eventually_nnRate hp q dstar
  have hn : PolyBound fun n => (n : ℝ) :=
    ⟨1, Eventually.of_forall fun n => by rw [pow_one, abs_of_nonneg (Nat.cast_nonneg n)]⟩
  have hδ : PolyBound fun n => (nnRate p q dstar n)⁻¹ :=
    ⟨1, hev.mono fun n ⟨hn, _, hδ1, _⟩ => by
      rw [pow_one, abs_of_nonneg (inv_nonneg.2 (nnRate_nonneg p q dstar n))]
      exact inv_le_of_inv_le₀ (Nat.cast_pos.2 hn) hδ1⟩
  have hlog : PolyBound fun n => Real.log n :=
    ⟨1, Eventually.of_forall fun n => by
      rw [pow_one, abs_of_nonneg (Real.log_natCast_nonneg n)]
      exact Real.log_le_self (Nat.cast_nonneg n)⟩
  have hR : PolyBound fun n =>
      Real.log (nnRate p q dstar n) ^ (2 * (2 * q + 3)) / nnRate p q dstar n :=
    ⟨2 * (2 * q + 3) + 1, hev.mono fun n ⟨hn, hL, hδ1, hδ2⟩ => by
      rw [abs_of_nonneg (nnRatio_nonneg p q dstar n)]
      exact (ratio_facts hp q dstar hn hL hδ1 hδ2 (natCast_mul_nnRate_sq hp q dstar hn)).2.1⟩
  have hα : PolyBound fun n => nnWeightBound p q dstar n :=
    (((hR.rpow (r := (dstar + p * (2 * q + 3) + 1) / p) (by positivity)).mul hlog).mul
      (hδ.pow 2)).congr fun n => by
        simp only [nnWeightBound, inv_pow, div_eq_mul_inv]
  set c₂ : ℝ := ((dstar + q).choose dstar : ℝ) * (q + 1) * 2 ^ dstar + 2
  have hc₂0 : 0 ≤ c₂ := by positivity
  have hM : PolyBound fun n => (nnWidth p q dstar n : ℝ) :=
    ((PolyBound.const c₂).mul hn).mono ((eventually_nnWidth hp q dstar).mono
      fun n ⟨hδ0, hδ1, hL, _, hM⟩ => by
        have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        have hM0 : (0 : ℝ) ≤ nnWidth p q dstar n := Nat.cast_nonneg _
        rw [abs_of_nonneg hM0, abs_of_nonneg (by positivity)]
        calc (nnWidth p q dstar n : ℝ) ≤ ((nnWidth p q dstar n : ℝ) + 1) * Real.log n := by
              nlinarith
          _ ≤ c₂ * (n * nnRate p q dstar n ^ 2) := hM
          _ ≤ c₂ * n := mul_le_mul_of_nonneg_left
              (mul_le_of_le_one_right hn0 (pow_le_one₀ hδ0.le hδ1)) hc₂0)
  have hZ : PolyBound fun n =>
      hierBase (nnWidth p q dstar n) dstar d K (nnWeightBound p q dstar n) :=
    (((PolyBound.const 1).add hα).mul
      (hM.add (PolyBound.const (5 * dstar + d + K + 2)))).congr fun n => by
        simp only [hierBase]
        ring
  have hf := (((((PolyBound.const 8).mul (((PolyBound.const 4).mul hZ).pow (4 * (l + 1)))).mul
    hα).mul (PolyBound.const c₀)).mul (hδ.pow 2)).add (PolyBound.const 2)
  refine (hf.congr fun n => ?_).log_le (Eventually.of_forall fun n => ?_)
  · simp only [div_eq_mul_inv, inv_pow]
  · have hα0 := nnWeightBound_nonneg p q dstar n
    have hZ0 := nnHierBase_nonneg p q dstar d K n
    positivity

/-- The printed calibration meets the rate condition (2) (PDF p. 59). -/
theorem eventually_entropyMajorant_nnRate_le {p : ℝ} (hp : 0 < p) (q dstar d K l : ℕ)
    {c₀ : ℝ} (hc₀ : 0 ≤ c₀) :
    ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
      entropyMajorant (Fintype.card (HierNetIdx (nnWidth p q dstar n) dstar d K l))
          (8 * (4 * hierBase (nnWidth p q dstar n) dstar d K (nnWeightBound p q dstar n)) ^
            (4 * (l + 1)) * nnWeightBound p q dstar n * c₀) (nnRate p q dstar n) ≤
        C * nnRate p q dstar n ^ 2 * Real.sqrt n := by
  obtain ⟨c₃, hc₃, hlog⟩ := eventually_log_le hp q dstar d K l hc₀
  set c₁ : ℝ := ((K : ℝ) * dstar + K + 1) ^ l * (2 + 4 * dstar * (d + dstar + 2))
  set c₂ : ℝ := ((dstar + q).choose dstar : ℝ) * (q + 1) * 2 ^ dstar + 2
  have hc₁0 : 0 ≤ c₁ := by positivity
  have hc₂0 : 0 ≤ c₂ := by positivity
  set A := c₁ * c₂ * (c₃ + 2) with hA
  have hA0 : 0 ≤ A := by positivity
  refine ⟨2 * Real.sqrt (1 + A), ?_⟩
  filter_upwards [eventually_nnWidth hp q dstar, hlog] with n ⟨hδ, _, hL, hT, hM⟩ hlogn
  set δ := nnRate p q dstar n
  set M := nnWidth p q dstar n
  set a := 8 * (4 * hierBase M dstar d K (nnWeightBound p q dstar n)) ^ (4 * (l + 1)) *
    nnWeightBound p q dstar n * c₀
  set s : ℝ := (Fintype.card (HierNetIdx M dstar d K l) : ℝ)
  set T := (n : ℝ) * δ ^ 2 with hTdef
  have hs1 : s ≤ c₁ * ((M : ℝ) + 1) := by
    have h := (Nat.cast_le (α := ℝ)).2 (card_hierNetIdx_le M dstar d K l)
    push_cast at h
    exact h
  have hs0 : 0 ≤ s := Nat.cast_nonneg _
  have hL0 : 0 ≤ Real.log n := by linarith
  have hT0 : 0 ≤ T := by linarith
  -- `s log n ≲ n δ²`, by `card_hierNetIdx_le` and the bound on `M*`
  have hsL : s * Real.log n ≤ c₁ * c₂ * T :=
    calc s * Real.log n ≤ c₁ * ((M : ℝ) + 1) * Real.log n := mul_le_mul_of_nonneg_right hs1 hL0
      _ = c₁ * (((M : ℝ) + 1) * Real.log n) := by ring
      _ ≤ c₁ * (c₂ * T) := mul_le_mul_of_nonneg_left hM hc₁0
      _ = c₁ * c₂ * T := by ring
  have hAT : (1 + A) * T = T + c₃ * (c₁ * c₂ * T) + 2 * (c₁ * c₂ * T) := by rw [hA]; ring
  have hcT : 0 ≤ c₁ * c₂ * T := by positivity
  have h1 : 1 + s * Real.log (a / δ ^ 2 + 2) ≤ (1 + A) * T := by
    have : s * Real.log (a / δ ^ 2 + 2) ≤ c₃ * (c₁ * c₂ * T) :=
      calc s * Real.log (a / δ ^ 2 + 2) ≤ s * (c₃ * Real.log n) :=
            mul_le_mul_of_nonneg_left hlogn hs0
        _ = c₃ * (s * Real.log n) := by ring
        _ ≤ c₃ * (c₁ * c₂ * T) := mul_le_mul_of_nonneg_left hsL hc₃
    linarith [mul_nonneg hc₃ hcT]
  have h2 : 2 * s ≤ (1 + A) * T := by
    have : s ≤ s * Real.log n := le_mul_of_one_le_right hs0 hL
    linarith [mul_nonneg hc₃ hcT]
  have hsqT : Real.sqrt T = Real.sqrt n * δ := by
    rw [hTdef, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hδ.le]
  unfold entropyMajorant
  calc δ * (Real.sqrt (1 + s * Real.log (a / δ ^ 2 + 2)) + Real.sqrt (2 * s)) ≤
      δ * (Real.sqrt ((1 + A) * T) + Real.sqrt ((1 + A) * T)) := by
        gcongr
    _ = 2 * Real.sqrt (1 + A) * δ ^ 2 * Real.sqrt n := by
        rw [Real.sqrt_mul (by linarith) T, hsqT]
        ring

/-! ### The calibration of Bauer and Kohler's sequences -/

/-- `a_n = (log δ_n)²` (PDF p. 59). -/
noncomputable def nnCube (p : ℝ) (q dstar n : ℕ) : ℝ := Real.log (nnRate p q dstar n) ^ 2

/-- B&K's integer `M_n = ⌊[(log δ_n)^{2(2q+3)}/δ_n]^{1/p}⌋` (PDF p. 59, rounded down). -/
noncomputable def nnMesh (p : ℝ) (q dstar n : ℕ) : ℕ :=
  ⌊(Real.log (nnRate p q dstar n) ^ (2 * (2 * q + 3)) / nnRate p q dstar n) ^ (1 / p)⌋₊

/-- `δ_n → 0`. -/
private theorem tendsto_nnRate {p : ℝ} (hp : 0 < p) (q dstar : ℕ) :
    Tendsto (nnRate p q dstar) atTop (nhds 0) := by
  have hβ : 0 < p / (2 * p + dstar) := by positivity
  have := (tendsto_log_rpow_div ((p + 2 * dstar * (2 * q + 3)) / p)).rpow_const (Or.inr hβ.le)
  rwa [Real.zero_rpow hβ.ne'] at this

/-- `−log δ_n → ∞`, since `δ_n → 0` through positive values. -/
private theorem tendsto_neg_log_nnRate {p : ℝ} (hp : 0 < p) (q dstar : ℕ) :
    Tendsto (fun n => -Real.log (nnRate p q dstar n)) atTop atTop := by
  have h0 : Tendsto (nnRate p q dstar) atTop (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_nnRate hp q dstar, (eventually_nnRate hp q dstar).mono
      fun n h => (inv_pos.2 (Nat.cast_pos.2 h.1)).trans_le h.2.2.1⟩
  exact tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp h0)

/-- `x ↦ (log x)^c/x = exp(c log log x − log x)` is antitone from `e^c` on, since
`c (log v − log u) ≤ c (v/u − 1) ≤ v − u` for `c ≤ u ≤ v`. -/
private theorem log_rpow_div_antitone {c : ℝ} (hc : 0 < c) {x y : ℝ} (hx : Real.exp c ≤ x)
    (hxy : x ≤ y) : Real.log y ^ c / y ≤ Real.log x ^ c / x := by
  have hx0 : 0 < x := (Real.exp_pos c).trans_le hx
  have hy0 : 0 < y := hx0.trans_le hxy
  have hu : c ≤ Real.log x := (Real.le_log_iff_exp_le hx0).2 hx
  have hu0 : 0 < Real.log x := hc.trans_le hu
  have huv : Real.log x ≤ Real.log y := Real.log_le_log hx0 hxy
  have hv0 : 0 < Real.log y := hu0.trans_le huv
  have key : ∀ z : ℝ, 0 < z → 0 < Real.log z →
      Real.log z ^ c / z = Real.exp (c * Real.log (Real.log z) - Real.log z) := by
    intro z hz hlz
    rw [Real.exp_sub, Real.exp_log hz, Real.rpow_def_of_pos hlz, mul_comm c]
  rw [key y hy0 hv0, key x hx0 hu0, Real.exp_le_exp]
  have hlog : Real.log (Real.log y) - Real.log (Real.log x) ≤ Real.log y / Real.log x - 1 := by
    rw [← Real.log_div hv0.ne' hu0.ne']
    exact Real.log_le_sub_one_of_pos (div_pos hv0 hu0)
  have h2 : c * (Real.log y / Real.log x - 1) ≤ Real.log y - Real.log x := by
    rw [div_sub_one hu0.ne', mul_div_assoc', div_le_iff₀ hu0]
    nlinarith [mul_nonneg (sub_nonneg.2 hu) (sub_nonneg.2 huv)]
  nlinarith [mul_le_mul_of_nonneg_left hlog hc.le]

/-- `δ_n` is antitone from `e^c` on, `c = (p + 2d*(2q+3))/p`. -/
private theorem nnRate_le_of_le {p : ℝ} (hp : 0 < p) (q dstar : ℕ) {m n : ℕ}
    (hm : Real.exp ((p + 2 * dstar * (2 * q + 3)) / p) ≤ m) (hmn : m ≤ n) :
    nnRate p q dstar n ≤ nnRate p q dstar m := by
  have hc : 0 < (p + 2 * dstar * (2 * q + 3)) / p := by positivity
  exact Real.rpow_le_rpow (div_nonneg (Real.rpow_nonneg (Real.log_natCast_nonneg n) _)
    (Nat.cast_nonneg n)) (log_rpow_div_antitone hc hm (Nat.cast_le.2 hmn)) (by positivity)

/-- For `0 < δ' ≤ δ ≤ e⁻¹`: `(log δ)^{2j} ≤ (log δ')^{2j}` and
`(log δ)^{2k}/δ ≤ (log δ')^{2k}/δ'`. -/
private theorem log_pow_facts {δ δ' : ℝ} (k : ℕ) (h0 : 0 < δ') (h1 : δ' ≤ δ)
    (h2 : δ ≤ Real.exp (-1)) :
    (∀ j : ℕ, Real.log δ ^ (2 * j) ≤ Real.log δ' ^ (2 * j)) ∧
      Real.log δ ^ (2 * k) / δ ≤ Real.log δ' ^ (2 * k) / δ' := by
  have hδ0 : 0 < δ := h0.trans_le h1
  have hl : Real.log δ ≤ -1 := (Real.log_le_iff_le_exp hδ0).2 h2
  have hll : Real.log δ' ≤ Real.log δ := Real.log_le_log h0 h1
  have hsq : ∀ j : ℕ, Real.log δ ^ (2 * j) ≤ Real.log δ' ^ (2 * j) := by
    intro j
    rw [← (even_two_mul j).neg_pow (Real.log δ), ← (even_two_mul j).neg_pow (Real.log δ')]
    exact pow_le_pow_left₀ (by linarith) (by linarith) _
  exact ⟨hsq, div_le_div₀ ((even_two_mul _).pow_nonneg _) (hsq k) h0 h1⟩

/-- `x/2 ≤ ⌊x⌋₊` for `x ≥ 1`. -/
private theorem half_le_floor {x : ℝ} (hx : 1 ≤ x) : x / 2 ≤ ⌊x⌋₊ := by
  have h1 : (1 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast (Nat.one_le_floor_iff x).2 hx
  have h2 := Nat.lt_floor_add_one x
  linarith

/-- For `0 < δ ≤ e⁻¹` and `R = (log δ)^{2k}/δ`: `(log δ)² ≥ 1`, `R > 0`, `R^{1/p}/2 ≤ ⌊R^{1/p}⌋₊`,
and `R ≤ 2^p ⌊R^{1/p}⌋₊^p`. -/
private theorem mesh_facts {p δ : ℝ} (hp : 0 < p) (k : ℕ) (hδ0 : 0 < δ)
    (hδ : δ ≤ Real.exp (-1)) :
    1 ≤ Real.log δ ^ 2 ∧ 0 < Real.log δ ^ (2 * k) / δ ∧
      (Real.log δ ^ (2 * k) / δ) ^ (1 / p) / 2 ≤ ⌊(Real.log δ ^ (2 * k) / δ) ^ (1 / p)⌋₊ ∧
      Real.log δ ^ (2 * k) / δ ≤
        2 ^ p * (⌊(Real.log δ ^ (2 * k) / δ) ^ (1 / p)⌋₊ : ℝ) ^ p := by
  have hl : Real.log δ ≤ -1 := (Real.log_le_iff_le_exp hδ0).2 hδ
  have hsq : 1 ≤ Real.log δ ^ 2 := by nlinarith
  have hpow : 1 ≤ Real.log δ ^ (2 * k) := by rw [pow_mul]; exact one_le_pow₀ hsq
  have hδ1 : δ ≤ 1 := hδ.trans (Real.exp_le_one_iff.2 (by norm_num))
  set R := Real.log δ ^ (2 * k) / δ with hR
  have hR1 : 1 ≤ R := by rw [hR, le_div_iff₀ hδ0, one_mul]; linarith
  have hR0 : 0 < R := by linarith
  have hρ : 1 ≤ R ^ (1 / p) := Real.one_le_rpow hR1 (by positivity)
  have hM := half_le_floor hρ
  refine ⟨hsq, hR0, hM, ?_⟩
  have h2 : (R ^ (1 / p) / 2) ^ p ≤ (⌊R ^ (1 / p)⌋₊ : ℝ) ^ p :=
    Real.rpow_le_rpow (div_nonneg (Real.rpow_nonneg hR0.le _) zero_le_two) hM hp.le
  rw [Real.div_rpow (Real.rpow_nonneg hR0.le _) zero_le_two, ← Real.rpow_mul hR0.le,
    one_div_mul_cancel hp.ne', Real.rpow_one, div_le_iff₀ (Real.rpow_pos_of_pos two_pos p)] at h2
  rw [mul_comm]
  exact h2

/-- `a^{2q+3} = R δ` for `δ ≠ 0`, with `a = (log δ)²` and `R = (log δ)^{2(2q+3)}/δ`. -/
private theorem log_sq_pow_eq {δ : ℝ} (hδ : δ ≠ 0) (q : ℕ) :
    (Real.log δ ^ 2) ^ (q + q + 3) = Real.log δ ^ (2 * (2 * q + 3)) / δ * δ := by
  rw [div_mul_cancel₀ _ hδ, ← pow_mul]
  ring_nf

/-- The sequences `a_n`, `M_n` and `η_n = δ_n²` meet the conditions of L1 from some `n₁` on. -/
theorem nnMesh_calibration {q : ℕ} {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) (dstar : ℕ) :
    ∃ n₁ : ℕ, MonotoneOn (nnCube (q + s) q dstar) (Set.Ici n₁) ∧
      MonotoneOn (nnMesh (q + s) q dstar) (Set.Ici n₁) ∧ ∀ n ≥ n₁,
        1 ≤ nnCube (q + s) q dstar n ∧ nnCube (q + s) q dstar n ≤ nnMesh (q + s) q dstar n ∧
        nnCube (q + s) q dstar n ^ (q + q + 3) ≤ (nnMesh (q + s) q dstar n : ℝ) ^ ((q : ℝ) + s) ∧
        0 < nnRate (q + s) q dstar n ^ 2 ∧ nnRate (q + s) q dstar n ^ 2 ≤ 1 := by
  have hp : 0 < (q : ℝ) + s := by positivity
  have h2p : (0 : ℝ) < (2 ^ ((q : ℝ) + s))⁻¹ := inv_pos.2 (Real.rpow_pos_of_pos two_pos _)
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 ((eventually_nnRate hp q dstar).and
    (((tendsto_nnRate hp q dstar).eventually_lt_const h2p).and (eventually_ge_atTop
      ⌈Real.exp (((q : ℝ) + s + 2 * dstar * (2 * q + 3)) / ((q : ℝ) + s))⌉₊)))
  have hδ : ∀ n ≥ n₁, 0 < nnRate (q + s) q dstar n ∧ nnRate (q + s) q dstar n ≤ Real.exp (-1) :=
    fun n hn => have h := (hn₁ n hn).1
      ⟨(inv_pos.2 (Nat.cast_pos.2 h.1)).trans_le h.2.2.1, h.2.2.2⟩
  have hanti : ∀ m ≥ n₁, ∀ n, m ≤ n → nnRate (q + s) q dstar n ≤ nnRate (q + s) q dstar m :=
    fun m hm n hmn => nnRate_le_of_le hp q dstar (Nat.ceil_le.1 (hn₁ m hm).2.2) hmn
  refine ⟨n₁, fun m hm n hn hmn => ?_, fun m hm n hn hmn => ?_, fun n hn => ?_⟩
  · have h := log_pow_facts 0 (hδ n hn).1 (hanti m hm n hmn) (hδ m hm).2
    simpa [nnCube] using h.1 1
  · refine Nat.floor_mono (Real.rpow_le_rpow (nnRatio_nonneg _ q dstar m) ?_ (by positivity))
    exact (log_pow_facts (2 * q + 3) (hδ n hn).1 (hanti m hm n hmn) (hδ m hm).2).2
  · obtain ⟨hδ0, hδ2⟩ := hδ n hn
    have hδp := (hn₁ n hn).2.1
    obtain ⟨ha1, hR0, -, hRM⟩ := mesh_facts hp (2 * q + 3) hδ0 hδ2
    have haR := log_sq_pow_eq hδ0.ne' q
    unfold nnCube nnMesh
    set δ := nnRate (q + s) q dstar n
    set R := Real.log δ ^ (2 * (2 * q + 3)) / δ
    set M := ⌊R ^ (1 / ((q : ℝ) + s))⌋₊
    have h2p0 : (0 : ℝ) < 2 ^ ((q : ℝ) + s) := Real.rpow_pos_of_pos two_pos _
    have hpow : (Real.log δ ^ 2) ^ (q + q + 3) ≤ (M : ℝ) ^ ((q : ℝ) + s) :=
      calc (Real.log δ ^ 2) ^ (q + q + 3) = R * δ := haR
        _ ≤ R * (2 ^ ((q : ℝ) + s))⁻¹ := mul_le_mul_of_nonneg_left hδp.le hR0.le
        _ ≤ (M : ℝ) ^ ((q : ℝ) + s) := by
          rw [← div_eq_mul_inv, div_le_iff₀ h2p0, mul_comm _ (2 ^ _)]
          exact hRM
    have hδ1 : δ ≤ 1 := hδ2.trans (Real.exp_le_one_iff.2 (by norm_num))
    refine ⟨ha1, ?_, hpow, by positivity, pow_le_one₀ hδ0.le hδ1⟩
    have hpk : (q : ℝ) + s ≤ ((q + q + 3 : ℕ) : ℝ) := by push_cast; linarith
    have h1 : (Real.log δ ^ 2) ^ ((q : ℝ) + s) ≤ (M : ℝ) ^ ((q : ℝ) + s) := by
      refine le_trans ?_ hpow
      rw [← Real.rpow_natCast (Real.log δ ^ 2) (q + q + 3)]
      exact Real.rpow_le_rpow_of_exponent_le ha1 hpk
    exact (Real.rpow_le_rpow_iff (by positivity) (Nat.cast_nonneg _) hp).1 h1

/-- Eventually the width and weight bound of L1 for `M_n` are at most `M*` and `α`, and L1's error
bound is at most `2^p δ_n`. -/
theorem eventually_nnMesh_bounds {q : ℕ} {s : ℝ} (hs0 : 0 < s) (dstar : ℕ) : ∀ᶠ n : ℕ in atTop,
    (dstar + q).choose dstar * (q + 1) * (nnMesh (q + s) q dstar n + 1) ^ dstar ≤
        nnWidth (q + s) q dstar n ∧
      Real.log n * (nnMesh (q + s) q dstar n : ℝ) ^
          ((dstar : ℝ) + ((q : ℝ) + s) * (2 * q + 3) + 1) / nnRate (q + s) q dstar n ^ 2 ≤
        nnWeightBound (q + s) q dstar n ∧
      nnCube (q + s) q dstar n ^ (q + q + 3) *
          (nnMesh (q + s) q dstar n : ℝ) ^ (-((q : ℝ) + s)) ≤
        2 ^ ((q : ℝ) + s) * nnRate (q + s) q dstar n := by
  have hp : 0 < (q : ℝ) + s := by positivity
  filter_upwards [eventually_nnRate hp q dstar] with n hn
  obtain ⟨hn0, -, hδ1, hδ2⟩ := hn
  have hδ0 : 0 < nnRate (q + s) q dstar n := (inv_pos.2 (Nat.cast_pos.2 hn0)).trans_le hδ1
  obtain ⟨-, hR0, hMρ2, hRM⟩ := mesh_facts hp (2 * q + 3) hδ0 hδ2
  have haR := log_sq_pow_eq hδ0.ne' q
  have hL0 := Real.log_natCast_nonneg n
  unfold nnCube nnMesh nnWidth nnWeightBound
  set δ := nnRate (q + s) q dstar n
  set R := Real.log δ ^ (2 * (2 * q + 3)) / δ
  set ρ := R ^ (1 / ((q : ℝ) + s))
  set M := ⌊ρ⌋₊
  have hρ0 : 0 ≤ ρ := Real.rpow_nonneg hR0.le _
  have hMρ : (M : ℝ) ≤ ρ := Nat.floor_le hρ0
  have h2p0 : (0 : ℝ) < 2 ^ ((q : ℝ) + s) := Real.rpow_pos_of_pos two_pos _
  refine ⟨?_, ?_, ?_⟩
  · refine (Nat.cast_le (α := ℝ)).1 (le_trans ?_ (Nat.le_ceil _))
    push_cast
    gcongr
  · have he : 0 ≤ (dstar : ℝ) + ((q : ℝ) + s) * (2 * q + 3) + 1 := by positivity
    have hMe : (M : ℝ) ^ ((dstar : ℝ) + ((q : ℝ) + s) * (2 * q + 3) + 1) ≤
        R ^ (((dstar : ℝ) + ((q : ℝ) + s) * (2 * q + 3) + 1) / ((q : ℝ) + s)) :=
      calc (M : ℝ) ^ ((dstar : ℝ) + ((q : ℝ) + s) * (2 * q + 3) + 1) ≤
          ρ ^ ((dstar : ℝ) + ((q : ℝ) + s) * (2 * q + 3) + 1) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hMρ he
        _ = _ := by
            rw [← Real.rpow_mul hR0.le]
            congr 1
            ring
    rw [mul_comm (Real.log n)]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hMe hL0) (sq_nonneg _)
  · have hRM' : R / 2 ^ ((q : ℝ) + s) ≤ (M : ℝ) ^ ((q : ℝ) + s) := by
      rw [div_le_iff₀ h2p0, mul_comm]
      exact hRM
    calc (Real.log δ ^ 2) ^ (q + q + 3) * (M : ℝ) ^ (-((q : ℝ) + s)) =
        R * δ * ((M : ℝ) ^ ((q : ℝ) + s))⁻¹ := by rw [haR, Real.rpow_neg (Nat.cast_nonneg _)]
      _ ≤ R * δ * (R / 2 ^ ((q : ℝ) + s))⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ (div_pos hR0 h2p0) hRM')
            (mul_nonneg hR0.le hδ0.le)
      _ = 2 ^ ((q : ℝ) + s) * δ := by
          field_simp

/-- `a_n → ∞`. -/
theorem tendsto_nnCube {p : ℝ} (hp : 0 < p) (q dstar : ℕ) :
    Tendsto (nnCube p q dstar) atTop atTop :=
  ((tendsto_pow_atTop two_ne_zero).comp (tendsto_neg_log_nnRate hp q dstar)).congr fun n => by
    simp [nnCube]

/-- Eventually `e^{−c a_n} ≤ δ_n²`, for every `c > 0`: `c (log δ)² ≥ 2|log δ|` once
`|log δ| ≥ 2/c`. -/
theorem eventually_exp_neg_nnCube_le {p : ℝ} (hp : 0 < p) (q dstar : ℕ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, Real.exp (-(c * nnCube p q dstar n)) ≤ nnRate p q dstar n ^ 2 := by
  filter_upwards [eventually_nnRate hp q dstar,
    (tendsto_neg_log_nnRate hp q dstar).eventually_ge_atTop (2 / c)] with n hn hu
  obtain ⟨hn0, -, hδ1, -⟩ := hn
  have hδ0 : 0 < nnRate p q dstar n := (inv_pos.2 (Nat.cast_pos.2 hn0)).trans_le hδ1
  have hcu : 2 ≤ c * -Real.log (nnRate p q dstar n) := by
    rwa [div_le_iff₀' hc] at hu
  have hu0 : 0 ≤ -Real.log (nnRate p q dstar n) := le_trans (by positivity) hu
  rw [← Real.exp_log (pow_pos hδ0 2), Real.log_pow, Real.exp_le_exp, nnCube]
  push_cast
  nlinarith

namespace Setting

variable {Ω : Type u} {𝒵 Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒵] {d : ℕ}

/-- **Proposition S.3.a** (PDF p. 58; items 10, 15–17 of `docs/Deviations.md`).

The discriminators `D̂_n` lie in the sieve `Λ(H^(l)_{M*,d*,d,α})` of Assumption S.4 (PDF p. 57),
with the printed `M*`, `α`, and `δ_n` (`nnWidth`, `nnWeightBound`, `nnRate`), and `σ` is the
activation. The conclusion is `d_θ(D̂_n, D_θ) = O*_P(δ_n)`, as printed.

The hypotheses are those of Theorem S.1 (`Setting.discriminator_rate`) with three changes.
- `h𝒟`, `hδn`, and `hS1` are proved here: the sieve is concrete, `δ_n` is explicit, and the
  entropy condition is `eventually_entropyMajorant_nnRate_le` with the `H^(l)` analogue of
  Lemma S.6 (`bracketingNumber_nnSieve_le`).
- `hmom` (finite first moment of `P₀ + P_θ`) replaces the subexponential tails of Assumption
  S.4; it is all the proof needs.
- `hσ` (`σ` is 1-Lipschitz) replaces the admissibility of `σ`, and `hp : 0 < p` replaces the
  smoothness of `log(p₀/p_θ)`. The parameters `q`, `d*`, `K`, `l` only enter `M*`, `α`, `δ_n`,
  and the architecture. `d* ≥ 1` and `p = q + s` with `s ∈ (0, 1]` are not required.

`hS2` is Assumption S.2 at rate `δ_n`: the sample criterion of `D̂_n` falls short of that of `D_θ`
by at most `O*_P(δ_n²)`. -/
theorem neuralNet_discriminator_rate (S : Setting Ω (Fin d → ℝ) 𝒵 Θ) {κ : ℝ}
    (hm : GrowingSynthetic S.m κ) (θ : Θ) {Dθ : (Fin d → ℝ) → ℝ} (hDθm : Measurable Dθ)
    (hDθ : ∀ x, Dθ x ∈ Set.Icc 0 1) (hDθae : Dθ =ᵐ[S.P₀ + S.model θ] S.oracle θ)
    (hmom : Integrable (fun x => ‖x‖) (S.P₀ + S.model θ)) {σ : ℝ → ℝ}
    (hσ : LipschitzWith 1 σ) {p : ℝ} (hp : 0 < p) (q dstar K l : ℕ)
    {Dhat : ℕ → Ω → (Fin d → ℝ) → ℝ}
    (hDhat : ∀ n ω, Dhat n ω ∈
      nnSieve σ (nnWidth p q dstar n) dstar d K l (nnWeightBound p q dstar n))
    (hS2 : BoundedOuterProb (fun _ => S.μ) fun n ω =>
      max 0 ((S.sampleCrit n θ Dθ ω - S.sampleCrit n θ (Dhat n ω) ω) / nnRate p q dstar n ^ 2)) :
    BoundedOuterProb (fun _ => S.μ) fun n ω =>
      Real.sqrt (discDistSq (S.P₀ + S.model θ) (Dhat n ω) (S.oracle θ)).toReal /
        nnRate p q dstar n := by
  have hc₀ : 0 ≤ ∫ x, (1 + |σ 0| + ‖x‖) ∂(S.P₀ + S.model θ) :=
    integral_nonneg fun x => by positivity
  obtain ⟨C, hC⟩ := eventually_entropyMajorant_nnRate_le hp q dstar d K l hc₀
  refine S.discriminator_rate hm θ hDθm hDθ hDθae
    (𝒟 := fun n => nnSieve σ (nnWidth p q dstar n) dstar d K l (nnWeightBound p q dstar n))
    (fun n D hD => isDisc_of_mem_nnSieve hσ.continuous hD) hDhat
    ((eventually_nnWidth hp q dstar).mono fun n h => h.1)
    (S.sieveEntropy_of_bracketingNumber_le
      (s := fun n => Fintype.card (HierNetIdx (nnWidth p q dstar n) dstar d K l))
      (fun n => ?_)
      (Eventually.of_forall fun n η hη => bracketingNumber_nnSieve_le _ hσ hmom
        (nnWeightBound_nonneg p q dstar n) _ _ _ _ hη) hC) hS2
  have hα0 := nnWeightBound_nonneg p q dstar n
  have hZ0 := nnHierBase_nonneg p q dstar d K n
  positivity

end Setting

end Adversarial
