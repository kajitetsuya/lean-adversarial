/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/

import Adversarial.Distance

/-!
# The tail condition (T) and the paper's support-compatibility condition

The first part of the paper's Assumption S.3 (Online Appendix, p. 8 of the
supplement) bounds a conditional mean of the discriminator ratio beyond `25/16`:

`sup_{D ∈ 𝒟_{θ,δ_n}} P₀(D_θ/D | D_θ/D ≥ 25/16) < M`, and the same for `1 − D` under `P_θ`,

where `P(X | A) = P(X 𝟙{A}) / P(A)` if `P(A) > 0` and `0` otherwise (`SupportCompat`). The
project replaces it by condition (T), which bounds the tail power `P₀[(D_θ/D)^δ ; D_θ/D > c]` by
a multiple of `h_θ(D, D_θ)²` (`TailCond`).

`tailCond_of_supportCompat` proves that the paper's condition implies (T) with `δ = 1`,
`c = 25/16`, and constant `25 M`. The converse fails: (T) compares the tail with the whole of
`h_θ(D, D_θ)²`, the paper's condition with the mass `P₀(D_θ/D ≥ 25/16)` of the tail set alone, and
`h_θ²` can sit mostly outside that set (take `P_θ = P₀` and `D` with `D_θ/D = 1.2` on a set
of mass `t`, `D_θ/D = K` on a set of mass `t/K²`, and `1` elsewhere: (T) holds for every `K` and
`t`, while the conditional mean is `K`).

The key step: where `D_θ/D ≥ 25/16`, `√D_θ − √D ≥ √D_θ / 5`, so `D_θ ≤ 25 (√D − √D_θ)²`, and
integrating against `Q = P₀ + P_θ` gives `P₀(D_θ/D ≥ 25/16) ≤ 25 h_θ(D, D_θ)²`.
-/

namespace Adversarial

open MeasureTheory Filter
open scoped ENNReal NNReal

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

/-- The paper's conditional mean: `P(X | A) = P(X 𝟙{A}) / P(A)` if `P(A) > 0`, and `0`
otherwise. -/
noncomputable def condMean (P : Measure 𝒳) (X : 𝒳 → ℝ) (A : Set 𝒳) : ℝ≥0∞ :=
  if P A = 0 then 0 else (∫⁻ x in A, ENNReal.ofReal (X x) ∂P) / P A

/-- The tail power `P[r^δ ; r > c]`. -/
noncomputable def tailPower (P : Measure 𝒳) (r : 𝒳 → ℝ) (c δ : ℝ) : ℝ≥0∞ :=
  ∫⁻ x in {x | c < r x}, ENNReal.ofReal (r x ^ δ) ∂P

/-- The first part of Assumption S.3, as printed, on a sequence of classes `𝒞 n` (the paper's
`𝒟_{θ,δ_n}`): the conditional means of `D_θ/D` under `P₀` and of `(1 − D_θ)/(1 − D)` under
`P_θ`, beyond `25/16`, are bounded uniformly over all classes. -/
def SupportCompat (P₀ P : Measure 𝒳) (𝒞 : ℕ → Set (𝒳 → ℝ)) : Prop :=
  ∃ M : ℝ≥0, ∀ n, ∀ D ∈ 𝒞 n,
    condMean P₀ (fun x => oracleDisc P₀ P x / D x)
        {x | 25 / 16 ≤ oracleDisc P₀ P x / D x} ≤ M ∧
    condMean P (fun x => (1 - oracleDisc P₀ P x) / (1 - D x))
        {x | 25 / 16 ≤ (1 - oracleDisc P₀ P x) / (1 - D x)} ≤ M

/-- Condition (T): there are `δ ∈ (0, 1]`, `c > 1`, and `M < ∞` such that, for all
large `n` and every `D ∈ 𝒞 n`, `P₀[(D_θ/D)^δ ; D_θ/D > c] ≤ M h_θ(D, D_θ)²` and
`P_θ[((1 − D_θ)/(1 − D))^δ ; (1 − D_θ)/(1 − D) > c] ≤ M h_θ(1 − D, 1 − D_θ)²`. -/
def TailCond (P₀ P : Measure 𝒳) (𝒞 : ℕ → Set (𝒳 → ℝ)) : Prop :=
  ∃ δ ∈ Set.Ioc (0 : ℝ) 1, ∃ c : ℝ, 1 < c ∧ ∃ M : ℝ≥0, ∀ᶠ n in atTop, ∀ D ∈ 𝒞 n,
    tailPower P₀ (fun x => oracleDisc P₀ P x / D x) c δ
        ≤ M * discHellSq (P₀ + P) D (oracleDisc P₀ P) ∧
    tailPower P (fun x => (1 - oracleDisc P₀ P x) / (1 - D x)) c δ
        ≤ M * discHellSq (P₀ + P) (fun x => 1 - D x) (fun x => 1 - oracleDisc P₀ P x)

/-- Pointwise: if `d > 0` and `q / d ≥ 25/16`, then `q ≤ 25 (√d − √q)²`. -/
private theorem le_25_mul_sq_sqrt_sub {q d : ℝ} (hd : 0 < d) (h : 25 / 16 ≤ q / d) :
    q ≤ 25 * (Real.sqrt d - Real.sqrt q) ^ 2 := by
  have hq : 25 / 16 * d ≤ q := (le_div_iff₀ hd).1 h
  have hq0 : 0 ≤ q := by linarith
  have hs := Real.sq_sqrt hq0
  have ht := Real.sq_sqrt hd.le
  have hs0 := Real.sqrt_nonneg q
  have ht0 := Real.sqrt_nonneg d
  have h45 : 5 * Real.sqrt d ≤ 4 * Real.sqrt q :=
    (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 (by nlinarith)
  have h5 : Real.sqrt q / 5 ≤ Real.sqrt q - Real.sqrt d := by linarith
  nlinarith [mul_self_le_mul_self (by positivity : 0 ≤ Real.sqrt q / 5) h5]

/-- One side of the implication, for any density `p` of `μ` against `Q` and any `D > 0`:
if `μ(p/D | p/D ≥ 25/16) ≤ M`, then `μ[p/D ; p/D > 25/16] ≤ 25 M Q(√D − √p)²`. -/
theorem tailPower_le_of_condMean_le {μ Q : Measure 𝒳} [IsFiniteMeasure μ] {p D : 𝒳 → ℝ}
    (hp : Measurable p) (hD : Measurable D) (hDpos : ∀ x, 0 < D x)
    (e : Q.withDensity (fun x => ENNReal.ofReal (p x)) = μ) {M : ℝ≥0∞}
    (h : condMean μ (fun x => p x / D x) {x | 25 / 16 ≤ p x / D x} ≤ M) :
    tailPower μ (fun x => p x / D x) (25 / 16) 1 ≤ 25 * M * discHellSq Q D p := by
  set A := {x | (25 : ℝ) / 16 ≤ p x / D x} with hA
  have hAm : MeasurableSet A := measurableSet_le measurable_const (hp.div hD)
  have h1 : tailPower μ (fun x => p x / D x) (25 / 16) 1
      ≤ ∫⁻ x in A, ENNReal.ofReal (p x / D x) ∂μ := by
    simp only [tailPower, Real.rpow_one]
    refine lintegral_mono_set fun x hx => ?_
    simp only [hA, Set.mem_ofPred_eq] at hx ⊢
    exact hx.le
  have h2 : ∫⁻ x in A, ENNReal.ofReal (p x / D x) ∂μ ≤ M * μ A := by
    by_cases h0 : μ A = 0
    · rw [Measure.restrict_eq_zero.2 h0, lintegral_zero_measure]
      exact zero_le
    · have hc : condMean μ (fun x => p x / D x) A
          = (∫⁻ x in A, ENNReal.ofReal (p x / D x) ∂μ) / μ A := by
        simp only [condMean, h0, ↓reduceIte]
      calc ∫⁻ x in A, ENNReal.ofReal (p x / D x) ∂μ
          = condMean μ (fun x => p x / D x) A * μ A := by
            rw [hc, ENNReal.div_mul_cancel h0 (measure_ne_top _ _)]
        _ ≤ M * μ A := by gcongr
  have h3 : μ A ≤ 25 * discHellSq Q D p := by
    rw [← e, withDensity_apply _ hAm]
    calc ∫⁻ x in A, ENNReal.ofReal (p x) ∂Q
        ≤ ∫⁻ x in A, 25 * ENNReal.ofReal ((Real.sqrt (D x) - Real.sqrt (p x)) ^ 2) ∂Q := by
          refine setLIntegral_mono' hAm fun x hx => ?_
          rw [← ENNReal.ofReal_ofNat 25, ← ENNReal.ofReal_mul (by norm_num)]
          exact ENNReal.ofReal_le_ofReal (le_25_mul_sq_sqrt_sub (hDpos x) hx)
      _ ≤ ∫⁻ x, 25 * ENNReal.ofReal ((Real.sqrt (D x) - Real.sqrt (p x)) ^ 2) ∂Q :=
          setLIntegral_le_lintegral _ _
      _ = 25 * discHellSq Q D p := lintegral_const_mul' _ _ (by norm_num)
  calc tailPower μ (fun x => p x / D x) (25 / 16) 1
      ≤ M * μ A := h1.trans h2
    _ ≤ M * (25 * discHellSq Q D p) := by gcongr
    _ = 25 * M * discHellSq Q D p := by ring

/-- **The paper's condition implies (T)**: the first part of Assumption S.3, on a sequence of
classes of discriminators, gives condition (T) on the same classes with `δ = 1`, `c = 25/16`, and
constant `25 M`. -/
theorem tailCond_of_supportCompat {P₀ P : Measure 𝒳} [IsFiniteMeasure P₀] [IsFiniteMeasure P]
    {𝒞 : ℕ → Set (𝒳 → ℝ)} (h𝒞 : ∀ n, ∀ D ∈ 𝒞 n, IsDisc D) (h : SupportCompat P₀ P 𝒞) :
    TailCond P₀ P 𝒞 := by
  obtain ⟨M, hM⟩ := h
  refine ⟨1, ⟨one_pos, le_rfl⟩, 25 / 16, by norm_num, 25 * M, Eventually.of_forall
    fun n D hD => ?_⟩
  have hDisc := h𝒞 n D hD
  obtain ⟨h₁, h₂⟩ := hM n D hD
  have hcoe : ((25 * M : ℝ≥0) : ℝ≥0∞) = 25 * (M : ℝ≥0∞) := by push_cast; rfl
  rw [hcoe]
  exact ⟨tailPower_le_of_condMean_le measurable_oracleDisc hDisc.1 (fun x => (hDisc.2 x).1)
      withDensity_oracleDisc h₁,
    tailPower_le_of_condMean_le (measurable_const.sub measurable_oracleDisc) hDisc.one_sub.1
      (fun x => (hDisc.one_sub.2 x).1) withDensity_one_sub_oracleDisc h₂⟩

end Adversarial
