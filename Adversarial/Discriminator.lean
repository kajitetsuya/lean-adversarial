/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/

import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Discriminators and the oracle discriminator

A discriminator `D : 𝒳 → ℝ` classifies actual data (law `P₀`) against synthetic data (law `P`).
Sieve discriminators take values in the open interval `(0, 1)` (`IsDisc`): since
`Real.log 0 = 0` in Lean, a discriminator that is `0` at a data point would otherwise be scored as
perfect there.

The oracle discriminator of the paper is `D_θ = p₀ / (p₀ + p)`. Here it is the Radon–Nikodym
derivative `dP₀ / d(P₀ + P)`, which needs no densities and involves no division by zero.
-/

namespace Adversarial

open MeasureTheory
open scoped ENNReal

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {P₀ P : Measure 𝒳} {D : 𝒳 → ℝ}

/-- A (sieve) discriminator: a measurable classifier with values in the open interval `(0, 1)`. -/
def IsDisc (D : 𝒳 → ℝ) : Prop := Measurable D ∧ ∀ x, 0 < D x ∧ D x < 1

/-- If `D` is a discriminator, so is `1 - D` (the roles of actual and synthetic data swap). -/
theorem IsDisc.one_sub (h : IsDisc D) : IsDisc (fun x => 1 - D x) :=
  ⟨measurable_const.sub h.1, fun x => ⟨sub_pos.mpr (h.2 x).2, by linarith [(h.2 x).1]⟩⟩

/-- Both log terms of the criterion, `log D(x)` and `log (1 - D(x))`, are strictly negative. -/
theorem IsDisc.log_neg (h : IsDisc D) (x : 𝒳) :
    Real.log (D x) < 0 ∧ Real.log (1 - D x) < 0 :=
  ⟨Real.log_neg (h.2 x).1 (h.2 x).2, Real.log_neg (h.one_sub.2 x).1 (h.one_sub.2 x).2⟩

/-- `D_θ = dP₀ / d(P₀ + P)`. -/
noncomputable def oracleDisc (P₀ P : Measure 𝒳) : 𝒳 → ℝ :=
  fun x => (P₀.rnDeriv (P₀ + P) x).toReal

/-- The oracle discriminator `D_θ` is measurable. -/
theorem measurable_oracleDisc : Measurable (oracleDisc P₀ P) :=
  (Measure.measurable_rnDeriv P₀ (P₀ + P)).ennreal_toReal

/-- The oracle discriminator `D_θ` is nonnegative everywhere. -/
theorem oracleDisc_nonneg (x : 𝒳) : 0 ≤ oracleDisc P₀ P x :=
  ENNReal.toReal_nonneg

/-- `D_θ ≤ 1` almost everywhere under `P₀ + P`. -/
theorem oracleDisc_le_one_ae [IsFiniteMeasure P₀] [IsFiniteMeasure P] :
    ∀ᵐ x ∂(P₀ + P), oracleDisc P₀ P x ≤ 1 := by
  filter_upwards [Measure.rnDeriv_le_one_of_le (Measure.le_add_right le_rfl : P₀ ≤ P₀ + P)]
    with x hx
  simpa [oracleDisc] using ENNReal.toReal_mono ENNReal.one_ne_top hx

/-- `p₀/(p₀ + p) + p/(p + p₀) = 1` almost everywhere under `P₀ + P`: the oracle discriminator of
`P` against `P₀` is `1 - D_θ`. -/
theorem oracleDisc_add_swap_ae [IsFiniteMeasure P₀] [IsFiniteMeasure P] :
    ∀ᵐ x ∂(P₀ + P), oracleDisc P₀ P x + oracleDisc P P₀ x = 1 := by
  filter_upwards [Measure.rnDeriv_add' P₀ P (P₀ + P), Measure.rnDeriv_self (P₀ + P),
    Measure.rnDeriv_ne_top P₀ (P₀ + P), Measure.rnDeriv_ne_top P (P₀ + P)] with x h1 h2 h3 h4
  rw [Pi.add_apply, h2] at h1
  rw [oracleDisc, oracleDisc, add_comm P P₀, ← ENNReal.toReal_add h3 h4, ← h1,
    ENNReal.toReal_one]

/-- `D_θ` is a density of `P₀` with respect to `P₀ + P`: `d P₀ = D_θ d(P₀ + P)`. -/
theorem withDensity_oracleDisc [IsFiniteMeasure P₀] [IsFiniteMeasure P] :
    (P₀ + P).withDensity (fun x => ENNReal.ofReal (oracleDisc P₀ P x)) = P₀ := by
  have hac : P₀ ≪ P₀ + P := Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)
  calc (P₀ + P).withDensity (fun x => ENNReal.ofReal (oracleDisc P₀ P x))
      = (P₀ + P).withDensity (P₀.rnDeriv (P₀ + P)) := by
        refine withDensity_congr_ae ?_
        filter_upwards [Measure.rnDeriv_ne_top P₀ (P₀ + P)] with x hx
        exact ENNReal.ofReal_toReal hx
    _ = P₀ := Measure.withDensity_rnDeriv_eq _ _ hac

/-- `1 − D_θ` is a density of `P` against `P₀ + P`. -/
theorem withDensity_one_sub_oracleDisc [IsFiniteMeasure P₀] [IsFiniteMeasure P] :
    (P₀ + P).withDensity (fun x => ENNReal.ofReal (1 - oracleDisc P₀ P x)) = P := by
  calc (P₀ + P).withDensity (fun x => ENNReal.ofReal (1 - oracleDisc P₀ P x))
      = (P₀ + P).withDensity (fun x => ENNReal.ofReal (oracleDisc P P₀ x)) := by
        refine withDensity_congr_ae ?_
        filter_upwards [oracleDisc_add_swap_ae (P₀ := P₀) (P := P)] with x hx
        rw [show 1 - oracleDisc P₀ P x = oracleDisc P P₀ x by linarith]
    _ = P := by
        rw [add_comm P₀ P]
        exact withDensity_oracleDisc

/-- A version `q` of `D_θ` (equal to it `(P₀ + P)`-a.e.) is a density of `P₀` against
`P₀ + P`. -/
theorem withDensity_of_ae_eq_oracleDisc [IsFiniteMeasure P₀] [IsFiniteMeasure P] {q : 𝒳 → ℝ}
    (hqae : q =ᵐ[P₀ + P] oracleDisc P₀ P) :
    (P₀ + P).withDensity (fun x => ENNReal.ofReal (q x)) = P₀ :=
  (withDensity_congr_ae (hqae.mono fun x hx => by simp only [hx])).trans withDensity_oracleDisc

/-- For a version `q` of `D_θ`, `1 − q` is a density of `P` against `P₀ + P`. -/
theorem withDensity_one_sub_of_ae_eq_oracleDisc [IsFiniteMeasure P₀] [IsFiniteMeasure P]
    {q : 𝒳 → ℝ} (hqae : q =ᵐ[P₀ + P] oracleDisc P₀ P) :
    (P₀ + P).withDensity (fun x => ENNReal.ofReal (1 - q x)) = P :=
  (withDensity_congr_ae (hqae.mono fun x hx => by simp only [hx])).trans
    withDensity_one_sub_oracleDisc

/-- `D_θ > 0` almost everywhere under the actual law `P₀`, so `log D_θ` never hits the junk value
`Real.log 0` on actual data. -/
theorem oracleDisc_pos_ae [IsFiniteMeasure P₀] [IsFiniteMeasure P] :
    ∀ᵐ x ∂P₀, 0 < oracleDisc P₀ P x := by
  have hac : P₀ ≪ P₀ + P := Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)
  filter_upwards [Measure.rnDeriv_pos hac, hac.ae_le (Measure.rnDeriv_ne_top P₀ (P₀ + P))]
    with x h1 h2
  exact ENNReal.toReal_pos h1.ne' h2

/-- At a correctly specified model (`P = P₀`) the oracle discriminator is `1/2`, `P₀`-a.e. -/
theorem oracleDisc_self_ae [IsFiniteMeasure P₀] :
    ∀ᵐ x ∂P₀, oracleDisc P₀ P₀ x = 1 / 2 := by
  filter_upwards [Measure.rnDeriv_add_self P₀ P₀, Measure.rnDeriv_self P₀] with x h1 h2
  rw [oracleDisc, h1, h2, one_add_one_eq_two, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
    one_div]

end Adversarial
