/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/

import Adversarial.LogisticOrth
import Adversarial.ParamBracketing

/-!
# The logit cube

The logit class `{Λ(w'X) : |wᵢ| ≤ C}` on features `X : 𝒳 → ℝᵖ`, a feasible sieve for
Theorem S.1.

* `abs_logitDisc_sub_le`: `|Λ(v'X) − Λ(w'X)| ≤ ¼ ‖v − w‖_∞ Σᵢ|Xᵢ|`.
* `bracketingNumber_logitCube_le`: at most `(⌈2C·QΣᵢ|Xᵢ|/η²⌉₊ + 1)^p` brackets of size `η` in
  `discBracketSize Q` (`d_θ` when `Q = P₀ + P_θ`), by `bracketingNumber_le_of_lipschitzParam`
  with `A = ¼`.
* `exists_isMaxOn_logitCube`: the sample criterion attains its maximum on the cube.
-/

namespace Adversarial

open MeasureTheory
open EmpiricalProcess (bracketingNumber)

variable {𝒳 : Type*} [MeasurableSpace 𝒳] {p : ℕ}

/-- the logit class `{Λ(w'X) : |wᵢ| ≤ C}`. -/
noncomputable def logitCube (Xf : 𝒳 → EuclideanSpace ℝ (Fin p)) (C : ℝ) : Set (𝒳 → ℝ) :=
  (fun w : Fin p → ℝ => logitDisc Xf (WithLp.toLp 2 w)) '' {w | ∀ i, |w i| ≤ C}

/-- `|Λ(s) − Λ(t)| ≤ ¼ |s − t|`, from `Λ' = Λ(1 − Λ) ≤ ¼`. -/
private theorem abs_sigmoid_sub_le (s t : ℝ) :
    |Real.sigmoid s - Real.sigmoid t| ≤ 1 / 4 * |s - t| := by
  have hb : ∀ u ∈ (Set.univ : Set ℝ), ‖Real.sigmoid u * (1 - Real.sigmoid u)‖ ≤ 1 / 4 := by
    intro u _
    have h0 := (Real.sigmoid_pos u).le
    have h1 := (sub_pos.2 (Real.sigmoid_lt_one u)).le
    have h2 := sq_nonneg (Real.sigmoid u - 1 / 2)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h0 h1)]
    linarith
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u _ => (Real.hasDerivAt_sigmoid u).hasDerivWithinAt) hb convex_univ
    (Set.mem_univ t) (Set.mem_univ s)
  simpa only [Real.norm_eq_abs] using h

omit [MeasurableSpace 𝒳] in
/-- `|Λ(v'X) − Λ(w'X)| ≤ ¼ ‖v − w‖ Σᵢ|Xᵢ|`, with the sup norm on the parameter. -/
theorem abs_logitDisc_sub_le (Xf : 𝒳 → EuclideanSpace ℝ (Fin p)) (v w : Fin p → ℝ) (x : 𝒳) :
    |logitDisc Xf (WithLp.toLp 2 v) x - logitDisc Xf (WithLp.toLp 2 w) x| ≤
      1 / 4 * ‖v - w‖ * ∑ i, |(Xf x).ofLp i| := by
  simp only [logitDisc]
  refine (abs_sigmoid_sub_le _ _).trans ?_
  rw [mul_assoc, ← sub_dotProduct]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  calc |(v - w) ⬝ᵥ (Xf x).ofLp| ≤ ∑ i, |(v - w) i * (Xf x).ofLp i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ‖v - w‖ * |(Xf x).ofLp i| := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [abs_mul, ← Real.norm_eq_abs ((v - w) i)]
        exact mul_le_mul_of_nonneg_right (norm_le_pi_norm (v - w) i) (abs_nonneg _)
    _ = ‖v - w‖ * ∑ i, |(Xf x).ofLp i| := (Finset.mul_sum _ _ _).symm

/-- The logit cube has at most `(⌈2C·QΣᵢ|Xᵢ|/η²⌉₊ + 1)^p` brackets of size `η` in
`discBracketSize Q` (`d_θ` when `Q = P₀ + P_θ`). -/
theorem bracketingNumber_logitCube_le (Q : Measure 𝒳) {Xf : 𝒳 → EuclideanSpace ℝ (Fin p)}
    (hXf : Measurable Xf) (hG : Integrable (fun x => ∑ i, |(Xf x).ofLp i|) Q) {C : ℝ}
    (hC : 0 ≤ C) {η : ℝ} (hη : 0 < η) :
    bracketingNumber DiscBracketAdm (discBracketSize Q) (ENNReal.ofReal η)
        (logitCube Xf C) ≤
      ((⌈2 * C * (∫ x, ∑ i, |(Xf x).ofLp i| ∂Q) / η ^ 2⌉₊ + 1) ^ p : ℕ) := by
  have hf : ∀ w x, logitDisc Xf (WithLp.toLp 2 w) x ∈ Set.Icc (0 : ℝ) 1 := fun w x =>
    ⟨((isDisc_logitDisc hXf _).2 x).1.le, ((isDisc_logitDisc hXf _).2 x).2.le⟩
  have hGm : Measurable fun x => ∑ i, |(Xf x).ofLp i| :=
    Finset.measurable_sum _ fun i _ =>
      (continuous_abs.comp ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _))).measurable.comp
        hXf
  have h := bracketingNumber_le_of_lipschitzParam Q
    (f := fun w : Fin p → ℝ => logitDisc Xf (WithLp.toLp 2 w))
    (fun w => (isDisc_logitDisc hXf _).1) hf hC (by norm_num : (0 : ℝ) ≤ 1 / 4) hGm
    (fun x => Finset.sum_nonneg fun i _ => abs_nonneg _) hG
    (fun w w' _ _ x => abs_logitDisc_sub_le Xf w w' x) hη
  rw [Fintype.card_fin, show 8 * (1 / 4 : ℝ) * C = 2 * C by ring] at h
  exact h

omit [MeasurableSpace 𝒳] in
/-- The sample criterion attains its maximum on the logit cube. -/
theorem exists_isMaxOn_logitCube {n m : ℕ} (Xf : 𝒳 → EuclideanSpace ℝ (Fin p))
    (x : Fin n → 𝒳) (y : Fin m → 𝒳) {C : ℝ} (hC : 0 ≤ C) :
    ∃ D ∈ logitCube Xf C, ∀ D' ∈ logitCube Xf C, empCrit D' x y ≤ empCrit D x y := by
  have hK : IsCompact {w : Fin p → ℝ | ∀ i, |w i| ≤ C} := by
    have hS : {w : Fin p → ℝ | ∀ i, |w i| ≤ C} = Metric.closedBall 0 C := by
      ext w
      simp only [Set.mem_ofPred_eq, mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg hC,
        Real.norm_eq_abs]
    rw [hS]
    exact isCompact_closedBall _ _
  have hlin : ∀ z : Fin p → ℝ, Continuous fun w : Fin p → ℝ => w ⬝ᵥ z := fun z =>
    continuous_id.dotProduct continuous_const
  have hcont : Continuous fun w : Fin p → ℝ =>
      empCrit (logitDisc Xf (WithLp.toLp 2 w)) x y := by
    simp only [empCrit, logitDisc]
    have hs1 : Continuous fun w : Fin p → ℝ =>
        ∑ i, Real.log (Real.sigmoid ((WithLp.toLp 2 w).ofLp ⬝ᵥ (Xf (x i)).ofLp)) :=
      continuous_finsetSum _ fun i _ =>
        (continuous_sigmoid.comp (hlin _)).log fun w => (Real.sigmoid_pos _).ne'
    have hs2 : Continuous fun w : Fin p → ℝ =>
        ∑ j, Real.log (1 - Real.sigmoid ((WithLp.toLp 2 w).ofLp ⬝ᵥ (Xf (y j)).ofLp)) :=
      continuous_finsetSum _ fun j _ =>
        (continuous_const.sub (continuous_sigmoid.comp (hlin _))).log
          fun w => (sub_pos.2 (Real.sigmoid_lt_one _)).ne'
    exact (continuous_const.mul hs1).add (continuous_const.mul hs2)
  obtain ⟨w, hw, hmax⟩ :=
    hK.exists_isMaxOn ⟨0, fun i => by simpa using hC⟩ hcont.continuousOn
  refine ⟨_, ⟨w, hw, rfl⟩, ?_⟩
  rintro _ ⟨w', hw', rfl⟩
  exact isMaxOn_iff.1 hmax w' hw'

end Adversarial
