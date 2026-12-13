/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/

import EmpiricalProcess.Statistics.MEstimators

/-!
# Small facts about bracketing numbers and outer-probability order symbols

Monotonicity of the bracketing number in the admissible brackets, and domination, sums and
`o*_P(1) ⇒ O*_P(1)` for `O*_P(1)`. The facts about `outerLIntegral` and `bracketingIntegral`
used elsewhere are the library's (`EmpiricalProcess.outerLIntegral_add_le`,
`EmpiricalProcess.MaximumLikelihood.bracketingIntegral_le_of_bracketingNumber_le`, and so on).
-/

namespace Adversarial

open MeasureTheory Set Filter
open scoped ENNReal NNReal
open EmpiricalProcess (bracketingNumber)
open EmpiricalProcess.MEstimators (BoundedOuterProb TendstoZeroOuterProb)

/-- Enlarging the admissible brackets can only lower the bracketing number. -/
theorem bracketingNumber_mono_adm {𝒳 β : Type*} [Preorder β]
    {adm adm' : (𝒳 → β) → (𝒳 → β) → Prop} (hadm : ∀ ℓ u, adm' ℓ u → adm ℓ u)
    (size : (𝒳 → β) → (𝒳 → β) → ℝ≥0∞) (ε : ℝ≥0∞) (F : Set (𝒳 → β)) :
    bracketingNumber adm size ε F ≤ bracketingNumber adm' size ε F := by
  refine le_iInf₂ fun k hk => ?_
  obtain ⟨b, hb, hcv⟩ := hk
  exact iInf₂_le k ⟨b, fun i => ⟨hadm _ _ (hb i).1, (hb i).2⟩, hcv⟩

section Order

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]

/-- `|Xₙ| ≤ c |Yₙ|` eventually and `Yₙ = O*_P(1)` give `Xₙ = O*_P(1)`. -/
theorem BoundedOuterProb.of_abs_le {μ : ∀ n, Measure (Ω n)} {X Y : ∀ n, Ω n → ℝ} {c : ℝ}
    (hY : BoundedOuterProb μ Y) (h : ∀ᶠ n in atTop, ∀ ω, |X n ω| ≤ c * |Y n ω|) :
    BoundedOuterProb μ X := by
  intro ε hε
  obtain ⟨K, hK⟩ := hY ε hε
  refine ⟨|c| * |K|, ?_⟩
  filter_upwards [hK, h] with n hn hn'
  refine le_trans (measure_mono fun ω hω => ?_) hn
  have h1 : |c| * |K| < |X n ω| := hω
  have h2 := hn' ω
  have hY0 := abs_nonneg (Y n ω)
  have hK0 := abs_nonneg K
  have hc : 0 < c := by
    by_contra hc
    have hc := not_lt.1 hc
    nlinarith [mul_nonneg (abs_nonneg c) hK0, mul_nonneg (neg_nonneg.2 hc) hY0]
  rw [abs_of_pos hc] at h1
  show K < |Y n ω|
  have : |K| < |Y n ω| := lt_of_mul_lt_mul_left (h1.trans_le h2) hc.le
  exact (le_abs_self K).trans_lt this

/-- `Xₙ = O*_P(1)` and `Yₙ = O*_P(1)` give `Xₙ + Yₙ = O*_P(1)`. -/
theorem BoundedOuterProb.add {μ : ∀ n, Measure (Ω n)} {X Y : ∀ n, Ω n → ℝ}
    (hX : BoundedOuterProb μ X) (hY : BoundedOuterProb μ Y) :
    BoundedOuterProb μ fun n ω => X n ω + Y n ω := by
  intro ε hε
  obtain ⟨K₁, h₁⟩ := hX (ε / 2) (half_pos hε)
  obtain ⟨K₂, h₂⟩ := hY (ε / 2) (half_pos hε)
  refine ⟨K₁ + K₂, ?_⟩
  filter_upwards [h₁, h₂] with n hn₁ hn₂
  have hsub : {ω | K₁ + K₂ < |X n ω + Y n ω|} ⊆ {ω | K₁ < |X n ω|} ∪ {ω | K₂ < |Y n ω|} := by
    intro ω hω
    have hω : K₁ + K₂ < |X n ω + Y n ω| := hω
    rcases le_or_gt |X n ω| K₁ with h | h
    · right
      show K₂ < |Y n ω|
      linarith [abs_add_le (X n ω) (Y n ω)]
    · exact Or.inl h
  calc μ n {ω | K₁ + K₂ < |X n ω + Y n ω|}
      ≤ μ n {ω | K₁ < |X n ω|} + μ n {ω | K₂ < |Y n ω|} :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := add_le_add hn₁ hn₂
    _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]

/-- `Xₙ = o*_P(1)` gives `Xₙ = O*_P(1)`, with `K = 1`. -/
theorem TendstoZeroOuterProb.boundedOuterProb {μ : ∀ n, Measure (Ω n)} {X : ∀ n, Ω n → ℝ}
    (hX : TendstoZeroOuterProb μ X) : BoundedOuterProb μ X := fun _ hε =>
  ⟨1, ((hX 1 one_pos).eventually_lt_const (ENNReal.ofReal_pos.2 hε)).mono fun _ h => h.le⟩

end Order

end Adversarial
