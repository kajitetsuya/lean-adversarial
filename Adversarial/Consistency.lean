/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/

import Adversarial.HellingerMetric
import Adversarial.Setting
import EmpiricalProcess.Weak.Argmax

/-!
# Consistency

The paper's Theorem 1, consistency of the generator (`Setting.consistency`), by E1 (argmax
consistency) applied to `θ ↦ −𝕄_θ(D_θ)` with `Θ` under the Hellinger pseudo-metric. Two steps
feed E1:

* the Glivenko–Cantelli conditions give `sup_θ |𝕄_θ(D_θ) − M_θ(D_θ)| → 0` in outer probability
  (`Setting.tendsto_measure_sampleCrit_sub_popCrit`);
* the three-term inequality of the paper's proof (p. 41) passes from near-minimization of
  `𝕄_θ(D̂_θ)` to near-minimization of `𝕄_θ(D_θ)` (`Setting.tendsto_measure_sampleCrit_nearMin`).

The sample-side statements take a version `D θ` of the oracle: a measurable function equal to
`S.oracle θ` almost everywhere under `P₀ + P_θ`, for instance the paper's `p₀/(p₀ + p_θ)` with
fixed densities. Mathlib's Radon–Nikodym derivative `S.oracle θ` is fixed only almost everywhere,
and these hypotheses evaluate it at data points for all `θ` at once, so they are stated for a
chosen version; `D = S.oracle` recovers the statements at Mathlib's choice. The population side
is unchanged by the choice (`popCrit_congr_ae`).
-/

namespace Adversarial

open MeasureTheory Filter
open scoped Topology ENNReal

/-- `{f θ : θ ∈ Θ}` is `P`-Glivenko–Cantelli for the sample `Y`, in outer probability:
`sup_θ |ℙ_n (f θ) − P (f θ)| → 0`, written without a supremum. This is the in-probability (weak)
form, which the proof uses and which the almost-sure form implies. The integral `∫` reads as `0`
for a non-integrable function; for a version of the oracle the log terms are integrable, since the
oracle's loss is finite. -/
def GlivenkoCantelli {Ω 𝒴 Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒴] (μ : Measure Ω)
    (Y : ℕ → Ω → 𝒴) (P : Measure 𝒴) (f : Θ → 𝒴 → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun n : ℕ => μ {ω | ∃ θ,
    ε < |(n : ℝ)⁻¹ * ∑ i : Fin n, f θ (Y i ω) - ∫ y, f θ y ∂P|}) atTop (𝓝 0)

namespace Setting

variable {Ω 𝒳 𝒵 Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒵]
  (S : Setting Ω 𝒳 𝒵 Θ)

/-- `𝕄_θ(D) − M_θ(D) = (ℙ₀ − P₀) log D + (ℙ̃₀ − P̃₀) log (1 − D) ∘ T_θ`, for every `ω`. -/
theorem sampleCrit_sub_popCrit (n : ℕ) (θ : Θ) {D : 𝒳 → ℝ} (hD : Measurable D) (ω : Ω) :
    S.sampleCrit n θ D ω - popCrit S.P₀ (S.model θ) D =
      ((n : ℝ)⁻¹ * ∑ i : Fin n, Real.log (D (S.X i ω)) - ∫ x, Real.log (D x) ∂S.P₀) +
      ((S.m n : ℝ)⁻¹ * ∑ j : Fin (S.m n), Real.log (1 - D (S.T θ (S.Z j ω)))
        - ∫ z, Real.log (1 - D (S.T θ z)) ∂S.Pz) := by
  have hf : AEStronglyMeasurable (fun x => Real.log (1 - D x)) (S.model θ) :=
    (measurable_const.sub hD).log.aestronglyMeasurable
  rw [model] at hf
  rw [sampleCrit, empCrit, popCrit, model, integral_map (S.measurable_T θ).aemeasurable hf]
  ring

/-- The Glivenko–Cantelli conditions of Theorem 1 give `sup_θ |𝕄_θ(D_θ) − M_θ(D_θ)| → 0` in
outer probability, for a measurable family `D` (in Theorem 1, a version of the oracle; see the
module docstring). -/
theorem tendsto_measure_sampleCrit_sub_popCrit {D : Θ → 𝒳 → ℝ} (hD : ∀ θ, Measurable (D θ))
    (hGC₀ : GlivenkoCantelli S.μ S.X S.P₀ fun θ x => Real.log (D θ x))
    (hGCz : GlivenkoCantelli S.μ S.Z S.Pz fun θ z => Real.log (1 - D θ (S.T θ z)))
    (hm : Tendsto S.m atTop atTop) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => S.μ {ω | ∃ θ,
      ε < |S.sampleCrit n θ (D θ) ω - popCrit S.P₀ (S.model θ) (D θ)|})
      atTop (𝓝 0) := by
  have hε2 : 0 < ε / 2 := half_pos hε
  have hlim := (hGC₀ _ hε2).add ((hGCz _ hε2).comp hm)
  rw [add_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => bot_le) fun n => ?_
  refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  obtain ⟨θ, hθ⟩ := hω
  rw [S.sampleCrit_sub_popCrit n θ (hD θ) ω] at hθ
  by_contra h
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_lt] at h
  have h₁ := h.1 θ
  have h₂ := h.2 θ
  have := abs_add_le
    ((n : ℝ)⁻¹ * ∑ i : Fin n, Real.log (D θ (S.X i ω)) - ∫ x, Real.log (D θ x) ∂S.P₀)
    ((S.m n : ℝ)⁻¹ * ∑ j : Fin (S.m n), Real.log (1 - D θ (S.T θ (S.Z j ω)))
      - ∫ z, Real.log (1 - D θ (S.T θ z)) ∂S.Pz)
  linarith

end Setting

section Theorem1

universe u v

variable {Ω : Type u} {Θ : Type v} {𝒳 𝒵 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
  [MeasurableSpace 𝒵] (S : Setting Ω 𝒳 𝒵 Θ) {θ₀ : Θ} {Dhat : ℕ → Ω → Θ → 𝒳 → ℝ}
  {θhat : ℕ → Ω → Θ}

/-- The step of the paper's proof from near-minimization of `𝕄_θ(D̂_θ)` to near-minimization of
`𝕄_θ(D_θ)`, by the three-term inequality (p. 41). Here `D` is any family; in Theorem 1 it is a
version of the oracle (see the module docstring). -/
theorem Setting.tendsto_measure_sampleCrit_nearMin {D : Θ → 𝒳 → ℝ}
    (hunif : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => S.μ {ω | ∃ θ,
      ε < |S.sampleCrit n θ (Dhat n ω θ) ω - S.sampleCrit n θ (D θ) ω|}) atTop (𝓝 0))
    (hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => S.μ {ω | ∃ θ,
      S.sampleCrit n θ (Dhat n ω θ) ω + ε
        < S.sampleCrit n (θhat n ω) (Dhat n ω (θhat n ω)) ω}) atTop (𝓝 0))
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => S.μ {ω | ∃ θ,
      S.sampleCrit n θ (D θ) ω + ε
        < S.sampleCrit n (θhat n ω) (D (θhat n ω)) ω}) atTop (𝓝 0) := by
  have hε3 : 0 < ε / 3 := by positivity
  have hlim := (hunif _ hε3).add (hnear _ hε3)
  rw [add_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => bot_le) fun n => ?_
  refine (measure_mono fun ω hω => ?_).trans (measure_union_le _ _)
  obtain ⟨θ, hθ⟩ := hω
  by_contra h
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_lt] at h
  have h₁ := abs_le.1 (h.1 θ)
  have h₂ := abs_le.1 (h.1 (θhat n ω))
  have h₃ := h.2 θ
  linarith [h₁.2, h₂.1]

-- `hDhat` is unused: by the library's convention (`docs/Deviations.md`, (e)), sieve
-- discriminators satisfy `IsDisc`.
set_option linter.unusedVariables false in
/-- **Theorem 1** (consistency of the generator).

`D` is a version of the oracle: measurable, and equal to `S.oracle θ` almost everywhere under
`P₀ + P_θ` (for instance the paper's `p₀/(p₀ + p_θ)` with fixed densities). The sample-side
hypotheses `hGC₀`, `hGCz`, `hunif` evaluate it at data points for all `θ` at once, which Mathlib's
`rnDeriv`, fixed only almost everywhere, does not support; `D = S.oracle` recovers the statement
at Mathlib's choice of version. `hident` and the conclusion do not depend on the version. -/
theorem Setting.consistency {D : Θ → 𝒳 → ℝ} (hD : ∀ θ, Measurable (D θ))
    (hDae : ∀ θ, D θ =ᵐ[S.P₀ + S.model θ] S.oracle θ)
    (hident : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ θ, ε ≤ hellDist (S.model θ) (S.model θ₀) →
      popCrit S.P₀ (S.model θ₀) (S.oracle θ₀) + δ ≤ popCrit S.P₀ (S.model θ) (S.oracle θ))
    (hGC₀ : GlivenkoCantelli S.μ S.X S.P₀ fun θ x => Real.log (D θ x))
    (hGCz : GlivenkoCantelli S.μ S.Z S.Pz fun θ z => Real.log (1 - D θ (S.T θ z)))
    (hm : Tendsto S.m atTop atTop)
    (hDhat : ∀ n ω θ, IsDisc (Dhat n ω θ))
    (hunif : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => S.μ {ω | ∃ θ,
      ε < |S.sampleCrit n θ (Dhat n ω θ) ω - S.sampleCrit n θ (D θ) ω|}) atTop (𝓝 0))
    (hnear : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => S.μ {ω | ∃ θ,
      S.sampleCrit n θ (Dhat n ω θ) ω + ε
        < S.sampleCrit n (θhat n ω) (Dhat n ω (θhat n ω)) ω}) atTop (𝓝 0))
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => S.μ {ω | ε < hellDist (S.model (θhat n ω)) (S.model θ₀)}) atTop (𝓝 0) := by
  let _ := S.hellPseudoMetric
  have h1 : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => S.μ {ω | ∃ θ,
      ε < |-S.sampleCrit n θ (D θ) ω - -popCrit S.P₀ (S.model θ) (S.oracle θ)|})
      atTop (𝓝 0) := by
    intro ε hε
    have habs : ∀ a b : ℝ, |-a - -b| = |a - b| := fun a b => by
      rw [neg_sub_neg, abs_sub_comm]
    have hver : ∀ θ, popCrit S.P₀ (S.model θ) (S.oracle θ) = popCrit S.P₀ (S.model θ) (D θ) :=
      fun θ => (popCrit_congr_ae (hDae θ)).symm
    simp only [habs, hver]
    exact S.tendsto_measure_sampleCrit_sub_popCrit hD hGC₀ hGCz hm ε hε
  have h2 : ∀ G : Set Θ, IsOpen G → θ₀ ∈ G → ∃ δ > 0, ∀ θ, θ ∉ G →
      -popCrit S.P₀ (S.model θ) (S.oracle θ) ≤ -popCrit S.P₀ (S.model θ₀) (S.oracle θ₀) - δ := by
    intro G hG hθ₀
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hG θ₀ hθ₀
    obtain ⟨δ, hδ, hδ'⟩ := hident r hr
    refine ⟨δ, hδ, fun θ hθ => ?_⟩
    have hr' : r ≤ hellDist (S.model θ) (S.model θ₀) := by
      rw [← S.dist_hellPseudoMetric]
      exact not_lt.1 fun h => hθ (hball (Metric.mem_ball.2 h))
    linarith [hδ' θ hr']
  have h3 : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => S.μ {ω | ∃ θ,
      -S.sampleCrit n (θhat n ω) (D (θhat n ω)) ω + ε < -S.sampleCrit n θ (D θ) ω})
      atTop (𝓝 0) := by
    intro ε hε
    refine (S.tendsto_measure_sampleCrit_nearMin hunif hnear ε hε).congr fun n => ?_
    congr 1
    ext ω
    exact exists_congr fun θ => ⟨fun h => by linarith, fun h => by linarith⟩
  exact EmpiricalProcess.tendsto_measure_dist_argmax_of_uniform (μ := fun _ => S.μ)
    (M0 := fun θ => -popCrit S.P₀ (S.model θ) (S.oracle θ))
    (M := fun n ω θ => -S.sampleCrit n θ (D θ) ω) h1 h2 (θn := θhat) h3 ε hε

end Theorem1

end Adversarial
