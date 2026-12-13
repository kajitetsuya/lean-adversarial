/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/

import Adversarial.Consistency
import Adversarial.RemEntropy

/-!
# Glivenko–Cantelli from a finite bracketing integral

By E4 (`EmpiricalProcess.outerLIntegral_sample_empProcSup_le`, from `lean-empirical-process`),
a class `{f θ}` with Bernstein "norms" at most `δ` and a finite Bernstein bracketing integral `J`
is Glivenko–Cantelli in outer probability
(`glivenkoCantelli_of_bracketing`): E4 bounds `E* sup_θ |𝔾_n f_θ|` by
`80 J (1 + J/(δ² √n)) ≤ 80 J (1 + J/δ²)` for `n ≥ 1`, and Markov's inequality for the outer
integral turns `sup_θ |ℙ_n f_θ − P f_θ| = sup_θ |𝔾_n f_θ| / √n` into a probability bound of order
`1/√n`. The supremum need not be measurable; the event is bounded through
`outerLIntegral` (`measure_lt_le_outerLIntegral_div`).
-/

universe u v

namespace Adversarial

open MeasureTheory Filter
open scoped ENNReal NNReal Topology
open EmpiricalProcess (outerLIntegral bernsteinFun bBracketingIntegral empProc empProcSup
    measure_lt_le_outerLIntegral_div)

/-- **Glivenko–Cantelli from bracketing.** By E4, a measurable class with Bernstein "norms"
at most `δ` and a finite Bernstein bracketing integral at `δ` is Glivenko–Cantelli. -/
theorem glivenkoCantelli_of_bracketing
    {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {𝒴 : Type v} [MeasurableSpace 𝒴] {P : Measure 𝒴} [IsProbabilityMeasure P]
    {Y : ℕ → Ω → 𝒴} (hYm : ∀ i, Measurable (Y i)) (hYi : ProbabilityTheory.iIndepFun Y μ)
    (hYl : ∀ i, μ.map (Y i) = P) {Θ : Type*} {f : Θ → 𝒴 → ℝ} (hfm : ∀ θ, Measurable (f θ))
    {δ : ℝ} (hδ : 0 < δ) (hB : ∀ θ, bernsteinFun P (f θ) ≤ ENNReal.ofReal δ)
    (hJ : bBracketingIntegral P δ (Set.range f) ≠ ⊤) : GlivenkoCantelli μ Y P f := by
  intro ε hε
  set J := bBracketingIntegral P δ (Set.range f)
  -- the bound `C = 80 J (1 + J/δ²)` on `E* sup_θ |𝔾_n f_θ|`, for every `n ≥ 1`
  set C : ℝ≥0∞ := ((80 : ℝ≥0) : ℝ≥0∞) * J * (1 + J / ENNReal.ofReal (δ ^ 2))
  have hC : C ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hJ)
      (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top,
        ENNReal.div_ne_top hJ (ENNReal.ofReal_pos.2 (by positivity)).ne'⟩)
  have hBall : ∀ g ∈ Set.range f,
      Measurable g ∧ bernsteinFun P g ≤ ENNReal.ofReal δ := by
    rintro _ ⟨θ, rfl⟩
    exact ⟨hfm θ, hB θ⟩
  have hE : ∀ n : ℕ, 0 < n → outerLIntegral μ (fun ω =>
      empProcSup P (Set.range f) fun i : Fin n => Y i ω) ≤ C := by
    intro n hn
    refine (EmpiricalProcess.outerLIntegral_sample_empProcSup_le hYm hYi hYl (Set.range f) hn hδ
      hBall).trans ?_
    have hs : (1 : ℝ) ≤ Real.sqrt n := Real.one_le_sqrt.2 (by exact_mod_cast hn)
    have hd : ENNReal.ofReal (δ ^ 2) ≤ ENNReal.ofReal (δ ^ 2 * Real.sqrt n) :=
      ENNReal.ofReal_le_ofReal (le_mul_of_one_le_right (by positivity) hs)
    exact mul_le_mul_right (add_le_add_right (ENNReal.div_le_div_left hd _) _) _
  -- the event lies in `{ε √n < sup_θ |𝔾_n f_θ|}`
  have hsub : ∀ n : ℕ, 0 < n → {ω | ∃ θ,
      ε < |(n : ℝ)⁻¹ * ∑ i : Fin n, f θ (Y i ω) - ∫ y, f θ y ∂P|} ⊆
      {ω | ENNReal.ofReal (ε * Real.sqrt n) <
        empProcSup P (Set.range f) fun i : Fin n => Y i ω} := by
    intro n hn ω ⟨θ, hθ⟩
    have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
    have heq : (n : ℝ)⁻¹ * ∑ i : Fin n, f θ (Y i ω) - ∫ y, f θ y ∂P =
        (Real.sqrt n)⁻¹ * empProc P (f θ) (fun i : Fin n => Y i ω) := by
      have key : (n : ℝ) = Real.sqrt n ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg n)).symm
      rw [empProc, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      set s := Real.sqrt n
      have hs0 : s ≠ 0 := hs.ne'
      rw [key]
      field_simp
    rw [heq, abs_mul, abs_of_pos (inv_pos.2 hs), ← div_eq_inv_mul, lt_div_iff₀ hs] at hθ
    refine lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg
      (by positivity)).2 hθ) ?_
    exact le_iSup₂ (f := fun g (_ : g ∈ Set.range f) => ENNReal.ofReal
      |empProc P g fun i : Fin n => Y i ω|) (f θ) (Set.mem_range_self θ)
  -- `C / (ε √n) → 0`
  have hlim : Tendsto (fun n : ℕ => C / ENNReal.ofReal (ε * Real.sqrt n)) atTop (𝓝 0) := by
    have htop : Tendsto (fun n : ℕ => ENNReal.ofReal (ε * Real.sqrt n)) atTop (𝓝 ⊤) :=
      ENNReal.tendsto_ofReal_atTop.comp ((Real.tendsto_sqrt_atTop.comp
        tendsto_natCast_atTop_atTop).const_mul_atTop hε)
    have h0 : Tendsto (fun n : ℕ => (ENNReal.ofReal (ε * Real.sqrt n))⁻¹) atTop (𝓝 0) :=
      ENNReal.inv_top ▸ tendsto_inv_iff.2 htop
    have := ENNReal.Tendsto.const_mul h0 (Or.inr hC)
    simpa [div_eq_mul_inv] using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have ht : ENNReal.ofReal (ε * Real.sqrt n) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (mul_pos hε (Real.sqrt_pos.2 (by exact_mod_cast hn)))).ne'
  exact (measure_mono (hsub n hn)).trans
    ((measure_lt_le_outerLIntegral_div μ _ ht ENNReal.ofReal_ne_top).trans
      (by gcongr; exact hE n hn))

end Adversarial
