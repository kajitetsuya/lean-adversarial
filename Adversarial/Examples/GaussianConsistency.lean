/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/

import Adversarial.Examples.GaussianLocation
import Adversarial.GlivenkoCantelli

/-!
# Theorem 1 in the Gaussian location model

Theorem 1 (`Setting.consistency`) applied to `GaussianLocation.setting` with the oracle version
`D = disc`, the infeasible sieve `D̂ = D`, and an exact minimizer `θ̂_n` of `θ ↦ 𝕄_θ(D_θ)`.

* `GaussianLocation.glivenkoCantelli_log_disc`,
  `GaussianLocation.glivenkoCantelli_log_one_sub_disc`: the classes `{log D_θ}` and
  `{log (1 − D_θ) ∘ T_θ}` are Glivenko–Cantelli, by `glivenkoCantelli_of_bracketing` (E4);
* `GaussianLocation.θhat`, `GaussianLocation.sampleCrit_θhat_le`: a minimizer of the continuous
  criterion on the compact `Θ = [−1, 1]`, chosen by `Classical.choose` (it need not be measurable);
* `GaussianLocation.consistency`: `h(P_{θ̂_n}, P₀) → 0` in outer probability, by E1 and E4.

Both classes have the form `y ↦ log Λ(θ²/2 + s θ y)` with `s = ∓1`: `D_θ(x) = Λ(θ²/2 − θ x)` and
`1 − D_θ(z + θ) = Λ(θ²/2 + θ z)`. On `|θ| ≤ 1` they lie below the envelope `G(y) = |y| + 2` and
are `G`-Lipschitz in `θ`, since `log ∘ Λ` is `1`-Lipschitz (`abs_log_sigmoid_sub_le`). `G` has
every exponential moment under `N(0, 1)` (`integrable_exp_mul_abs_add_two`), so the Bernstein
bracketing lemmas of `RemEntropy.lean` apply with `E = ℝ¹`.
-/

namespace Adversarial.GaussianLocation

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

/-! ### The log classes -/

/-- `log ∘ Λ` is `1`-Lipschitz: `|log Λ(a) − log Λ(b)| ≤ |a − b|`. -/
theorem abs_log_sigmoid_sub_le (a b : ℝ) :
    |Real.log (Real.sigmoid a) - Real.log (Real.sigmoid b)| ≤ |a - b| := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm, abs_sub_comm a]
    exact this b a (le_of_not_ge hab)
  have ha := Real.sigmoid_pos a
  have hb := Real.sigmoid_pos b
  have hle : Real.log (Real.sigmoid a) ≤ Real.log (Real.sigmoid b) :=
    Real.log_le_log ha (Real.sigmoid_le hab)
  rw [abs_of_nonpos (sub_nonpos.2 hle), abs_of_nonpos (sub_nonpos.2 hab), neg_sub, neg_sub]
  -- `Λ(b) ≤ e^{b − a} Λ(a)`, that is `1 + e^{−a} ≤ e^{b − a} (1 + e^{−b})`
  have key : Real.sigmoid b ≤ Real.exp (b - a) * Real.sigmoid a := by
    rw [Real.sigmoid_def, Real.sigmoid_def, ← div_eq_mul_inv, inv_eq_one_div,
      div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_add, mul_one,
      ← Real.exp_add, show b - a + -b = -a by ring]
    linarith [Real.one_le_exp (sub_nonneg.2 hab)]
  have := Real.log_le_log hb key
  rw [Real.log_mul (Real.exp_pos _).ne' ha.ne', Real.log_exp] at this
  linarith

/-- `|log Λ(a)| ≤ |a| + log 2`. -/
theorem abs_log_sigmoid_le (a : ℝ) : |Real.log (Real.sigmoid a)| ≤ |a| + Real.log 2 := by
  have h := abs_log_sigmoid_sub_le a 0
  rw [Real.sigmoid_zero, Real.log_inv, sub_neg_eq_add, sub_zero, abs_le] at h
  rw [abs_le]
  constructor <;> linarith [Real.log_pos one_lt_two]

/-- On `|s|, |t| ≤ 1`: `|log Λ(t²/2 + s t y)| ≤ |y| + 2`. -/
theorem abs_log_sigmoid_quad_le {s t : ℝ} (hs : |s| ≤ 1) (ht : |t| ≤ 1) (y : ℝ) :
    |Real.log (Real.sigmoid (t ^ 2 / 2 + s * t * y))| ≤ |y| + 2 := by
  refine (abs_log_sigmoid_le _).trans ?_
  have ht2 : t ^ 2 ≤ 1 := by
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg t) ht
  have h1 : |t ^ 2 / 2| ≤ 1 / 2 := by
    rw [abs_of_nonneg (by positivity)]
    linarith
  have h2 : |s * t * y| ≤ |y| := by
    rw [abs_mul, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (by nlinarith [abs_nonneg s, abs_nonneg t])
  linarith [abs_add_le (t ^ 2 / 2) (s * t * y), Real.log_le_sub_one_of_pos two_pos]

/-- On `|s|, |t|, |t'| ≤ 1`:
`|log Λ(t²/2 + s t y) − log Λ(t'²/2 + s t' y)| ≤ |t − t'| (|y| + 2)`. -/
theorem abs_log_sigmoid_quad_sub_le {s t t' : ℝ} (hs : |s| ≤ 1) (ht : |t| ≤ 1) (ht' : |t'| ≤ 1)
    (y : ℝ) :
    |Real.log (Real.sigmoid (t ^ 2 / 2 + s * t * y)) -
      Real.log (Real.sigmoid (t' ^ 2 / 2 + s * t' * y))| ≤ |t - t'| * (|y| + 2) := by
  refine (abs_log_sigmoid_sub_le _ _).trans ?_
  rw [show t ^ 2 / 2 + s * t * y - (t' ^ 2 / 2 + s * t' * y) =
    (t - t') * ((t + t') / 2 + s * y) by ring, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have h1 : |(t + t') / 2| ≤ 1 := by
    rw [abs_div, abs_two]
    linarith [abs_add_le t t']
  have h2 : |s * y| ≤ |y| := by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hs
  linarith [abs_add_le ((t + t') / 2) (s * y)]

/-- The envelope `G(x) = |x| + 2` has every exponential moment under `N(0, 1)`, since
`e^{c|x|} ≤ e^{cx} + e^{−cx}`. -/
theorem integrable_exp_mul_abs_add_two (c : ℝ) :
    Integrable (fun x => Real.exp (c * (|x| + 2))) (gaussianReal 0 1) := by
  have hi : Integrable (fun x => Real.exp (2 * c) * (Real.exp (c * x) + Real.exp (-c * x)))
      (gaussianReal 0 1) :=
    ((integrable_exp_mul_gaussianReal c).add (integrable_exp_mul_gaussianReal (-c))).const_mul _
  have hc : Continuous fun x : ℝ => Real.exp (c * (|x| + 2)) := by fun_prop
  refine hi.mono' hc.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), show c * (|x| + 2) = 2 * c + c * |x| by ring,
    Real.exp_add]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  rcases abs_choice x with h | h <;> rw [h]
  · linarith [Real.exp_pos (-c * x)]
  · rw [show c * -x = -c * x by ring]
    linarith [Real.exp_pos (c * x)]

/-- The class `{y ↦ log Λ(θ²/2 + s θ y) : θ ∈ [−1, 1]}`, for `|s| ≤ 1`, is Glivenko–Cantelli for
an i.i.d. `N(0, 1)` sample. -/
private theorem glivenkoCantelli_log_sigmoid
    {Y : ℕ → Ω → ℝ} (hYm : ∀ i, Measurable (Y i)) (hYi : iIndepFun Y setting.μ)
    (hYl : ∀ i, setting.μ.map (Y i) = gaussianReal 0 1) {s : ℝ} (hs : |s| ≤ 1) :
    GlivenkoCantelli setting.μ Y (gaussianReal 0 1)
      fun (θ : Param) y => Real.log (Real.sigmoid ((θ : ℝ) ^ 2 / 2 + s * θ * y)) := by
  have hGm : Measurable fun y : ℝ => |y| + 2 := (continuous_abs.add continuous_const).measurable
  have hG : ∀ y : ℝ, 0 ≤ |y| + 2 := fun y => by positivity
  -- the class, indexed by `E = ℝ¹` through `θ ↦ single 0 θ`
  let F : EuclideanSpace ℝ (Fin 1) → ℝ → ℝ := fun h y =>
    Real.log (Real.sigmoid (h 0 ^ 2 / 2 + s * h 0 * y))
  let K : Set (EuclideanSpace ℝ (Fin 1)) :=
    Set.range fun θ : Param => EuclideanSpace.single 0 (θ : ℝ)
  have hθ : ∀ θ : Param, |(θ : ℝ)| ≤ 1 := fun θ => abs_le.2 θ.2
  have hK0 : ∀ h ∈ K, |h 0| ≤ 1 := by
    rintro _ ⟨θ, rfl⟩
    simpa using hθ θ
  have hK : K ⊆ Metric.closedBall 0 1 := by
    rintro _ ⟨θ, rfl⟩
    simpa using hθ θ
  have hrange : Set.range (fun (θ : Param) y =>
      Real.log (Real.sigmoid ((θ : ℝ) ^ 2 / 2 + s * θ * y))) = F '' K := by
    rw [← Set.range_comp]
    rfl
  have hFm : ∀ h, Measurable (F h) := fun h =>
    (by fun_prop : Continuous fun y => Real.sigmoid (h 0 ^ 2 / 2 + s * h 0 * y)).measurable.log
  have hbd : ∀ h ∈ K, ∀ y, |F h y| ≤ 1 * (|y| + 2) := fun h hh y => by
    rw [one_mul]
    exact abs_log_sigmoid_quad_le hs (hK0 h hh) y
  have hlip : ∀ h ∈ K, ∀ h' ∈ K, ∀ y, |F h y - F h' y| ≤ ‖h - h'‖ * (|y| + 2) :=
    fun h hh h' hh' y => by
      refine (abs_log_sigmoid_quad_sub_le hs (hK0 h hh) (hK0 h' hh') y).trans
        (mul_le_mul_of_nonneg_right ?_ (hG y))
      have := PiLp.norm_apply_le (h - h') 0
      rwa [PiLp.sub_apply, Real.norm_eq_abs] at this
  obtain ⟨a, ha, hN⟩ := exists_bracketingNumber_le_of_lipschitz_envelope (k := 1) (gaussianReal 0 1)
    zero_le_one hK hGm hG integrable_exp_mul_abs_add_two
  obtain ⟨B, hB⟩ := exists_bernsteinFun_le_of_abs_le (gaussianReal 0 1) hGm hG
    integrable_exp_mul_abs_add_two 1
  have hδ : (0 : ℝ) < max B 1 := lt_max_of_lt_right one_pos
  refine glivenkoCantelli_of_bracketing hYm hYi hYl (fun θ => hFm (EuclideanSpace.single 0 θ))
    hδ (fun θ => ?_) ?_
  · refine (hB _ fun y => ?_).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
    rw [one_mul]
    exact abs_log_sigmoid_quad_le hs (hθ θ) y
  · rw [hrange]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (bracketingIntegral_le_entropyMajorant _ _ ha
      (fun η hη => hN F hFm hbd hlip η hη) hδ)

/-- The class `{log D_θ}` is Glivenko–Cantelli for the actual data. -/
theorem glivenkoCantelli_log_disc :
    GlivenkoCantelli setting.μ setting.X setting.P₀ fun θ x => Real.log (disc θ x) := by
  have hf : (fun (θ : Param) x => Real.log (disc θ x)) =
      fun (θ : Param) y => Real.log (Real.sigmoid ((θ : ℝ) ^ 2 / 2 + -1 * θ * y)) := by
    funext θ x
    rw [disc]
    congr 2
    ring
  rw [hf]
  exact glivenkoCantelli_log_sigmoid setting.measurable_X setting.indep_X setting.law_X
    (by norm_num)

/-- The class `{log (1 − D_θ) ∘ T_θ}` is Glivenko–Cantelli for the latent shocks. -/
theorem glivenkoCantelli_log_one_sub_disc :
    GlivenkoCantelli setting.μ setting.Z setting.Pz
      fun θ z => Real.log (1 - disc θ (setting.T θ z)) := by
  have hf : (fun (θ : Param) z => Real.log (1 - disc θ (setting.T θ z))) =
      fun (θ : Param) y => Real.log (Real.sigmoid ((θ : ℝ) ^ 2 / 2 + 1 * θ * y)) := by
    funext θ z
    change Real.log (1 - disc θ (z + θ)) = _
    rw [disc, ← Real.sigmoid_neg]
    congr 2
    ring
  rw [hf]
  exact glivenkoCantelli_log_sigmoid setting.measurable_Z setting.indep_Z setting.law_Z
    (by norm_num)

/-! ### The minimizer -/

/-- `θ ↦ 𝕄_θ(D_θ)` is continuous: a finite sum of logarithms of positive continuous functions. -/
private theorem continuous_sampleCrit (n : ℕ) (ω : Ω) :
    Continuous fun θ : Param => setting.sampleCrit n θ (disc θ) ω := by
  have h1 : ∀ x : ℝ, Continuous fun θ : Param => Real.log (disc θ x) := fun x =>
    (by unfold disc; fun_prop : Continuous fun θ : Param => disc θ x).log
      fun θ => ((isDisc_disc θ).2 x).1.ne'
  have h2 : ∀ z : ℝ, Continuous fun θ : Param => Real.log (1 - disc θ (z + θ)) := fun z =>
    (by unfold disc; fun_prop : Continuous fun θ : Param => 1 - disc θ (z + θ)).log
      fun θ => (sub_pos.2 ((isDisc_disc θ).2 _).2).ne'
  change Continuous fun θ : Param => (n : ℝ)⁻¹ * ∑ i : Fin n, Real.log (disc θ (ω.1 i)) +
    (n : ℝ)⁻¹ * ∑ j : Fin n, Real.log (1 - disc θ (ω.2 j + θ))
  have hs1 : Continuous fun θ : Param => ∑ i : Fin n, Real.log (disc θ (ω.1 i)) :=
    continuous_finsetSum _ fun i _ => h1 _
  have hs2 : Continuous fun θ : Param => ∑ j : Fin n, Real.log (1 - disc θ (ω.2 j + θ)) :=
    continuous_finsetSum _ fun j _ => h2 _
  exact (continuous_const.mul hs1).add (continuous_const.mul hs2)

/-- The criterion has a minimizer on the compact `Θ`. -/
private theorem exists_isMinOn_sampleCrit (n : ℕ) (ω : Ω) :
    ∃ θ ∈ Set.univ, IsMinOn (fun θ => setting.sampleCrit n θ (disc θ) ω) Set.univ θ :=
  (isCompact_iff_isCompact_univ.1 isCompact_Icc).exists_isMinOn ⟨θ₀, Set.mem_univ _⟩
    (continuous_sampleCrit n ω).continuousOn

/-- An exact minimizer `θ̂_n` of `θ ↦ 𝕄_θ(D_θ)`, chosen by `Classical.choose`. Nothing here
claims that it is measurable. -/
noncomputable def θhat (n : ℕ) (ω : Ω) : Param :=
  (exists_isMinOn_sampleCrit n ω).choose

/-- `θ̂_n` minimizes `θ ↦ 𝕄_θ(D_θ)`. -/
theorem sampleCrit_θhat_le (n : ℕ) (ω : Ω) (θ : Param) :
    setting.sampleCrit n (θhat n ω) (disc (θhat n ω)) ω ≤ setting.sampleCrit n θ (disc θ) ω :=
  isMinOn_iff.1 (exists_isMinOn_sampleCrit n ω).choose_spec.2 θ (Set.mem_univ θ)

/-! ### Theorem 1 -/

/-- With `D̂ = D`, the sieve and oracle criteria agree, so `hunif` holds trivially. -/
private theorem tendsto_sampleCrit_disc_sub (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => setting.μ {ω | ∃ θ,
      ε < |setting.sampleCrit n θ (disc θ) ω - setting.sampleCrit n θ (disc θ) ω|})
      atTop (𝓝 0) := by
  have h : ∀ n : ℕ, {ω | ∃ θ,
      ε < |setting.sampleCrit n θ (disc θ) ω - setting.sampleCrit n θ (disc θ) ω|} = ∅ :=
    fun n => Set.eq_empty_of_forall_notMem fun ω ⟨θ, hθ⟩ => by
      rw [sub_self, abs_zero] at hθ
      linarith
  simp_rw [h, measure_empty]
  exact tendsto_const_nhds

/-- `θ̂_n` is an exact minimizer, so `hnear` holds trivially. -/
private theorem tendsto_nearMin_θhat (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => setting.μ {ω | ∃ θ, setting.sampleCrit n θ (disc θ) ω + ε
      < setting.sampleCrit n (θhat n ω) (disc (θhat n ω)) ω}) atTop (𝓝 0) := by
  have h : ∀ n : ℕ, {ω | ∃ θ, setting.sampleCrit n θ (disc θ) ω + ε
      < setting.sampleCrit n (θhat n ω) (disc (θhat n ω)) ω} = ∅ :=
    fun n => Set.eq_empty_of_forall_notMem fun ω ⟨θ, hθ⟩ => by
      linarith [sampleCrit_θhat_le n ω θ]
  simp_rw [h, measure_empty]
  exact tendsto_const_nhds

/-- **Theorem 1 in the Gaussian location model.** By E1 and E4, the exact minimizer `θ̂_n` of
`θ ↦ 𝕄_θ(D_θ)` is consistent: `h(P_{θ̂_n}, P₀) → 0` in outer probability. -/
theorem consistency (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => setting.μ {ω | ε < hellDist (setting.model (θhat n ω)) (setting.model θ₀)})
      atTop (𝓝 0) :=
  setting.consistency (D := disc) (Dhat := fun _ _ => disc) (fun θ => (isDisc_disc θ).1)
    disc_ae_eq (setting.exists_popCrit_add_le_of_specified θ₀ model_θ₀) glivenkoCantelli_log_disc
    glivenkoCantelli_log_one_sub_disc tendsto_id (fun _ _ => isDisc_disc)
    tendsto_sampleCrit_disc_sub
    tendsto_nearMin_θhat ε hε

end Adversarial.GaussianLocation
