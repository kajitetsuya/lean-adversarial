/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/

import Adversarial.DiscriminatorRate
import EmpiricalProcess.Statistics.LeastSquaresRandomDesign

/-!
# The maximal inequality for the log discriminator ratio, and Theorem S.2

Online Appendix, proof of Theorem S.2 (PDF pp. 53–54). `𝒞` is a class of discriminators within
`d_θ`-distance `δ` of `D_θ` with a Bernstein bound at exponent `η ∈ (0, 1]`; `Dθ` is a version of
`D_θ`.

* `Setting.DiscBracketAdmS3`: the brackets of the second part of Assumption S.3.
* Bracket transfer with centred brackets. A `d_θ`-bracket `[ℓ, u]` of size `< ε` that contains
  some `D₀ ∈ 𝒞` gives the Bernstein bracket `[g − w, g + w]` with `g = (η/2) log(D₀/Dθ)` and
  `w = (η/2) log(u/ℓ)`, of size `‖η log(u/ℓ)‖_B ≤ 2√C ε`. Its endpoints have finite Bernstein
  "norm" by convexity of the kernel; the endpoints `(η/2) log(ℓ/Dθ)` need not. Other brackets go
  to `[0, 0]`. The `P_θ` side uses `1 − D`, `1 − Dθ` and `[1 − u, 1 − ℓ]`.
* `Setting.outerLIntegral_sup_logRatio_le`: E4 at radius `A δ`, `A = 1 + √B + 2√C`, on
  `{(η/2) log(D/Dθ)}` under `P₀` and `{(η/2) log((1 − D)/(1 − Dθ))}` under `P_θ`, times `2/η`.
* `Setting.sampleCrit_sub_le_logRatio`: `𝕄_θ(D) − 𝕄_θ(D_θ)` is at most the sample means of the
  two log ratios (at a sample point with `Dθ = 0` the ratio's log is the junk `log 0 = 0`, and
  the inequality still holds there).
* `Setting.criterion_rate`: **Theorem S.2**. The negative part is Assumption S.2. For the
  positive part, Theorem S.1 puts `D̂` in `𝒞 = 𝒟_{θ,Kδ_n}` with high probability; (T) on `𝒞`
  gives the Bernstein bounds, hence integrable log ratios with
  `P₀ log(D/D_θ) + P_θ log((1 − D)/(1 − D_θ)) ≤ 0` (through the loss); so the positive part is
  at most `n^{−1/2}` times the supremum above, whose outer expectation is `O(δ_n² √n)` by
  Assumption S.1. Markov's inequality for the outer integral finishes.
-/

universe u v

namespace Adversarial

open MeasureTheory Set Filter
open scoped ENNReal NNReal
open EmpiricalProcess (outerLIntegral bracketingNumber bernsteinKernel bernsteinFunSq bernsteinFun
    BernsteinAdmissible bernsteinBracketSize bBracketingIntegral empProc empProcSup
    bernsteinKernel_nonneg outerLIntegral_mono outerLIntegral_add_le outerLIntegral_const_mul_le
    measure_lt_le_outerLIntegral_div)
open EmpiricalProcess.MEstimators (BoundedOuterProb)
open EmpiricalProcess.MaximumLikelihood (bracketingIntegral_le_of_bracketingNumber_le)
open EmpiricalProcess.SievedMEstimators (bernsteinKernel_one_le_of_abs_le)

variable {𝒳 : Type v} [MeasurableSpace 𝒳]

/-! ### Scalar facts -/

/-- `|c| ≤ |a/2| + |b/2|` gives `K(c) ≤ K(a) + K(b)`, by convexity of `t ↦ e^t − 1 − t`. -/
private theorem bernsteinKernel_le_add {a b c : ℝ} (h : |c| ≤ |a / 2| + |b / 2|) :
    bernsteinKernel 1 c ≤ bernsteinKernel 1 a + bernsteinKernel 1 b := by
  have ha : |a| = 2 * |a / 2| := by rw [abs_div, abs_two]; ring
  have hb : |b| = 2 * |b / 2| := by rw [abs_div, abs_two]; ring
  set s := |a / 2|
  set t := |b / 2|
  have hs : 0 ≤ s := abs_nonneg _
  have ht : 0 ≤ t := abs_nonneg _
  refine (bernsteinKernel_one_le_of_abs_le (b := s + t)
    (by rwa [abs_of_nonneg (add_nonneg hs ht)])).trans ?_
  simp only [bernsteinKernel, one_mul, ha, hb, abs_of_nonneg (add_nonneg hs ht)]
  rw [Real.exp_add, two_mul s, two_mul t, Real.exp_add, Real.exp_add]
  have hp := Real.add_one_le_exp s
  have hq := Real.add_one_le_exp t
  have hpq := mul_le_mul hp hq (by positivity) (Real.exp_pos s).le
  nlinarith [sq_nonneg (Real.exp s - Real.exp t)]

/-- `|log(d/q) − log(d₀/q)| ≤ log(b/a)` for `d, d₀ ∈ [a, b]`, `0 < a` and `0 ≤ q`. At `q = 0` both
logarithms are `log 0 = 0`. -/
private theorem abs_log_div_sub_log_div_le {q a b d d₀ : ℝ} (hq : 0 ≤ q) (ha : 0 < a)
    (had : a ≤ d) (hdb : d ≤ b) (had₀ : a ≤ d₀) (hd₀b : d₀ ≤ b) :
    |Real.log (d / q) - Real.log (d₀ / q)| ≤ Real.log (b / a) := by
  have hb : 0 < b := ha.trans_le (had.trans hdb)
  have hl : 0 ≤ Real.log (b / a) := Real.log_nonneg ((one_le_div ha).2 (had.trans hdb))
  rcases hq.eq_or_lt with rfl | hq
  · simpa using hl
  have hd : 0 < d := ha.trans_le had
  have hd₀ : 0 < d₀ := ha.trans_le had₀
  rw [Real.log_div hd.ne' hq.ne', Real.log_div hd₀.ne' hq.ne', Real.log_div hb.ne' ha.ne',
    abs_sub_le_iff]
  have h1 := Real.log_le_log ha had
  have h2 := Real.log_le_log hd hdb
  have h3 := Real.log_le_log ha had₀
  have h4 := Real.log_le_log hd₀ hd₀b
  constructor <;> linarith

/-- `p · K(η log(b/a)) ≤ 4 (p/a)(√b − √a)²` for `0 < a ≤ b`, `0 < η ≤ 1` and `p ≥ 0`. -/
private theorem mul_bernsteinKernel_log_div_le {p a b η : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hη : 0 < η) (hη1 : η ≤ 1) (hp : 0 ≤ p) :
    p * bernsteinKernel 1 (η * Real.log (b / a)) ≤
      4 * (p / a * (Real.sqrt b - Real.sqrt a) ^ 2) := by
  have hb : 0 < b := ha.trans_le hab
  have hL : 0 ≤ Real.log (b / a) := Real.log_nonneg ((one_le_div ha).2 hab)
  have hK : bernsteinKernel 1 (η * Real.log (b / a)) ≤
      4 * (Real.sqrt (b / a) - 1) ^ 2 := by
    refine (bernsteinKernel_one_le_of_abs_le (b := Real.log (b / a)) ?_).trans
      ((bernsteinKernel_one_le _).trans_eq ?_)
    · rw [abs_mul, abs_of_pos hη]
      exact mul_le_of_le_one_left (abs_nonneg _) hη1
    · rw [abs_of_nonneg hL, Real.sqrt_eq_rpow, Real.rpow_def_of_pos (div_pos hb ha),
        show Real.log (b / a) * (1 / 2) = Real.log (b / a) / 2 by ring]
  calc p * bernsteinKernel 1 (η * Real.log (b / a))
      ≤ p * (4 * (Real.sqrt (b / a) - 1) ^ 2) := mul_le_mul_of_nonneg_left hK hp
    _ = 4 * (p / a * (a * (Real.sqrt (b / a) - 1) ^ 2)) := by
        rw [← mul_assoc (p / a), div_mul_cancel₀ p ha.ne']
        ring
    _ = 4 * (p / a * (Real.sqrt b - Real.sqrt a) ^ 2) := by
        rw [mul_sq_sqrt_div_sub_one hb.le ha]

/-- `x ≤ r²` gives `x^{1/2} ≤ r`. -/
private theorem rpow_half_le_of_le_sq {x : ℝ≥0∞} {r : ℝ} (hr : 0 ≤ r)
    (h : x ≤ ENNReal.ofReal (r ^ 2)) : x ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal r := by
  calc x ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal (r ^ 2) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow h (by norm_num)
    _ = ENNReal.ofReal r := by
        rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg r) (by norm_num), ← Real.sqrt_eq_rpow,
          Real.sqrt_sq hr]

/-- `x ≤ 4 C s`, `s^{1/2} < ε` and `2√C < A` give `x^{1/2} < A ε`. -/
private theorem rpow_half_lt_of_le_mul {x s : ℝ≥0∞} {C : ℝ≥0} {A ε : ℝ} (hε : 0 < ε)
    (hA : 2 * Real.sqrt C < A) (hx : x ≤ 4 * (C * s)) (hs : s ^ (1 / 2 : ℝ) < ENNReal.ofReal ε) :
    x ^ (1 / 2 : ℝ) < ENNReal.ofReal (A * ε) := by
  have hs2 : s ≤ ENNReal.ofReal (ε ^ 2) := by
    have h := ENNReal.rpow_le_rpow hs.le (by norm_num : (0 : ℝ) ≤ 2)
    rwa [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_nonneg hε.le (by norm_num), Real.rpow_two] at h
  have hx' : x ≤ ENNReal.ofReal ((2 * Real.sqrt C * ε) ^ 2) := by
    calc x ≤ 4 * (C * ENNReal.ofReal (ε ^ 2)) := hx.trans (by gcongr)
      _ = ENNReal.ofReal ((2 * Real.sqrt C * ε) ^ 2) := by
        rw [show (2 * Real.sqrt C * ε) ^ 2 = 4 * ((C : ℝ) * ε ^ 2) by
            rw [mul_pow, mul_pow, Real.sq_sqrt C.coe_nonneg]
            ring,
          ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_ofNat,
          ENNReal.ofReal_coe_nnreal]
  have hA0 : 0 < A := lt_of_le_of_lt (by positivity) hA
  refine (rpow_half_le_of_le_sq (by positivity) hx').trans_lt ?_
  rw [ENNReal.ofReal_lt_ofReal_iff (mul_pos hA0 hε)]
  exact mul_lt_mul_of_pos_right hA hε

/-! ### Bernstein "norms" -/

/-- `‖η log(b/a)‖²_{P,B} ≤ 4 Q((p/a)(√b − √a)²)` when `P = p · Q`, `0 < a ≤ b` and `0 < η ≤ 1`.
Where `p < 0` the density `ofReal p` is `0`. -/
private theorem bernsteinFunSq_log_div_le {P Q : Measure 𝒳} {p a b : 𝒳 → ℝ} {η : ℝ}
    (hp : Measurable p) (e : Q.withDensity (fun x => ENNReal.ofReal (p x)) = P)
    (ha : ∀ x, 0 < a x) (hab : ∀ x, a x ≤ b x) (hη : 0 < η) (hη1 : η ≤ 1) :
    bernsteinFunSq P (fun x => η * Real.log (b x / a x)) ≤
      4 * ∫⁻ x, ENNReal.ofReal (p x / a x * (Real.sqrt (b x) - Real.sqrt (a x)) ^ 2) ∂Q := by
  calc bernsteinFunSq P (fun x => η * Real.log (b x / a x))
      = ∫⁻ x, ENNReal.ofReal (p x) * ENNReal.ofReal
          (bernsteinKernel 1 (η * Real.log (b x / a x))) ∂Q := by
        rw [bernsteinFunSq, ← e, lintegral_withDensity_eq_lintegral_mul_non_measurable _
          hp.ennreal_ofReal (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
        rfl
    _ ≤ ∫⁻ x, 4 * ENNReal.ofReal (p x / a x * (Real.sqrt (b x) - Real.sqrt (a x)) ^ 2) ∂Q := by
        refine lintegral_mono fun x => ?_
        rcases le_or_gt 0 (p x) with hpx | hpx
        · rw [← ENNReal.ofReal_mul hpx, ← ENNReal.ofReal_ofNat 4,
            ← ENNReal.ofReal_mul (by norm_num)]
          exact ENNReal.ofReal_le_ofReal
            (mul_bernsteinKernel_log_div_le (ha x) (hab x) hη hη1 hpx)
        · rw [ENNReal.ofReal_of_nonpos hpx.le, zero_mul]
          exact zero_le
    _ = 4 * ∫⁻ x, ENNReal.ofReal (p x / a x * (Real.sqrt (b x) - Real.sqrt (a x)) ^ 2) ∂Q :=
        lintegral_const_mul' _ _ ENNReal.ofNat_ne_top

/-- `|f| ≤ |g/2| + |h/2|` with `‖g‖_B` and `‖h‖_B` finite gives `‖f‖_B` finite. -/
private theorem bernsteinFun_lt_top_of_abs_le {P : Measure 𝒳} {f g h : 𝒳 → ℝ}
    (hg : Measurable g) (hfgh : ∀ x, |f x| ≤ |g x / 2| + |h x / 2|)
    (hg' : bernsteinFunSq P g ≠ ⊤) (hh' : bernsteinFunSq P h ≠ ⊤) :
    bernsteinFun P f < ⊤ := by
  have hK : Continuous (bernsteinKernel 1) := by
    unfold bernsteinKernel
    fun_prop
  refine ENNReal.rpow_lt_top_of_nonneg (by norm_num)
    (ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hg', hh'⟩) ?_)
  calc bernsteinFunSq P f
      ≤ ∫⁻ x, ENNReal.ofReal (bernsteinKernel 1 (g x)) +
          ENNReal.ofReal (bernsteinKernel 1 (h x)) ∂P := by
        refine lintegral_mono fun x => ?_
        rw [← ENNReal.ofReal_add (bernsteinKernel_nonneg _ _)
          (bernsteinKernel_nonneg _ _)]
        exact ENNReal.ofReal_le_ofReal (bernsteinKernel_le_add (hfgh x))
    _ = bernsteinFunSq P g + bernsteinFunSq P h :=
        lintegral_add_left (hK.measurable.comp hg).ennreal_ofReal _

/-- `‖0‖_B = 0`. -/
private theorem bernsteinFun_zero (P : Measure 𝒳) : bernsteinFun P 0 = 0 := by
  have h0 : bernsteinFunSq P 0 = 0 := by simp [bernsteinFunSq, bernsteinKernel]
  rw [bernsteinFun, h0, ENNReal.zero_rpow_of_pos (by norm_num)]

/-! ### Bracket transfer with centred brackets -/

/-- Bracket transfer for the class `{(η/2) log(τ D/q) : D ∈ 𝒞}`. A bracket `[ℓ, u]` that contains
some `D₀ ∈ 𝒞` goes to `[g − w, g + w]`, with `g = (η/2) log(τ D₀/q)` and
`w = (η/2) log(β/α)`, where `[α, β]` bounds `τ D` for every `D ∈ [ℓ, u]`; any other bracket
goes to `[0, 0]`. -/
private theorem bracketingNumber_centred_le {P : Measure 𝒳}
    {adm : (𝒳 → ℝ) → (𝒳 → ℝ) → Prop} {size : (𝒳 → ℝ) → (𝒳 → ℝ) → ℝ≥0∞}
    {𝒞 : Set (𝒳 → ℝ)} {τ : (𝒳 → ℝ) → 𝒳 → ℝ} {α β : (𝒳 → ℝ) → (𝒳 → ℝ) → 𝒳 → ℝ}
    {q : 𝒳 → ℝ} {η ρ : ℝ} {ε : ℝ≥0∞} (hη : 0 < η) (hρ : 0 < ρ) (hqm : Measurable q)
    (hq : ∀ x, 0 ≤ q x)
    (hτ : ∀ D ∈ 𝒞, Measurable (τ D) ∧
      bernsteinFunSq P (fun x => η * Real.log (τ D x / q x)) ≠ ⊤)
    (hταβ : ∀ ℓ u D, adm ℓ u → ℓ ≤ D → D ≤ u → α ℓ u ≤ τ D ∧ τ D ≤ β ℓ u)
    (hαβ : ∀ ℓ u, adm ℓ u →
      Measurable (α ℓ u) ∧ Measurable (β ℓ u) ∧ ∀ x, 0 < α ℓ u x)
    (hsz : ∀ ℓ u, adm ℓ u → ℓ ≤ u → size ℓ u < ε →
      bernsteinFun P (fun x => η * Real.log (β ℓ u x / α ℓ u x)) < ENNReal.ofReal ρ) :
    bracketingNumber (BernsteinAdmissible P) (bernsteinBracketSize P)
        (ENNReal.ofReal ρ) ((fun D x => η / 2 * Real.log (τ D x / q x)) '' 𝒞) ≤
      bracketingNumber adm size ε 𝒞 := by
  classical
  have e2 : ∀ L : ℝ, η * L / 2 = η / 2 * L := fun L => by ring
  refine bracketingNumber_le_of_map (fun ℓ u =>
    if h : ∃ D₀ ∈ 𝒞, adm ℓ u ∧ ℓ ≤ D₀ ∧ D₀ ≤ u then
      (fun x => η / 2 * Real.log (τ h.choose x / q x) - η / 2 * Real.log (β ℓ u x / α ℓ u x),
        fun x => η / 2 * Real.log (τ h.choose x / q x) + η / 2 * Real.log (β ℓ u x / α ℓ u x))
    else (0, 0)) ?_ ?_
  · intro ℓ u hadm hℓu hsize
    by_cases h : ∃ D₀ ∈ 𝒞, adm ℓ u ∧ ℓ ≤ D₀ ∧ D₀ ≤ u
    · rw [dite_eq_left h]
      obtain ⟨hD₀, -, hℓD₀, hD₀u⟩ := h.choose_spec
      obtain ⟨hαm, hβm, hα⟩ := hαβ ℓ u hadm
      obtain ⟨hαD, hDβ⟩ := hταβ ℓ u _ hadm hℓD₀ hD₀u
      obtain ⟨hD₀m, hD₀fin⟩ := hτ _ hD₀
      have hw := hsz ℓ u hadm hℓu hsize
      have hwfin : bernsteinFunSq P (fun x => η * Real.log (β ℓ u x / α ℓ u x)) ≠ ⊤ :=
        ((ENNReal.rpow_lt_top_iff_of_pos (by norm_num)).1
          (hw.trans ENNReal.ofReal_lt_top)).ne
      have hgm : Measurable fun x => Real.log (τ h.choose x / q x) := (hD₀m.div hqm).log
      have hwm : Measurable fun x => Real.log (β ℓ u x / α ℓ u x) := (hβm.div hαm).log
      have hw0 : ∀ x, 0 ≤ η / 2 * Real.log (β ℓ u x / α ℓ u x) := fun x =>
        mul_nonneg (by positivity)
          (Real.log_nonneg ((one_le_div (hα x)).2 ((hαD x).trans (hDβ x))))
      have hfin := fun f => bernsteinFun_lt_top_of_abs_le (P := P) (f := f)
        (g := fun x => η * Real.log (τ h.choose x / q x))
        (h := fun x => η * Real.log (β ℓ u x / α ℓ u x)) (measurable_const.mul hgm)
      refine ⟨⟨(measurable_const.mul hgm).sub (measurable_const.mul hwm),
        (measurable_const.mul hgm).add (measurable_const.mul hwm),
        hfin _ (fun x => ?_) hD₀fin hwfin, hfin _ (fun x => ?_) hD₀fin hwfin⟩,
        fun x => by linarith [hw0 x], ?_⟩
      · simp only [e2]
        have := abs_add_le (η / 2 * Real.log (τ h.choose x / q x))
          (-(η / 2 * Real.log (β ℓ u x / α ℓ u x)))
        rwa [abs_neg, ← sub_eq_add_neg] at this
      · simp only [e2]
        exact abs_add_le _ _
      · rw [bernsteinBracketSize]
        convert hw using 2
        funext x
        simp only [Pi.sub_apply]
        ring
    · rw [dite_eq_right h]
      refine ⟨⟨measurable_const, measurable_const, ?_, ?_⟩, le_rfl, ?_⟩
      · simp [bernsteinFun_zero]
      · simp [bernsteinFun_zero]
      · simp [bernsteinBracketSize, bernsteinFun_zero, hρ]
  · rintro f ⟨D, hD, rfl⟩
    refine ⟨D, hD, fun ℓ u hadm hℓD hDu => ?_⟩
    have h : ∃ D₀ ∈ 𝒞, adm ℓ u ∧ ℓ ≤ D₀ ∧ D₀ ≤ u := ⟨D, hD, hadm, hℓD, hDu⟩
    dsimp only
    rw [dite_eq_left h]
    obtain ⟨hD₀, -, hℓD₀, hD₀u⟩ := h.choose_spec
    obtain ⟨-, -, hα⟩ := hαβ ℓ u hadm
    obtain ⟨hα₁, hβ₁⟩ := hταβ ℓ u D hadm hℓD hDu
    obtain ⟨hα₂, hβ₂⟩ := hταβ ℓ u _ hadm hℓD₀ hD₀u
    have hη2 : 0 ≤ η / 2 := by positivity
    refine ⟨fun x => ?_, fun x => ?_⟩ <;>
    · have hb := abs_sub_le_iff.1 (abs_log_div_sub_log_div_le (hq x) (hα x) (hα₁ x) (hβ₁ x)
        (hα₂ x) (hβ₂ x))
      have h1 := mul_le_mul_of_nonneg_left hb.1 hη2
      have h2 := mul_le_mul_of_nonneg_left hb.2 hη2
      dsimp only
      linarith

/-! ### The final bound -/

/-- `√n |(ℙ_n x − a) + (ℙ_m y − b)| ≤ (2/η)(|𝔾_n (η/2) x| + √(n/m) |𝔾_m (η/2) y|)`. -/
private theorem sqrt_mul_abs_le {n m : ℕ} (hn : 0 < n) (hm : 0 < m) {η : ℝ} (hη : 0 < η)
    (x : Fin n → ℝ) (y : Fin m → ℝ) (a b : ℝ) :
    Real.sqrt n * |((n : ℝ)⁻¹ * ∑ i, x i - a) + ((m : ℝ)⁻¹ * ∑ j, y j - b)| ≤
      2 / η * (|(Real.sqrt n)⁻¹ * ∑ i, (η / 2 * x i - η / 2 * a)| +
        Real.sqrt ((n : ℝ) / m) * |(Real.sqrt m)⁻¹ * ∑ j, (η / 2 * y j - η / 2 * b)|) := by
  have hx : (Real.sqrt n)⁻¹ * ∑ i, (η / 2 * x i - η / 2 * a) =
      η / 2 * ((Real.sqrt n)⁻¹ * ∑ i, (x i - a)) := by
    simp only [← mul_sub, ← Finset.mul_sum]
    ring
  have hy : (Real.sqrt m)⁻¹ * ∑ j, (η / 2 * y j - η / 2 * b) =
      η / 2 * ((Real.sqrt m)⁻¹ * ∑ j, (y j - b)) := by
    simp only [← mul_sub, ← Finset.mul_sum]
    ring
  rw [hx, hy, abs_mul (η / 2), abs_mul (η / 2), abs_of_pos (by positivity : (0 : ℝ) < η / 2)]
  calc Real.sqrt n * |((n : ℝ)⁻¹ * ∑ i, x i - a) + ((m : ℝ)⁻¹ * ∑ j, y j - b)|
      = |Real.sqrt n * ((n : ℝ)⁻¹ * ∑ i, x i + (m : ℝ)⁻¹ * ∑ j, y j - (a + b))| := by
        rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        congr 2
        ring
    _ = |(Real.sqrt n)⁻¹ * ∑ i, (x i - a) +
          Real.sqrt ((n : ℝ) / m) * ((Real.sqrt m)⁻¹ * ∑ j, (y j - b))| := by
        rw [sqrt_mul_twoSampleMean_sub_eq hn hm]
    _ ≤ |(Real.sqrt n)⁻¹ * ∑ i, (x i - a)| +
          Real.sqrt ((n : ℝ) / m) * |(Real.sqrt m)⁻¹ * ∑ j, (y j - b)| := by
        refine (abs_add_le _ _).trans_eq ?_
        rw [abs_mul (Real.sqrt _), abs_of_nonneg (Real.sqrt_nonneg _)]
    _ = 2 / η * (η / 2 * |(Real.sqrt n)⁻¹ * ∑ i, (x i - a)| +
          Real.sqrt ((n : ℝ) / m) * (η / 2 * |(Real.sqrt m)⁻¹ * ∑ j, (y j - b)|)) := by
        field_simp

/-- The final bound, with `J` the `d_θ`-bracketing integral and `A δ` the E4 radius. -/
private theorem final_bound_logRatio {J : ℝ≥0∞} {A δ η : ℝ} (hA : 0 < A) (hδ : 0 < δ)
    (hη : 0 < η) {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    ENNReal.ofReal (2 / η) * (((80 : ℝ≥0) : ℝ≥0∞) * (ENNReal.ofReal A * J) *
        (1 + ENNReal.ofReal A * J / ENNReal.ofReal ((A * δ) ^ 2 * Real.sqrt n)) +
      ENNReal.ofReal (Real.sqrt ((n : ℝ) / m)) * (((80 : ℝ≥0) : ℝ≥0∞) * (ENNReal.ofReal A * J) *
        (1 + ENNReal.ofReal A * J / ENNReal.ofReal ((A * δ) ^ 2 * Real.sqrt m)))) ≤
      ENNReal.ofReal (160 * A / η) * J * (1 + ENNReal.ofReal (Real.sqrt ((n : ℝ) / m)) +
        (1 + ENNReal.ofReal ((n : ℝ) / m)) * J / ENNReal.ofReal (A * δ ^ 2 * Real.sqrt n)) := by
  rcases eq_or_ne J ⊤ with rfl | hJ
  · have h : (1 + ENNReal.ofReal (Real.sqrt ((n : ℝ) / m)) + (1 + ENNReal.ofReal ((n : ℝ) / m)) *
        ⊤ / ENNReal.ofReal (A * δ ^ 2 * Real.sqrt n)) ≠ 0 :=
      ne_of_gt (lt_of_lt_of_le one_pos (le_self_add.trans le_self_add))
    have hc : ENNReal.ofReal (160 * A / η) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
    rw [ENNReal.mul_top hc, ENNReal.top_mul h]
    exact le_top
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hsn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hn'
  have hsm : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.2 hm'
  rw [← ENNReal.ofReal_toReal hJ]
  have hj : 0 ≤ J.toReal := ENNReal.toReal_nonneg
  generalize J.toReal = j at hj ⊢
  have key : 2 / η * (80 * (A * j) * (1 + A * j / ((A * δ) ^ 2 * Real.sqrt n)) +
      Real.sqrt ((n : ℝ) / m) * (80 * (A * j) * (1 + A * j / ((A * δ) ^ 2 * Real.sqrt m)))) =
      160 * A / η * j * (1 + Real.sqrt ((n : ℝ) / m) +
        (1 + (n : ℝ) / m) * j / (A * δ ^ 2 * Real.sqrt n)) := by
    rw [Real.sqrt_div hn'.le]
    have hs := Real.sq_sqrt hn'.le
    have ht := Real.sq_sqrt hm'.le
    generalize Real.sqrt (n : ℝ) = s at hs hsn ⊢
    generalize Real.sqrt (m : ℝ) = t at ht hsm ⊢
    rw [← hs, ← ht]
    field_simp
    ring
  have key' := ENNReal.ofReal_le_ofReal key.le
  simp (disch := positivity) only [ENNReal.ofReal_add, ENNReal.ofReal_mul,
    ENNReal.ofReal_div_of_pos, ENNReal.ofReal_one, ENNReal.ofReal_ofNat, ENNReal.coe_ofNat]
    at key' ⊢
  exact key'

/-! ### Theorem S.2: scalar and population facts -/

/-- `log d − log q ≤ log(d/q)` for `0 < d ≤ 1` and `q ≥ 0`: equality if `q > 0`; at `q = 0` the
left side is `log d ≤ 0` and the right side `log 0 = 0`. -/
private theorem log_sub_log_le_log_div {d q : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) (hq : 0 ≤ q) :
    Real.log d - Real.log q ≤ Real.log (d / q) := by
  rcases hq.eq_or_lt with rfl | hq
  · simpa using Real.log_nonpos hd.le hd1
  · rw [Real.log_div hd.ne' hq.ne']

/-- A finite Bernstein "norm" of `η f` makes `f` integrable, since `|t| ≤ K(t) + 1`. -/
private theorem integrable_of_bernsteinFunSq_ne_top {P : Measure 𝒳} [IsFiniteMeasure P]
    {f : 𝒳 → ℝ} {η : ℝ} (hη : 0 < η) (hf : Measurable f)
    (h : bernsteinFunSq P (fun x => η * f x) ≠ ⊤) : Integrable f P := by
  have hpt : ∀ t : ℝ, |t| ≤ bernsteinKernel 1 t + 1 := by
    intro t
    have h1 := Real.quadratic_le_exp_of_nonneg (abs_nonneg t)
    simp only [bernsteinKernel, one_mul]
    nlinarith [sq_nonneg (|t| - 1 / 2)]
  have hfi : HasFiniteIntegral (fun x => η * f x) P := by
    show ∫⁻ x, ‖η * f x‖ₑ ∂P < ⊤
    calc ∫⁻ x, ‖η * f x‖ₑ ∂P
        ≤ ∫⁻ x, ENNReal.ofReal (bernsteinKernel 1 (η * f x)) + 1 ∂P := by
          refine lintegral_mono fun x => ?_
          rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_one,
            ← ENNReal.ofReal_add (bernsteinKernel_nonneg _ _) zero_le_one]
          exact ENNReal.ofReal_le_ofReal (hpt _)
      _ = bernsteinFunSq P (fun x => η * f x) + P univ := by
          rw [lintegral_add_right _ measurable_const, lintegral_one]
          rfl
      _ < ⊤ := ENNReal.add_lt_top.2 ⟨h.lt_top, measure_lt_top _ _⟩
  have hI : Integrable (fun x => η * f x) P :=
    ⟨(measurable_const.mul hf).aestronglyMeasurable, hfi⟩
  exact (hI.const_mul η⁻¹).congr
    (Filter.Eventually.of_forall fun x => inv_mul_cancel_left₀ hη.ne' (f x))

/-- `P₀ log(D/D_θ) + P_θ log((1 − D)/(1 − D_θ)) ≤ 0` when both log ratios are integrable: it is
`M_θ(D) − M_θ(D_θ)`, and the oracle minimizes the loss. -/
private theorem integral_logRatio_add_le {P₀ P : Measure 𝒳} [IsProbabilityMeasure P₀]
    [IsProbabilityMeasure P] {D : 𝒳 → ℝ} (hD : IsDisc D)
    (h₀ : Integrable (fun x => Real.log (D x / oracleDisc P₀ P x)) P₀)
    (h₁ : Integrable (fun x => Real.log ((1 - D x) / (1 - oracleDisc P₀ P x))) P) :
    ∫ x, Real.log (D x / oracleDisc P₀ P x) ∂P₀ +
      ∫ x, Real.log ((1 - D x) / (1 - oracleDisc P₀ P x)) ∂P ≤ 0 := by
  have hac₀ : P₀ ≪ P₀ + P := Measure.absolutelyContinuous_of_le (Measure.le_add_right le_rfl)
  have hac : P ≪ P₀ + P := Measure.absolutelyContinuous_of_le (Measure.le_add_left le_rfl)
  have hfin := popLoss_oracleDisc_ne_top (P₀ := P₀) (P := P)
  rw [popLoss, ENNReal.add_ne_top] at hfin
  -- `log D_θ` and `log (1 − D_θ)` are integrable: their losses are finite and their signs fixed.
  have ho₀ : Integrable (fun x => -Real.log (oracleDisc P₀ P x)) P₀ := by
    refine ⟨measurable_oracleDisc.log.neg.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal ?_).2 hfin.1.lt_top⟩
    filter_upwards [hac₀.ae_le (oracleDisc_le_one_ae (P₀ := P₀) (P := P))] with x hx
    exact neg_nonneg.2 (Real.log_nonpos (oracleDisc_nonneg x) hx)
  have ho₁ : Integrable (fun x => -Real.log (1 - oracleDisc P₀ P x)) P := by
    refine ⟨(measurable_const.sub measurable_oracleDisc).log.neg.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal ?_).2 hfin.2.lt_top⟩
    filter_upwards [hac.ae_le (oracleDisc_le_one_ae (P₀ := P₀) (P := P))] with x hx
    exact neg_nonneg.2 (Real.log_nonpos (sub_nonneg.2 hx) (sub_le_self _ (oracleDisc_nonneg x)))
  have hlo₀ : Integrable (fun x => Real.log (oracleDisc P₀ P x)) P₀ := by simpa using ho₀.neg
  have hlo₁ : Integrable (fun x => Real.log (1 - oracleDisc P₀ P x)) P := by simpa using ho₁.neg
  -- `log(D/D_θ) = log D − log D_θ` where `D_θ > 0`, which holds `P₀`-a.e.; likewise for `1 − D`.
  have e₀ : (fun x => Real.log (D x / oracleDisc P₀ P x) + Real.log (oracleDisc P₀ P x))
      =ᵐ[P₀] fun x => Real.log (D x) := by
    filter_upwards [oracleDisc_pos_ae (P₀ := P₀) (P := P)] with x hx
    rw [Real.log_div (hD.2 x).1.ne' hx.ne']
    ring
  have hpos₁ : ∀ᵐ x ∂P, 0 < 1 - oracleDisc P₀ P x := by
    filter_upwards [oracleDisc_pos_ae (P₀ := P) (P := P₀),
      hac.ae_le (oracleDisc_add_swap_ae (P₀ := P₀) (P := P))] with x hx hsum
    linarith
  have e₁ : (fun x => Real.log ((1 - D x) / (1 - oracleDisc P₀ P x)) +
      Real.log (1 - oracleDisc P₀ P x)) =ᵐ[P] fun x => Real.log (1 - D x) := by
    filter_upwards [hpos₁] with x hx
    rw [Real.log_div (sub_pos.2 (hD.2 x).2).ne' hx.ne']
    ring
  have hlD₀ : Integrable (fun x => Real.log (D x)) P₀ := (h₀.add hlo₀).congr e₀
  have hlD₁ : Integrable (fun x => Real.log (1 - D x)) P := (h₁.add hlo₁).congr e₁
  have hDfin : popLoss P₀ P D ≠ ⊤ := by
    rw [popLoss, ENNReal.add_ne_top]
    exact ⟨hlD₀.neg.lintegral_lt_top.ne, hlD₁.neg.lintegral_lt_top.ne⟩
  have hcrit : popCrit P₀ P D - popCrit P₀ P (oracleDisc P₀ P) ≤ 0 := by
    rw [popCrit_eq_neg_toReal_popLoss hD hDfin, popCrit_oracleDisc_eq, sub_nonpos, neg_le_neg_iff]
    exact ENNReal.toReal_mono hDfin (popLoss_oracleDisc_le hD)
  rw [popCrit, popCrit, ← integral_congr_ae e₀, ← integral_congr_ae e₁,
    integral_add h₀ hlo₀, integral_add h₁ hlo₁] at hcrit
  linarith

/-- The extended-real bound at radius `K δ`, with `J ≤ j ≤ c δ² s`, is at most a
constant times `δ² s`. -/
private theorem ofReal_mul_bound_le {J : ℝ≥0∞} {k j c A K δ s a a' b b' : ℝ} (hk : 0 ≤ k)
    (hj : 0 ≤ j) (hJ : J ≤ ENNReal.ofReal j) (hjc : j ≤ c * (δ ^ 2 * s)) (hA : 0 < A)
    (hK : 0 < K) (hδ : 0 < δ) (hs : 0 < s) (ha : 0 ≤ a) (haa : a ≤ a') (hb : 0 ≤ b)
    (hbb : b ≤ b') :
    ENNReal.ofReal k * J * (1 + ENNReal.ofReal a +
        (1 + ENNReal.ofReal b) * J / ENNReal.ofReal (A * (K * δ) ^ 2 * s)) ≤
      ENNReal.ofReal (k * c * (1 + a' + (1 + b') * c / (A * K ^ 2)) * (δ ^ 2 * s)) := by
  have hcw : 0 ≤ c * (δ ^ 2 * s) := hj.trans hjc
  calc ENNReal.ofReal k * J * (1 + ENNReal.ofReal a +
        (1 + ENNReal.ofReal b) * J / ENNReal.ofReal (A * (K * δ) ^ 2 * s))
      ≤ ENNReal.ofReal k * ENNReal.ofReal j * (1 + ENNReal.ofReal a +
          (1 + ENNReal.ofReal b) * ENNReal.ofReal j / ENNReal.ofReal (A * (K * δ) ^ 2 * s)) := by
        gcongr
    _ = ENNReal.ofReal (k * j * (1 + a + (1 + b) * j / (A * (K * δ) ^ 2 * s))) := by
        simp (disch := positivity) only [ENNReal.ofReal_add, ENNReal.ofReal_mul,
          ENNReal.ofReal_div_of_pos, ENNReal.ofReal_one]
    _ ≤ ENNReal.ofReal (k * c * (1 + a' + (1 + b') * c / (A * K ^ 2)) * (δ ^ 2 * s)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        calc k * j * (1 + a + (1 + b) * j / (A * (K * δ) ^ 2 * s))
            ≤ k * (c * (δ ^ 2 * s)) *
                (1 + a' + (1 + b') * (c * (δ ^ 2 * s)) / (A * (K * δ) ^ 2 * s)) := by
              gcongr
              linarith
          _ = k * c * (1 + a' + (1 + b') * c / (A * K ^ 2)) * (δ ^ 2 * s) := by
              field_simp

namespace Setting

variable {Ω : Type u} {𝒵 Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒵]
  (S : Setting Ω 𝒳 𝒵 Θ)

/-- The second part of **Assumption S.3**: brackets with `0 < ℓ`, `u < 1` and
`(P₀ + P_θ)((D_θ/ℓ)(√u − √ℓ)²)`, `(P₀ + P_θ)(((1 − D_θ)/(1 − u))(√(1 − ℓ) − √(1 − u))²)` at most
`C d_θ(u, ℓ)²`. -/
def DiscBracketAdmS3 (θ : Θ) (C : ℝ≥0) (ℓ u : 𝒳 → ℝ) : Prop :=
  DiscBracketAdm ℓ u ∧ (∀ x, 0 < ℓ x ∧ u x < 1) ∧
  ∫⁻ x, ENNReal.ofReal (S.oracle θ x / ℓ x * (Real.sqrt (u x) - Real.sqrt (ℓ x)) ^ 2)
      ∂(S.P₀ + S.model θ) ≤ C * discDistSq (S.P₀ + S.model θ) u ℓ ∧
  ∫⁻ x, ENNReal.ofReal ((1 - S.oracle θ x) / (1 - u x) *
      (Real.sqrt (1 - ℓ x) - Real.sqrt (1 - u x)) ^ 2)
      ∂(S.P₀ + S.model θ) ≤ C * discDistSq (S.P₀ + S.model θ) u ℓ

/-- E4 for the log discriminator ratio, on a class with a Bernstein bound at exponent `η` and
Assumption S.3 brackets; `A = 1 + √B + 2√C`, `J = J_[](δ, 𝒞, d_θ)` with those brackets. -/
theorem outerLIntegral_sup_logRatio_le (θ : Θ)
    {Dθ : 𝒳 → ℝ} (hDθm : Measurable Dθ) (hDθ : ∀ x, Dθ x ∈ Set.Icc 0 1)
    (hDθae : Dθ =ᵐ[S.P₀ + S.model θ] S.oracle θ) {𝒞 : Set (𝒳 → ℝ)} {δ η B : ℝ} {C : ℝ≥0}
    (hδ : 0 < δ) (hη : 0 < η) (hη1 : η ≤ 1) (hB : 0 ≤ B)
    (h𝒞 : ∀ D ∈ 𝒞, IsDisc D ∧
      discDistSq (S.P₀ + S.model θ) D (S.oracle θ) ≤ ENNReal.ofReal (δ ^ 2) ∧
      bernsteinFunSq S.P₀ (fun x => η * Real.log (D x / S.oracle θ x))
        ≤ ENNReal.ofReal (B * δ ^ 2) ∧
      bernsteinFunSq (S.model θ)
          (fun x => η * Real.log ((1 - D x) / (1 - S.oracle θ x)))
        ≤ ENNReal.ofReal (B * δ ^ 2))
    {n : ℕ} (hn : 0 < n) (hmn : 0 < S.m n) :
    outerLIntegral S.μ (fun ω => ⨆ D ∈ 𝒞, ENNReal.ofReal (Real.sqrt n *
        |((n : ℝ)⁻¹ * ∑ i : Fin n, Real.log (D (S.X i ω) / Dθ (S.X i ω))
          - ∫ x, Real.log (D x / Dθ x) ∂S.P₀) +
        ((S.m n : ℝ)⁻¹ * ∑ j : Fin (S.m n),
            Real.log ((1 - D (S.T θ (S.Z j ω))) / (1 - Dθ (S.T θ (S.Z j ω))))
          - ∫ x, Real.log ((1 - D x) / (1 - Dθ x)) ∂S.model θ)|)) ≤
      ENNReal.ofReal (160 * (1 + Real.sqrt B + 2 * Real.sqrt C) / η) *
        discBracketingIntegral (S.P₀ + S.model θ) (S.DiscBracketAdmS3 θ C) δ 𝒞 *
        (1 + ENNReal.ofReal (Real.sqrt ((n : ℝ) / S.m n)) +
          (1 + ENNReal.ofReal ((n : ℝ) / S.m n)) *
            discBracketingIntegral (S.P₀ + S.model θ) (S.DiscBracketAdmS3 θ C) δ 𝒞 /
              ENNReal.ofReal ((1 + Real.sqrt B + 2 * Real.sqrt C) * δ ^ 2 * Real.sqrt n)) := by
  have hA0 : 0 < 1 + Real.sqrt B + 2 * Real.sqrt C := by positivity
  have hsB : Real.sqrt B ≤ 1 + Real.sqrt B + 2 * Real.sqrt C := by
    linarith [Real.sqrt_nonneg (C : ℝ)]
  have hsC : 2 * Real.sqrt C < 1 + Real.sqrt B + 2 * Real.sqrt C := by
    linarith [Real.sqrt_nonneg B]
  set A := 1 + Real.sqrt B + 2 * Real.sqrt C with hA
  set J := discBracketingIntegral (S.P₀ + S.model θ) (S.DiscBracketAdmS3 θ C) δ 𝒞 with hJ
  set F₁ : Set (𝒳 → ℝ) := (fun D x => η / 2 * Real.log (D x / Dθ x)) '' 𝒞 with hF₁
  set F₂ : Set (𝒳 → ℝ) :=
    (fun D x => η / 2 * Real.log ((1 - D x) / (1 - Dθ x))) '' 𝒞 with hF₂
  set c := ENNReal.ofReal (Real.sqrt ((n : ℝ) / S.m n)) with hc
  -- The class hypotheses with `Dθ` in place of `D_θ`.
  have hae₀ : Dθ =ᵐ[S.P₀] S.oracle θ :=
    hDθae.filter_mono (ae_mono (Measure.le_add_right le_rfl))
  have hae₁ : Dθ =ᵐ[S.model θ] S.oracle θ :=
    hDθae.filter_mono (ae_mono (Measure.le_add_left le_rfl))
  have hf₁ : ∀ D ∈ 𝒞, bernsteinFunSq S.P₀ (fun x => η * Real.log (D x / Dθ x)) ≤
      ENNReal.ofReal (B * δ ^ 2) := by
    intro D hD
    calc bernsteinFunSq S.P₀ (fun x => η * Real.log (D x / Dθ x))
        = bernsteinFunSq S.P₀ (fun x => η * Real.log (D x / S.oracle θ x)) :=
          lintegral_congr_ae (hae₀.mono fun x hx => by simp only [hx])
      _ ≤ _ := (h𝒞 D hD).2.2.1
  have hf₂ : ∀ D ∈ 𝒞, bernsteinFunSq (S.model θ)
      (fun x => η * Real.log ((1 - D x) / (1 - Dθ x))) ≤ ENNReal.ofReal (B * δ ^ 2) := by
    intro D hD
    calc bernsteinFunSq (S.model θ) (fun x => η * Real.log ((1 - D x) / (1 - Dθ x)))
        = bernsteinFunSq (S.model θ)
            (fun x => η * Real.log ((1 - D x) / (1 - S.oracle θ x))) :=
          lintegral_congr_ae (hae₁.mono fun x hx => by simp only [hx])
      _ ≤ _ := (h𝒞 D hD).2.2.2
  -- Pointwise: the supremum is at most `(2/η)(‖𝔾_n‖_{F₁} + √(n/m) ‖𝔾_m‖_{F₂})`.
  have hpt : ∀ ω, (⨆ D ∈ 𝒞, ENNReal.ofReal (Real.sqrt n *
        |((n : ℝ)⁻¹ * ∑ i : Fin n, Real.log (D (S.X i ω) / Dθ (S.X i ω))
          - ∫ x, Real.log (D x / Dθ x) ∂S.P₀) +
        ((S.m n : ℝ)⁻¹ * ∑ j : Fin (S.m n),
            Real.log ((1 - D (S.T θ (S.Z j ω))) / (1 - Dθ (S.T θ (S.Z j ω))))
          - ∫ x, Real.log ((1 - D x) / (1 - Dθ x)) ∂S.model θ)|)) ≤
      ENNReal.ofReal (2 / η) * (empProcSup S.P₀ F₁ (fun i : Fin n => S.X i ω) +
        c * empProcSup (S.model θ) F₂ (fun j : Fin (S.m n) => S.T θ (S.Z j ω))) := by
    intro ω
    refine iSup₂_le fun D hD => ?_
    set E := empProc S.P₀ (fun x => η / 2 * Real.log (D x / Dθ x))
      (fun i : Fin n => S.X i ω) with hE
    set G := empProc (S.model θ) (fun x => η / 2 * Real.log ((1 - D x) / (1 - Dθ x)))
      (fun j : Fin (S.m n) => S.T θ (S.Z j ω)) with hG
    calc _ ≤ ENNReal.ofReal (2 / η * (|E| + Real.sqrt ((n : ℝ) / S.m n) * |G|)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [hE, hG]
          simp only [empProc, integral_const_mul]
          exact sqrt_mul_abs_le hn hmn hη _ _ _ _
      _ = ENNReal.ofReal (2 / η) * (ENNReal.ofReal |E| + c * ENNReal.ofReal |G|) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (abs_nonneg _) (by positivity),
            ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
      _ ≤ ENNReal.ofReal (2 / η) * (empProcSup S.P₀ F₁ (fun i : Fin n => S.X i ω) +
            c * empProcSup (S.model θ) F₂
              (fun j : Fin (S.m n) => S.T θ (S.Z j ω))) := by
          gcongr
          · exact le_iSup₂_of_le (f := fun f (_ : f ∈ F₁) => ENNReal.ofReal
              |empProc S.P₀ f (fun i : Fin n => S.X i ω)|) _
              (mem_image_of_mem _ hD) le_rfl
          · exact le_iSup₂_of_le (f := fun f (_ : f ∈ F₂) => ENNReal.ofReal
              |empProc (S.model θ) f (fun j : Fin (S.m n) => S.T θ (S.Z j ω))|) _
              (mem_image_of_mem _ hD) le_rfl
  -- Each class lies in the Bernstein ball of radius `A δ`.
  have hBA : ENNReal.ofReal (B * δ ^ 2) ≤ ENNReal.ofReal ((A * δ) ^ 2) := by
    refine ENNReal.ofReal_le_ofReal ?_
    have hBA2 : B ≤ A ^ 2 := by
      rw [← Real.sq_sqrt hB]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg B) hsB 2
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right hBA2 (sq_nonneg δ)
  have hhalf : ∀ L : ℝ, |η / 2 * L| ≤ |η * L| := fun L => by
    rw [abs_mul, abs_mul, abs_of_pos hη, abs_of_pos (by positivity : (0 : ℝ) < η / 2)]
    nlinarith [abs_nonneg L]
  have hB₁ : ∀ f ∈ F₁, Measurable f ∧ bernsteinFun S.P₀ f ≤ ENNReal.ofReal (A * δ) := by
    rintro f ⟨D, hD, rfl⟩
    refine ⟨measurable_const.mul (((h𝒞 D hD).1.1.div hDθm).log),
      rpow_half_le_of_le_sq (by positivity) ?_⟩
    calc bernsteinFunSq S.P₀ (fun x => η / 2 * Real.log (D x / Dθ x))
        ≤ bernsteinFunSq S.P₀ (fun x => η * Real.log (D x / Dθ x)) :=
          lintegral_mono fun x =>
            ENNReal.ofReal_le_ofReal (bernsteinKernel_one_le_of_abs_le (hhalf _))
      _ ≤ ENNReal.ofReal ((A * δ) ^ 2) := (hf₁ D hD).trans hBA
  have hB₂ : ∀ f ∈ F₂, Measurable f ∧
      bernsteinFun (S.model θ) f ≤ ENNReal.ofReal (A * δ) := by
    rintro f ⟨D, hD, rfl⟩
    refine ⟨measurable_const.mul (((measurable_const.sub (h𝒞 D hD).1.1).div
      (measurable_const.sub hDθm)).log), rpow_half_le_of_le_sq (by positivity) ?_⟩
    calc bernsteinFunSq (S.model θ)
          (fun x => η / 2 * Real.log ((1 - D x) / (1 - Dθ x)))
        ≤ bernsteinFunSq (S.model θ)
            (fun x => η * Real.log ((1 - D x) / (1 - Dθ x))) :=
          lintegral_mono fun x =>
            ENNReal.ofReal_le_ofReal (bernsteinKernel_one_le_of_abs_le (hhalf _))
      _ ≤ ENNReal.ofReal ((A * δ) ^ 2) := (hf₂ D hD).trans hBA
  -- E4 on the actual and on the synthetic sample.
  have hAδ : 0 < A * δ := mul_pos hA0 hδ
  have hE₁ := EmpiricalProcess.outerLIntegral_sample_empProcSup_le S.measurable_X S.indep_X
    S.law_X F₁ hn hAδ hB₁
  have hE₂ := EmpiricalProcess.outerLIntegral_sample_empProcSup_le (X := fun j ω => S.T θ (S.Z j ω))
    (fun j => (S.measurable_T θ).comp (S.measurable_Z j)) (S.iIndepFun_synthetic θ)
    (S.law_synthetic θ) F₂ hmn hAδ hB₂
  -- Bracket transfer: `J_B(A δ, F_i) ≤ A J`.
  have hJ₁ : bBracketingIntegral S.P₀ (A * δ) F₁ ≤ ENNReal.ofReal A * J :=
    bracketingIntegral_le_of_bracketingNumber_le hA0 (t := δ) fun ε hε =>
      bracketingNumber_centred_le (τ := fun D => D) (q := Dθ) (α := fun ℓ _ => ℓ)
        (β := fun _ u => u) hη (mul_pos hA0 hε) hDθm (fun x => (hDθ x).1)
        (fun D hD => ⟨(h𝒞 D hD).1.1, ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hf₁ D hD)⟩)
        (fun _ _ _ _ hℓD hDu => ⟨hℓD, hDu⟩)
        (fun _ _ hadm => ⟨hadm.1.1, hadm.1.2.1, fun x => (hadm.2.1 x).1⟩)
        (fun ℓ u hadm hℓu hsize => rpow_half_lt_of_le_mul hε hsC
          ((bernsteinFunSq_log_div_le (p := S.oracle θ) measurable_oracleDisc
            withDensity_oracleDisc (fun x => (hadm.2.1 x).1) hℓu hη hη1).trans
            (mul_le_mul_of_nonneg_left hadm.2.2.1 zero_le)) hsize)
  have hJ₂ : bBracketingIntegral (S.model θ) (A * δ) F₂ ≤ ENNReal.ofReal A * J :=
    bracketingIntegral_le_of_bracketingNumber_le hA0 (t := δ) fun ε hε =>
      bracketingNumber_centred_le (τ := fun D x => 1 - D x) (q := fun x => 1 - Dθ x)
        (α := fun _ u x => 1 - u x) (β := fun ℓ _ x => 1 - ℓ x) hη (mul_pos hA0 hε)
        (measurable_const.sub hDθm) (fun x => sub_nonneg.2 (hDθ x).2)
        (fun D hD => ⟨measurable_const.sub (h𝒞 D hD).1.1,
          ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hf₂ D hD)⟩)
        (fun _ _ _ _ hℓD hDu => ⟨fun x => by dsimp only; linarith [hDu x],
          fun x => by dsimp only; linarith [hℓD x]⟩)
        (fun _ _ hadm => ⟨measurable_const.sub hadm.1.2.1, measurable_const.sub hadm.1.1,
          fun x => sub_pos.2 (hadm.2.1 x).2⟩)
        (fun ℓ u hadm hℓu hsize => rpow_half_lt_of_le_mul hε hsC
          ((bernsteinFunSq_log_div_le (p := fun x => 1 - S.oracle θ x)
            (a := fun x => 1 - u x) (b := fun x => 1 - ℓ x)
            (measurable_const.sub measurable_oracleDisc) withDensity_one_sub_oracleDisc
            (fun x => sub_pos.2 (hadm.2.1 x).2) (fun x => by linarith [hℓu x]) hη hη1).trans
            (mul_le_mul_of_nonneg_left hadm.2.2.2 zero_le)) hsize)
  calc outerLIntegral S.μ _
      ≤ outerLIntegral S.μ (fun ω => ENNReal.ofReal (2 / η) *
          (empProcSup S.P₀ F₁ (fun i : Fin n => S.X i ω) +
          c * empProcSup (S.model θ) F₂ (fun j : Fin (S.m n) => S.T θ (S.Z j ω)))) :=
        outerLIntegral_mono hpt
    _ ≤ ENNReal.ofReal (2 / η) * outerLIntegral S.μ (fun ω =>
          empProcSup S.P₀ F₁ (fun i : Fin n => S.X i ω) +
          c * empProcSup (S.model θ) F₂ (fun j : Fin (S.m n) => S.T θ (S.Z j ω))) :=
        outerLIntegral_const_mul_le _ _
    _ ≤ ENNReal.ofReal (2 / η) * (outerLIntegral S.μ (fun ω =>
          empProcSup S.P₀ F₁ (fun i : Fin n => S.X i ω)) +
        c * outerLIntegral S.μ (fun ω =>
          empProcSup (S.model θ) F₂ (fun j : Fin (S.m n) => S.T θ (S.Z j ω)))) :=
        mul_le_mul_of_nonneg_left ((outerLIntegral_add_le _ _).trans
          (add_le_add le_rfl (outerLIntegral_const_mul_le _ _))) zero_le
    _ ≤ ENNReal.ofReal (2 / η) * (((80 : ℝ≥0) : ℝ≥0∞) *
          bBracketingIntegral S.P₀ (A * δ) F₁ *
          (1 + bBracketingIntegral S.P₀ (A * δ) F₁ /
            ENNReal.ofReal ((A * δ) ^ 2 * Real.sqrt n)) +
        c * (((80 : ℝ≥0) : ℝ≥0∞) * bBracketingIntegral (S.model θ) (A * δ) F₂ *
          (1 + bBracketingIntegral (S.model θ) (A * δ) F₂ /
            ENNReal.ofReal ((A * δ) ^ 2 * Real.sqrt (S.m n))))) :=
        mul_le_mul_of_nonneg_left (add_le_add hE₁ (mul_le_mul_of_nonneg_left hE₂ zero_le)) zero_le
    _ ≤ ENNReal.ofReal (2 / η) * (((80 : ℝ≥0) : ℝ≥0∞) * (ENNReal.ofReal A * J) *
          (1 + ENNReal.ofReal A * J / ENNReal.ofReal ((A * δ) ^ 2 * Real.sqrt n)) +
        c * (((80 : ℝ≥0) : ℝ≥0∞) * (ENNReal.ofReal A * J) *
          (1 + ENNReal.ofReal A * J / ENNReal.ofReal ((A * δ) ^ 2 * Real.sqrt (S.m n))))) := by
        gcongr
    _ ≤ _ := final_bound_logRatio hA0 hδ hη hn hmn

/-- For every `ω`: `𝕄_θ(D) − 𝕄_θ(D_θ) ≤ ℙ₀ log(D/D_θ) + ℙ_θ log((1 − D)/(1 − D_θ))`. -/
theorem sampleCrit_sub_le_logRatio (n : ℕ) (θ : Θ) {Dθ D : 𝒳 → ℝ}
    (hDθ : ∀ x, Dθ x ∈ Set.Icc 0 1) (hD : IsDisc D) (ω : Ω) :
    S.sampleCrit n θ D ω - S.sampleCrit n θ Dθ ω ≤
      (n : ℝ)⁻¹ * ∑ i : Fin n, Real.log (D (S.X i ω) / Dθ (S.X i ω)) +
      (S.m n : ℝ)⁻¹ * ∑ j : Fin (S.m n),
        Real.log ((1 - D (S.T θ (S.Z j ω))) / (1 - Dθ (S.T θ (S.Z j ω)))) := by
  have h₁ : (n : ℝ)⁻¹ * ∑ i : Fin n, Real.log (D (S.X i ω)) -
      (n : ℝ)⁻¹ * ∑ i : Fin n, Real.log (Dθ (S.X i ω)) ≤
      (n : ℝ)⁻¹ * ∑ i : Fin n, Real.log (D (S.X i ω) / Dθ (S.X i ω)) := by
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    gcongr with i
    exact log_sub_log_le_log_div ((hD.2 _).1) ((hD.2 _).2.le) (hDθ _).1
  have h₂ : (S.m n : ℝ)⁻¹ * ∑ j : Fin (S.m n), Real.log (1 - D (S.T θ (S.Z j ω))) -
      (S.m n : ℝ)⁻¹ * ∑ j : Fin (S.m n), Real.log (1 - Dθ (S.T θ (S.Z j ω))) ≤
      (S.m n : ℝ)⁻¹ * ∑ j : Fin (S.m n),
        Real.log ((1 - D (S.T θ (S.Z j ω))) / (1 - Dθ (S.T θ (S.Z j ω)))) := by
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    gcongr with j
    exact log_sub_log_le_log_div (sub_pos.2 (hD.2 _).2) (by linarith [(hD.2 (S.T θ (S.Z j ω))).1])
      (sub_nonneg.2 (hDθ _).2)
  unfold sampleCrit empCrit
  linarith

/-- **Theorem S.2** (rate of convergence of the objective function).

`Dθ` is a version of the oracle: measurable, `[0, 1]`-valued, and equal to `S.oracle θ` almost
everywhere under `P₀ + P_θ`; the sample criterion evaluates it at data points, while `hT` and the
sieve balls `𝒟_{θ,δ}` are stated with `S.oracle θ`. `hS1` is Assumption S.1 with the brackets
`DiscBracketAdmS3 θ C`, which also carry the second part of Assumption S.3 (pointwise
`0 < ℓ`, `u < 1`). `hS2` is Assumption S.2. `hT` is (T), the first part of Assumption S.3, on
`𝒟_{θ,Kδ_n}` for every `K > 0` (item 6 of `docs/Deviations.md`).
`hδn` asks `δ_n > 0` eventually; the paper allows `δ_n ≥ 0`. -/
theorem criterion_rate {κ : ℝ} (hm : GrowingSynthetic S.m κ) (θ : Θ)
    {Dθ : 𝒳 → ℝ} (hDθm : Measurable Dθ) (hDθ : ∀ x, Dθ x ∈ Set.Icc 0 1)
    (hDθae : Dθ =ᵐ[S.P₀ + S.model θ] S.oracle θ)
    {𝒟 : ℕ → Set (𝒳 → ℝ)} (h𝒟 : ∀ n, ∀ D ∈ 𝒟 n, IsDisc D)
    {Dhat : ℕ → Ω → 𝒳 → ℝ} (hDhat : ∀ n ω, Dhat n ω ∈ 𝒟 n)
    {δn : ℕ → ℝ} (hδn : ∀ᶠ n in atTop, 0 < δn n)
    (hS1 : ∃ C : ℝ≥0, S.SieveEntropy (S.DiscBracketAdmS3 θ C) 𝒟 θ δn)
    (hS2 : BoundedOuterProb (fun _ => S.μ) fun n ω =>
      max 0 ((S.sampleCrit n θ Dθ ω - S.sampleCrit n θ (Dhat n ω) ω) / δn n ^ 2))
    (hT : ∀ K : ℝ, 0 < K →
      TailCond S.P₀ (S.model θ) fun n => S.sieveBall 𝒟 θ n (K * δn n)) :
    BoundedOuterProb (fun _ => S.μ) fun n ω =>
      |S.sampleCrit n θ (Dhat n ω) ω - S.sampleCrit n θ Dθ ω| / δn n ^ 2 := by
  obtain ⟨C, hS1C⟩ := hS1
  -- Theorem S.1: `D̂` lies in `𝒟_{θ,Kδ_n}` with high probability.
  have hrate := S.discriminator_rate hm θ hDθm hDθ hDθae h𝒟 hDhat hδn
    (SieveEntropy.mono S (fun _ _ h => h.1) hS1C) hS2
  obtain ⟨α, -, Jbar, C₀, hJ, hJratio, hJδ⟩ := hS1C
  obtain ⟨hκ, hmpos, hmlim⟩ := hm
  have hnm : ∀ᶠ n : ℕ in atTop, (n : ℝ) / S.m n ≤ κ + 1 :=
    (hmlim.eventually_lt_const (lt_add_one κ)).mono fun _ h => h.le
  have hae₀ : Dθ =ᵐ[S.P₀] S.oracle θ :=
    hDθae.filter_mono (ae_mono (Measure.le_add_right le_rfl))
  have hae₁ : Dθ =ᵐ[S.model θ] S.oracle θ :=
    hDθae.filter_mono (ae_mono (Measure.le_add_left le_rfl))
  intro ε hε
  have hε3 : 0 < ε / 3 := by positivity
  obtain ⟨K₁, hK₁⟩ := hrate (ε / 3) hε3
  obtain ⟨K₂, hK₂⟩ := hS2 (ε / 3) hε3
  set K := max K₁ 1 with hKdef
  have hK1 : 1 ≤ K := le_max_right _ _
  have hK0 : 0 < K := by linarith
  -- (T) on `𝒟_{θ,Kδ_n}` gives the Bernstein bounds.
  obtain ⟨η, ⟨hη, hη1⟩, C', hC'⟩ :=
    (tailCond_iff_bernsteinCond (fun n D hD => h𝒟 n D hD.1)).1 (hT K hK0)
  set c₁ : ℝ := K ^ α * max C₀ 0 with hc₁
  set c₂ : ℝ := 160 * (1 + Real.sqrt C' + 2 * Real.sqrt C) / η * c₁ *
    (1 + Real.sqrt (κ + 1) + (1 + (κ + 1)) * c₁ / ((1 + Real.sqrt C' + 2 * Real.sqrt C) * K ^ 2))
    with hc₂
  have hc₂0 : 0 ≤ c₂ := by positivity
  set L := max K₂ (max (3 * c₂ / ε) 1) with hLdef
  have hL0 : 0 < L := lt_of_lt_of_le one_pos ((le_max_right _ _).trans (le_max_right _ _))
  have hLK₂ : K₂ ≤ L := le_max_left _ _
  have hLc : 3 * c₂ / ε ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  refine ⟨L, ?_⟩
  filter_upwards [hK₁, hK₂, hC', hδn, eventually_gt_atTop 0, hmpos, hnm, hJ, hJratio,
    hJδ] with n h₁ h₂ hB hδ hn hmn hnm' hJn hJr hJδ'
  have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hn)
  have hδ2 : 0 < δn n ^ 2 := by positivity
  have hw : 0 < δn n ^ 2 * Real.sqrt n := by positivity
  set 𝒞 := S.sieveBall 𝒟 θ n (K * δn n) with h𝒞def
  -- The class hypotheses at radius `K δ_n`, with `B = C'`.
  have h𝒞 : ∀ D ∈ 𝒞, IsDisc D ∧
      discDistSq (S.P₀ + S.model θ) D (S.oracle θ) ≤ ENNReal.ofReal ((K * δn n) ^ 2) ∧
      bernsteinFunSq S.P₀ (fun x => η * Real.log (D x / S.oracle θ x))
        ≤ ENNReal.ofReal (C' * (K * δn n) ^ 2) ∧
      bernsteinFunSq (S.model θ)
          (fun x => η * Real.log ((1 - D x) / (1 - S.oracle θ x)))
        ≤ ENNReal.ofReal (C' * (K * δn n) ^ 2) := by
    intro D hD
    obtain ⟨b₁, b₂⟩ := hB D hD
    have hdd : discDistSq (S.P₀ + S.model θ) D (S.oracle θ) ≤ ENNReal.ofReal ((K * δn n) ^ 2) :=
      hD.2
    have hdd' := hdd
    rw [discDistSq] at hdd'
    have hC'e : ENNReal.ofReal (C' * (K * δn n) ^ 2) = C' * ENNReal.ofReal ((K * δn n) ^ 2) := by
      rw [ENNReal.ofReal_mul C'.coe_nonneg, ENNReal.ofReal_coe_nnreal]
    refine ⟨h𝒟 n D hD.1, hdd, ?_, ?_⟩
    · rw [hC'e]
      exact b₁.trans (by gcongr; exact le_self_add.trans hdd')
    · rw [hC'e]
      exact b₂.trans (by gcongr; exact le_add_self.trans hdd')
  -- On `𝒟_{θ,Kδ_n}` the population part `P₀ log(D/D_θ) + P_θ log((1 − D)/(1 − D_θ))` is `≤ 0`;
  -- integrability comes from the finite Bernstein bounds.
  have hpop : ∀ D ∈ 𝒞, ∫ x, Real.log (D x / Dθ x) ∂S.P₀ +
      ∫ x, Real.log ((1 - D x) / (1 - Dθ x)) ∂S.model θ ≤ 0 := by
    intro D hD
    obtain ⟨hDd, -, hb₁, hb₂⟩ := h𝒞 D hD
    rw [integral_congr_ae (g := fun x => Real.log (D x / S.oracle θ x))
        (hae₀.mono fun x hx => by simp only [hx]),
      integral_congr_ae (g := fun x => Real.log ((1 - D x) / (1 - S.oracle θ x)))
        (hae₁.mono fun x hx => by simp only [hx])]
    exact integral_logRatio_add_le hDd
      (integrable_of_bernsteinFunSq_ne_top (f := fun x => Real.log (D x / S.oracle θ x)) hη
        (hDd.1.div measurable_oracleDisc).log (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hb₁))
      (integrable_of_bernsteinFunSq_ne_top
        (f := fun x => Real.log ((1 - D x) / (1 - S.oracle θ x))) hη
        ((measurable_const.sub hDd.1).div (measurable_const.sub measurable_oracleDisc)).log
        (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hb₂))
  -- Assumption S.1: the outer expectation of the supremum is `O(δ_n² √n)`.
  have hJle : Jbar n (K * δn n) ≤ c₁ * (δn n ^ 2 * Real.sqrt n) := by
    calc Jbar n (K * δn n) ≤ K ^ α * Jbar n (δn n) := le_rpow_mul_of_ratio hJr hK1 hδ
      _ ≤ K ^ α * (max C₀ 0 * (δn n ^ 2 * Real.sqrt n)) := by
          gcongr
          calc Jbar n (δn n) ≤ C₀ * δn n ^ 2 * Real.sqrt n := hJδ'
            _ ≤ max C₀ 0 * (δn n ^ 2 * Real.sqrt n) := by
                rw [← mul_assoc]
                gcongr
                exact le_max_left _ _
      _ = c₁ * (δn n ^ 2 * Real.sqrt n) := by rw [hc₁]; ring
  obtain ⟨hJ0, hJK⟩ := hJn (K * δn n) (by positivity)
  have hE := (S.outerLIntegral_sup_logRatio_le θ hDθm hDθ hDθae (𝒞 := 𝒞) (δ := K * δn n)
    (B := C') (C := C) (by positivity) hη hη1 C'.coe_nonneg h𝒞 hn hmn).trans
    (ofReal_mul_bound_le (by positivity) hJ0 hJK hJle (by positivity) hK0 hδ hs
      (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt hnm') (by positivity) hnm')
  obtain ⟨T, hTE, hTpt⟩ : ∃ T : Ω → ℝ≥0∞,
      outerLIntegral S.μ T ≤ ENNReal.ofReal (c₂ * (δn n ^ 2 * Real.sqrt n)) ∧
      ∀ ω, Dhat n ω ∈ 𝒞 → ENNReal.ofReal (Real.sqrt n *
        (S.sampleCrit n θ (Dhat n ω) ω - S.sampleCrit n θ Dθ ω)) ≤ T ω := by
    refine ⟨_, hE, fun ω hω => ?_⟩
    refine le_iSup₂_of_le (Dhat n ω) hω (ENNReal.ofReal_le_ofReal ?_)
    refine mul_le_mul_of_nonneg_left ?_ hs.le
    have e₁ := S.sampleCrit_sub_le_logRatio n θ hDθ (h𝒟 n _ (hDhat n ω)) ω
    have e₂ := hpop _ hω
    refine le_trans ?_ (le_abs_self _)
    linarith
  -- The event `|𝕄_θ(D̂) − 𝕄_θ(D_θ)| > L δ_n²` splits into three.
  have hsub : {ω | L < |(|S.sampleCrit n θ (Dhat n ω) ω - S.sampleCrit n θ Dθ ω| /
        δn n ^ 2)|} ⊆
      ({ω | K₁ < |Real.sqrt (discDistSq (S.P₀ + S.model θ) (Dhat n ω) (S.oracle θ)).toReal /
          δn n|} ∪
        {ω | K₂ < |max 0 ((S.sampleCrit n θ Dθ ω - S.sampleCrit n θ (Dhat n ω) ω) /
          δn n ^ 2)|}) ∪
      {ω | ENNReal.ofReal (L * (δn n ^ 2 * Real.sqrt n)) < T ω} := by
    intro ω hω
    have hω' : L < |(|S.sampleCrit n θ (Dhat n ω) ω - S.sampleCrit n θ Dθ ω| / δn n ^ 2)| :=
      hω
    rw [abs_of_nonneg (div_nonneg (abs_nonneg _) hδ2.le), lt_div_iff₀ hδ2] at hω'
    rcases le_or_gt 0 (S.sampleCrit n θ (Dhat n ω) ω - S.sampleCrit n θ Dθ ω) with hΔ | hΔ
    · rw [abs_of_nonneg hΔ] at hω'
      by_cases hin : Dhat n ω ∈ 𝒞
      · right
        refine lt_of_lt_of_le ?_ (hTpt ω hin)
        have hLδ : 0 < L * δn n ^ 2 := mul_pos hL0 hδ2
        rw [ENNReal.ofReal_lt_ofReal_iff (mul_pos hs (by linarith))]
        have := mul_lt_mul_of_pos_left hω' hs
        linarith
      · left; left
        by_contra hcon
        apply hin
        have hcon' : |Real.sqrt (discDistSq (S.P₀ + S.model θ) (Dhat n ω)
            (S.oracle θ)).toReal / δn n| ≤ K₁ := not_lt.1 hcon
        have hDd := h𝒟 n _ (hDhat n ω)
        have hne : discDistSq (S.P₀ + S.model θ) (Dhat n ω) (S.oracle θ) ≠ ⊤ := by
          rw [← discDistSq_congr_ae hDθae]
          exact discDistSq_ne_top (fun x => ⟨(hDd.2 x).1.le, (hDd.2 x).2.le⟩) hDθ
        have hsq : Real.sqrt (discDistSq (S.P₀ + S.model θ) (Dhat n ω) (S.oracle θ)).toReal ≤
            K * δn n := by
          rw [← div_le_iff₀ hδ]
          exact (le_abs_self _).trans (hcon'.trans (le_max_left _ _))
        refine ⟨hDhat n ω, ?_⟩
        rw [← ENNReal.ofReal_toReal hne]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← Real.sq_sqrt ENNReal.toReal_nonneg]
        exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hsq 2
    · rw [abs_of_neg hΔ] at hω'
      left; right
      have hlt : L < (S.sampleCrit n θ Dθ ω - S.sampleCrit n θ (Dhat n ω) ω) / δn n ^ 2 := by
        rw [lt_div_iff₀ hδ2]
        linarith
      exact (hLK₂.trans_lt hlt).trans_le ((le_max_right _ _).trans (le_abs_self _))
  have h₃ : S.μ {ω | ENNReal.ofReal (L * (δn n ^ 2 * Real.sqrt n)) < T ω} ≤
      ENNReal.ofReal (ε / 3) := by
    calc _ ≤ outerLIntegral S.μ T / ENNReal.ofReal (L * (δn n ^ 2 * Real.sqrt n)) :=
          measure_lt_le_outerLIntegral_div _ _ (ENNReal.ofReal_pos.2 (mul_pos hL0 hw)).ne'
            ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (c₂ * (δn n ^ 2 * Real.sqrt n)) /
            ENNReal.ofReal (L * (δn n ^ 2 * Real.sqrt n)) := by gcongr
      _ = ENNReal.ofReal (c₂ * (δn n ^ 2 * Real.sqrt n) / (L * (δn n ^ 2 * Real.sqrt n))) :=
          (ENNReal.ofReal_div_of_pos (by positivity)).symm
      _ ≤ ENNReal.ofReal (ε / 3) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [mul_div_mul_right _ _ hw.ne', div_le_iff₀ hL0]
          have := (div_le_iff₀ hε).1 hLc
          linarith
  calc _ ≤ S.μ (({ω | K₁ < |Real.sqrt (discDistSq (S.P₀ + S.model θ) (Dhat n ω)
          (S.oracle θ)).toReal / δn n|} ∪
        {ω | K₂ < |max 0 ((S.sampleCrit n θ Dθ ω - S.sampleCrit n θ (Dhat n ω) ω) /
          δn n ^ 2)|}) ∪
      {ω | ENNReal.ofReal (L * (δn n ^ 2 * Real.sqrt n)) < T ω}) := measure_mono hsub
    _ ≤ ENNReal.ofReal (ε / 3) + ENNReal.ofReal (ε / 3) + ENNReal.ofReal (ε / 3) :=
        (measure_union_le _ _).trans
          (add_le_add ((measure_union_le _ _).trans (add_le_add h₁ h₂)) h₃)
    _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add hε3.le hε3.le, ← ENNReal.ofReal_add (by positivity) hε3.le]
        ring_nf

end Setting

end Adversarial
