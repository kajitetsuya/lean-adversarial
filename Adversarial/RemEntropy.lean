/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/

import Adversarial.ParamBracketing
import EmpiricalProcess.Bracketing.Maximal
import EmpiricalProcess.Donsker.UniformEmpirical
import EmpiricalProcess.Statistics.LocalLinearError
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Normed.Lp.MeasurableSpace

/-!
# The entropy condition for the rescaled remainders

A class `{f h : h ∈ K}` with `K` in the ball of radius `R` of `ℝᵏ`, `|f h| ≤ R G`, and
`|f h − f h'| ≤ ‖h − h'‖ G`, where the envelope `G` has exponential moments of every order, has
at most `(⌈a/η²⌉₊ + 1)^k` Bernstein brackets of size `η`
(`exists_bracketingNumber_le_of_lipschitz_envelope`). The constant `a` depends only on `P`, `R`, and
`G`; `bracketingNumber_le_of_lipschitz_envelope` gives it as
`a = 32 k R² ∫ G² e^{4√k R G} dP`. Such a `G` also bounds the Bernstein "norm" of every function
below `R G` (`exists_bernsteinFun_le_of_abs_le`). The file also contains:

* `remFun`: the rescaled first-order remainder `√n (g_{θ₀ + h/√n} − g_{θ₀}) − h'ġ`.
* `RemEntropy`: the entropy condition on the remainder classes `{f n h : h ∈ K}`.
* `tendsto_outerLIntegral_empProcSup_of_remEntropy`: by E4, `RemEntropy` makes the outer expectation
  of `sup_{h ∈ K} |𝔾_{m n} (f n h)|` tend to `0`.
* `remFun_eq_localLinearError`: `remFun` is the library's local linear error at scale `(√n)⁻¹`.
* `tendsto_outerLIntegral_empProcSup_remFun_of_lipschitz`: the primitive condition (a.e.
  differentiability at `θ₀`, a square-integrable Lipschitz envelope `M` near `θ₀`, both almost
  everywhere) makes `sup_{h ∈ K} |𝔾_{m n} (remFun n h)|` tend to `0` in outer mean.
-/

universe u v

namespace Adversarial

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology InnerProductSpace
open EmpiricalProcess (outerLIntegral bracketingNumber bernsteinKernel bernsteinFunSq bernsteinFun
    BernsteinAdmissible bernsteinBracketSize bBracketingIntegral empProcSup
    norm_le_sqrt_card_mul_of_abs_le)

variable {k : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin k)

/-! ### The Bernstein kernel and the size of `w G` -/

/-- `e^s − 1 − s ≤ s² e^s` for `s ≥ 0`, from `e^s − 1 ≤ s e^s`. -/
private theorem exp_sub_one_sub_le {s : ℝ} (hs : 0 ≤ s) :
    Real.exp s - 1 - s ≤ s ^ 2 * Real.exp s := by
  have h1 := Real.add_one_le_exp (-s)
  have h2 : Real.exp s * Real.exp (-s) = 1 := by rw [← Real.exp_add]; simp
  have he := Real.exp_pos s
  have h3 : Real.exp s - 1 ≤ s * Real.exp s := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h3 hs]

/-- `2(e^{|y|} − 1 − |y|) ≤ 2y² e^{|y|}`. -/
private theorem bernsteinKernel_one_le_sq (y : ℝ) :
    bernsteinKernel 1 y ≤ 2 * y ^ 2 * Real.exp |y| := by
  have := exp_sub_one_sub_le (abs_nonneg y)
  rw [sq_abs] at this
  simp only [bernsteinKernel, one_mul]
  linarith

/-- `2(e^{|y|} − 1 − |y|) ≤ 2e^{|y|}`. -/
private theorem bernsteinKernel_one_le_exp (y : ℝ) :
    bernsteinKernel 1 y ≤ 2 * Real.exp |y| := by
  have := abs_nonneg y
  simp only [bernsteinKernel, one_mul]
  linarith

/-- `G² e^{WG}` is integrable, since `G² ≤ 2e^G`. -/
theorem integrable_sq_mul_exp {α : Type*} [MeasurableSpace α] {P : Measure α}
    {G : α → ℝ} (hGm : Measurable G) (hG : ∀ x, 0 ≤ G x)
    (hGexp : ∀ c : ℝ, Integrable (fun x => Real.exp (c * G x)) P) (W : ℝ) :
    Integrable (fun x => G x ^ 2 * Real.exp (W * G x)) P := by
  refine ((hGexp (W + 1)).const_mul 2).mono'
    ((hGm.pow_const 2).mul
      (Real.measurable_exp.comp (measurable_const.mul hGm))).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  have h1 : G x ^ 2 ≤ 2 * Real.exp (G x) := by
    have := Real.quadratic_le_exp_of_nonneg (hG x)
    linarith [hG x]
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc G x ^ 2 * Real.exp (W * G x) ≤ 2 * Real.exp (G x) * Real.exp (W * G x) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = 2 * Real.exp ((W + 1) * G x) := by rw [mul_assoc, ← Real.exp_add]; ring_nf

/-- The size lemma: for `|l| ≤ wG` and `w ≤ W`, `‖l‖²_{P,B} ≤ w² B²` with
`B² = 2∫ G² e^{WG} dP`. -/
private theorem bernsteinFunSq_le_of_abs_le {α : Type*} [MeasurableSpace α] {P : Measure α}
    {G : α → ℝ} (hGm : Measurable G) (hG : ∀ x, 0 ≤ G x)
    (hGexp : ∀ c : ℝ, Integrable (fun x => Real.exp (c * G x)) P) {w W : ℝ} (hwW : w ≤ W)
    {l : α → ℝ} (hl : ∀ x, |l x| ≤ w * G x) :
    bernsteinFunSq P l ≤
      ENNReal.ofReal (w ^ 2 * (2 * ∫ x, G x ^ 2 * Real.exp (W * G x) ∂P)) := by
  have hi : Integrable (fun x => w ^ 2 * (2 * (G x ^ 2 * Real.exp (W * G x)))) P :=
    ((integrable_sq_mul_exp hGm hG hGexp W).const_mul 2).const_mul _
  rw [← integral_const_mul, ← integral_const_mul,
    ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun x => by positivity)]
  refine lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_
  have hsq : l x ^ 2 ≤ w ^ 2 * G x ^ 2 := by
    rw [← sq_abs, ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hl x) 2
  have hexp : Real.exp |l x| ≤ Real.exp (W * G x) :=
    Real.exp_le_exp.2 ((hl x).trans (mul_le_mul_of_nonneg_right hwW (hG x)))
  calc bernsteinKernel 1 (l x) ≤ 2 * l x ^ 2 * Real.exp |l x| :=
        bernsteinKernel_one_le_sq _
    _ ≤ 2 * (w ^ 2 * G x ^ 2) * Real.exp (W * G x) := by gcongr
    _ = w ^ 2 * (2 * (G x ^ 2 * Real.exp (W * G x))) := by ring

/-- A function bounded by `cG` has finite Bernstein "norm", since
`bernsteinKernel 1 l ≤ 2e^{|l|}`. -/
private theorem bernsteinFun_lt_top {α : Type*} [MeasurableSpace α] {P : Measure α}
    {G : α → ℝ} (hGexp : ∀ c : ℝ, Integrable (fun x => Real.exp (c * G x)) P) {l : α → ℝ}
    {c : ℝ} (hl : ∀ x, |l x| ≤ c * G x) : bernsteinFun P l < ∞ := by
  have hsq : bernsteinFunSq P l < ∞ := by
    refine lt_of_le_of_lt (lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_)
      ((hGexp c).const_mul 2).lintegral_lt_top
    calc bernsteinKernel 1 (l x) ≤ 2 * Real.exp |l x| := bernsteinKernel_one_le_exp _
      _ ≤ 2 * Real.exp (c * G x) := by gcongr; exact hl x
  exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hsq.ne

/-- A function bounded by `R G` has Bernstein "norm" at most a constant that depends only on
`P`, `R`, and `G` (namely `B` with `B² = 2R² ∫ G² e^{RG} dP`). -/
theorem exists_bernsteinFun_le_of_abs_le {α : Type*} [MeasurableSpace α] (P : Measure α)
    {G : α → ℝ} (hGm : Measurable G) (hG : ∀ x, 0 ≤ G x)
    (hGexp : ∀ c : ℝ, Integrable (fun x => Real.exp (c * G x)) P) (R : ℝ) :
    ∃ B : ℝ, ∀ f : α → ℝ, (∀ x, |f x| ≤ R * G x) →
      bernsteinFun P f ≤ ENNReal.ofReal B := by
  -- the size lemma with `w = W = R`
  set X := R ^ 2 * (2 * ∫ x, G x ^ 2 * Real.exp (R * G x) ∂P)
  have hX : 0 ≤ X := mul_nonneg (sq_nonneg R) (mul_nonneg zero_le_two
    (integral_nonneg fun x => by have := hG x; positivity))
  refine ⟨Real.sqrt X, fun f hf => ?_⟩
  calc bernsteinFun P f ≤ ENNReal.ofReal X ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow (bernsteinFunSq_le_of_abs_le hGm hG hGexp le_rfl hf)
          (by norm_num)
    _ = ENNReal.ofReal (Real.sqrt X) := by
        rw [ENNReal.ofReal_rpow_of_nonneg hX (by norm_num), ← Real.sqrt_eq_rpow]

/-! ### The grid -/

/-- `h` lies in the cell `κ` of the sup-norm grid of `[−R, R]^k` with half-width `r`. -/
private def InCell {N : ℕ} (R r : ℝ) (κ : Fin k → Fin N) (h : E) : Prop :=
  ∀ i, |h i - (-R + (2 * (κ i : ℝ) + 1) * r)| ≤ r

/-- Two points of one cell are within `2√k r` of each other. -/
private theorem norm_sub_le_of_inCell {N : ℕ} {R r : ℝ} (hr : 0 ≤ r) {κ : Fin k → Fin N}
    {h h' : E} (hh : InCell R r κ h) (hh' : InCell R r κ h') :
    ‖h - h'‖ ≤ 2 * Real.sqrt k * r := by
  refine (norm_le_sqrt_card_mul_of_abs_le (by positivity : 0 ≤ 2 * r) fun i => ?_).trans
    (le_of_eq (by ring))
  rw [PiLp.sub_apply]
  have h1 := abs_sub_le (h i) (-R + (2 * (κ i : ℝ) + 1) * r) (h' i)
  rw [abs_sub_comm (-R + _)] at h1
  linarith [hh i, hh' i]

/-! ### The bracketing bound -/

/-- The bracketing bound of `exists_bracketingNumber_le_of_lipschitz_envelope` with its constant
written out: `a = W² B²` with `W = 4√k R` and `B² = 2∫ G² e^{WG} dP`, that is
`a = 32 k R² ∫ G² e^{4√k R G} dP`. -/
theorem bracketingNumber_le_of_lipschitz_envelope {α : Type*} [MeasurableSpace α]
    (P : Measure α) {K : Set E} {R : ℝ} (hR : 0 ≤ R) (hK : K ⊆ Metric.closedBall 0 R)
    {G : α → ℝ} (hGm : Measurable G) (hG : ∀ x, 0 ≤ G x)
    (hGexp : ∀ c : ℝ, Integrable (fun x => Real.exp (c * G x)) P) (f : E → α → ℝ)
    (hfm : ∀ h, Measurable (f h)) (hbd : ∀ h ∈ K, ∀ x, |f h x| ≤ R * G x)
    (hlip : ∀ h ∈ K, ∀ h' ∈ K, ∀ x, |f h x - f h' x| ≤ ‖h - h'‖ * G x) (η : ℝ) (hη : 0 < η) :
    bracketingNumber (BernsteinAdmissible P)
        (bernsteinBracketSize P) (ENNReal.ofReal η) (f '' K) ≤
      ((⌈32 * k * R ^ 2 * (∫ x, G x ^ 2 * Real.exp (4 * Real.sqrt k * R * G x) ∂P) /
        η ^ 2⌉₊ + 1) ^ k : ℕ) := by
  classical
  set W := 4 * Real.sqrt k * R with hW
  set B2 := 2 * ∫ x, G x ^ 2 * Real.exp (W * G x) ∂P with hB2
  have hB0 : 0 ≤ B2 :=
    mul_nonneg zero_le_two (integral_nonneg fun x => by have := hG x; positivity)
  have ha : 32 * k * R ^ 2 * (∫ x, G x ^ 2 * Real.exp (W * G x) ∂P) = W ^ 2 * B2 := by
    rw [hB2, hW, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    ring
  rw [ha]
  set N := ⌈W ^ 2 * B2 / η ^ 2⌉₊ + 1 with hN
  have hNpos : 0 < N := Nat.succ_pos _
  have hNr : (0 : ℝ) < N := Nat.cast_pos.2 hNpos
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hNpos
  set r := R / N with hr
  have hr0 : 0 ≤ r := div_nonneg hR hNr.le
  have hCr : R = N * r := by rw [hr]; field_simp
  have hrR : r ≤ R := div_le_self hR hN1
  set w := 2 * Real.sqrt k * r with hw
  have hw0 : 0 ≤ w := by positivity
  -- the size `‖2wG‖_{P,B} < η`
  have hsize : bernsteinFun P (fun x => 2 * w * G x) < ENNReal.ofReal η := by
    have h2w : 2 * w ≤ W := by
      rw [hw, hW]
      nlinarith [Real.sqrt_nonneg (k : ℝ)]
    have hsq := bernsteinFunSq_le_of_abs_le hGm hG hGexp (l := fun x => 2 * w * G x) h2w
      fun x => (abs_of_nonneg (by have := hG x; positivity)).le
    have hlt : (2 * w) ^ 2 * B2 < η ^ 2 := by
      have hX := Nat.le_ceil (W ^ 2 * B2 / η ^ 2)
      have hX' : W ^ 2 * B2 / η ^ 2 < N := by rw [hN]; push_cast; linarith
      rw [div_lt_iff₀ (by positivity)] at hX'
      have hNη : (N : ℝ) * η ^ 2 ≤ N ^ 2 * η ^ 2 := by
        nlinarith [mul_nonneg (mul_nonneg hNr.le (sub_nonneg.2 hN1)) (sq_nonneg η)]
      rw [show (2 * w) ^ 2 * B2 = W ^ 2 * B2 / N ^ 2 by rw [hw, hW, hr]; field_simp; ring,
        div_lt_iff₀ (by positivity)]
      linarith
    calc bernsteinFun P (fun x => 2 * w * G x)
        ≤ ENNReal.ofReal ((2 * w) ^ 2 * B2) ^ (1 / 2 : ℝ) :=
          ENNReal.rpow_le_rpow hsq (by norm_num)
      _ < ENNReal.ofReal (η ^ 2) ^ (1 / 2 : ℝ) :=
          ENNReal.rpow_lt_rpow ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 hlt)
            (by norm_num)
      _ = ENNReal.ofReal η := by
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.sqrt_eq_rpow,
            Real.sqrt_sq hη.le]
  -- the grid cells, indexed by `Fin k → Fin N`; a cell meeting `K` gets the bracket
  -- `[f c − wG, f c + wG]` around a centre `c ∈ K`, an empty cell the junk bracket `(0, 0)`
  have hcard : Fintype.card (Fin k → Fin N) = N ^ k := by simp
  let e : (Fin k → Fin N) ≃ Fin (N ^ k) := Fintype.equivFinOfCardEq hcard
  let b : Fin (N ^ k) → (α → ℝ) × (α → ℝ) := fun i =>
    if hc : ∃ h ∈ K, InCell R r (e.symm i) h then
      (fun x => f hc.choose x - w * G x, fun x => f hc.choose x + w * G x)
    else (fun _ => 0, fun _ => 0)
  refine iInf₂_le (N ^ k) ⟨b, fun i => ?_, ?_⟩
  · by_cases hc : ∃ h ∈ K, InCell R r (e.symm i) h
    · have hcK := hc.choose_spec.1
      have hbd' : ∀ x, |f hc.choose x| ≤ R * G x := hbd _ hcK
      simp only [b, hc, ↓reduceDIte]
      refine ⟨⟨(hfm _).sub (measurable_const.mul hGm), (hfm _).add (measurable_const.mul hGm),
        bernsteinFun_lt_top hGexp (c := R + w) fun x => ?_,
        bernsteinFun_lt_top hGexp (c := R + w) fun x => ?_⟩, fun x => ?_, ?_⟩
      · have := hbd' x
        have := mul_nonneg hw0 (hG x)
        rw [abs_le] at *
        constructor <;> nlinarith
      · have := hbd' x
        have := mul_nonneg hw0 (hG x)
        rw [abs_le] at *
        constructor <;> nlinarith
      · linarith [mul_nonneg hw0 (hG x)]
      · have hfun : ((fun x => f hc.choose x + w * G x) - fun x => f hc.choose x - w * G x) =
            fun x => 2 * w * G x := by
          funext x
          simp only [Pi.sub_apply]
          ring
        rw [bernsteinBracketSize, hfun]
        exact hsize
    · simp only [b, hc, ↓reduceDIte]
      have h0 : bernsteinFun P (fun _ : α => (0 : ℝ)) = 0 := by
        have hsq : bernsteinFunSq P (fun _ : α => (0 : ℝ)) = 0 := by
          simp [bernsteinFunSq, bernsteinKernel]
        rw [bernsteinFun, hsq, ENNReal.zero_rpow_of_pos (by norm_num)]
      refine ⟨⟨measurable_const, measurable_const, by rw [h0]; exact ENNReal.zero_lt_top,
        by rw [h0]; exact ENNReal.zero_lt_top⟩, le_rfl, ?_⟩
      rw [bernsteinBracketSize, sub_self]
      exact h0.trans_lt (ENNReal.ofReal_pos.2 hη)
  · rintro _ ⟨h, hh, rfl⟩
    have hcoord : ∀ i, |h i| ≤ R := fun i =>
      (Real.norm_eq_abs (h i) ▸ PiLp.norm_apply_le h i).trans
        (mem_closedBall_zero_iff.1 (hK hh))
    choose κ hκ using fun i => exists_abs_sub_center_le hNpos hr0 hCr (hcoord i)
    have hhc : InCell R r (e.symm (e κ)) h := by rw [Equiv.symm_apply_apply]; exact hκ
    have hc : ∃ h' ∈ K, InCell R r (e.symm (e κ)) h' := ⟨h, hh, hhc⟩
    obtain ⟨hcK, hcc⟩ := hc.choose_spec
    refine ⟨e κ, fun x => ?_, fun x => ?_⟩ <;>
    · have hl := (hlip h hh _ hcK x).trans
        (mul_le_mul_of_nonneg_right (norm_sub_le_of_inCell hr0 hhc hcc) (hG x))
      rw [abs_le] at hl
      simp only [b, hc, ↓reduceDIte]
      linarith

/-- A class Lipschitz in a parameter from a bounded set of `ℝᵏ`, with an envelope `G` that has
exponential moments of every order, has at most `(⌈a/η²⌉₊ + 1)^k` Bernstein brackets of size
`η`. The class is bounded by `|f h| ≤ R G` and Lipschitz with constant `G`. The constant `a`
depends only on `P`, `R`, and `G`, not on the class, so one constant serves a sequence of classes;
`bracketingNumber_le_of_lipschitz_envelope` gives it. -/
theorem exists_bracketingNumber_le_of_lipschitz_envelope {α : Type*} [MeasurableSpace α]
    (P : Measure α) {K : Set E} {R : ℝ} (hR : 0 ≤ R) (hK : K ⊆ Metric.closedBall 0 R)
    {G : α → ℝ} (hGm : Measurable G) (hG : ∀ x, 0 ≤ G x)
    (hGexp : ∀ c : ℝ, Integrable (fun x => Real.exp (c * G x)) P) :
    ∃ a : ℝ, 0 ≤ a ∧ ∀ f : E → α → ℝ, (∀ h, Measurable (f h)) →
      (∀ h ∈ K, ∀ x, |f h x| ≤ R * G x) →
      (∀ h ∈ K, ∀ h' ∈ K, ∀ x, |f h x - f h' x| ≤ ‖h - h'‖ * G x) →
      ∀ η : ℝ, 0 < η →
        bracketingNumber (BernsteinAdmissible P)
            (bernsteinBracketSize P) (ENNReal.ofReal η) (f '' K) ≤
          ((⌈a / η ^ 2⌉₊ + 1) ^ k : ℕ) := by
  have hI : 0 ≤ ∫ x, G x ^ 2 * Real.exp (4 * Real.sqrt k * R * G x) ∂P :=
    integral_nonneg fun x => by have := hG x; positivity
  exact ⟨_, by positivity,
    bracketingNumber_le_of_lipschitz_envelope P hR hK hGm hG hGexp⟩

/-! ### The remainder classes and the entropy condition -/

/-- The rescaled first-order remainder `√n (g_{θ₀ + h/√n} − g_{θ₀}) − h'ġ`. -/
noncomputable def remFun {α : Type*} (g : E → α → ℝ) (ġ : α → E) (θ₀ : E) (n : ℕ) (h : E)
    (x : α) : ℝ :=
  Real.sqrt n * (g (θ₀ + (Real.sqrt n)⁻¹ • h) x - g θ₀ x) - ⟪h, ġ x⟫_ℝ

/-- **The entropy condition** for the remainder classes `{f n h : h ∈ K}`
(item 18 of `docs/Deviations.md`): for every compact `K`, the
Bernstein "norm" of `f n h` tends to `0` uniformly over `h ∈ K`, and for all large `n` the
bracketing integral of `{f n h : h ∈ K}` is at most one modulus `φ(δ)` with `φ(δ) → 0` as
`δ → 0⁺`. -/
def RemEntropy {α : Type*} [MeasurableSpace α] (P : Measure α) (f : ℕ → E → α → ℝ) : Prop :=
  ∀ K : Set E, IsCompact K →
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ h ∈ K,
      bernsteinFun P (f n h) ≤ ENNReal.ofReal ε) ∧
    ∃ φ : ℝ → ℝ, Tendsto φ (𝓝[>] 0) (𝓝 0) ∧ ∀ᶠ n in atTop, ∀ δ : ℝ, 0 < δ →
      bBracketingIntegral P δ (f n '' K) ≤ ENNReal.ofReal (φ δ)

/-! ### E4 and the entropy condition -/

/-- E4's bound with `J ≤ a`: `80 J (1 + J/(δ²s)) ≤ 80 a + 80 a²/(δ²s)`. -/
private theorem maximal_bound_le_of_le {J : ℝ≥0∞} {a δ s : ℝ} (ha : 0 ≤ a) (hδ : 0 < δ)
    (hs : 0 < s) (hJ : J ≤ ENNReal.ofReal a) :
    ((80 : ℝ≥0) : ℝ≥0∞) * J * (1 + J / ENNReal.ofReal (δ ^ 2 * s)) ≤
      ENNReal.ofReal (80 * a + 80 * a ^ 2 / (δ ^ 2 * s)) := by
  calc ((80 : ℝ≥0) : ℝ≥0∞) * J * (1 + J / ENNReal.ofReal (δ ^ 2 * s))
      ≤ ((80 : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal a *
          (1 + ENNReal.ofReal a / ENNReal.ofReal (δ ^ 2 * s)) := by
        gcongr
    _ = ENNReal.ofReal (80 * a * (1 + a / (δ ^ 2 * s))) := by
        simp (disch := positivity) only [ENNReal.ofReal_add, ENNReal.ofReal_mul,
          ENNReal.ofReal_div_of_pos, ENNReal.ofReal_one, ENNReal.ofReal_ofNat, ENNReal.coe_ofNat]
    _ = ENNReal.ofReal (80 * a + 80 * a ^ 2 / (δ ^ 2 * s)) := by
        congr 1
        field_simp

/-- E4 turns `RemEntropy` into `E* sup_{h ∈ K} |𝔾_{m n} (f n h)| → 0`, for any sample sizes
`m n → ∞`. -/
theorem tendsto_outerLIntegral_empProcSup_of_remEntropy
    {Ω : Type u} [MeasurableSpace Ω] {Pr : Measure Ω} [IsProbabilityMeasure Pr]
    {α : Type v} [MeasurableSpace α] {P : Measure α} [IsProbabilityMeasure P]
    {X : ℕ → Ω → α} (hXm : ∀ i, Measurable (X i)) (hXi : ProbabilityTheory.iIndepFun X Pr)
    (hXl : ∀ i, Pr.map (X i) = P) {f : ℕ → E → α → ℝ} (hfm : ∀ n h, Measurable (f n h))
    (hent : RemEntropy P f) {K : Set E} (hK : IsCompact K) {m : ℕ → ℕ}
    (hm : Tendsto m atTop atTop) :
    Tendsto (fun n => outerLIntegral Pr fun ω =>
      empProcSup P (f n '' K) fun i : Fin (m n) => X i ω) atTop (𝓝 0) := by
  obtain ⟨hB, φ, hφ, hJev⟩ := hent K hK
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  -- a real `t` with `0 < t` and `ofReal t < ε`
  obtain ⟨t, -, htpos, htε⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε
  have ht : 0 < t := ENNReal.ofReal_pos.1 htpos
  -- a radius `δ₀ > 0` with `80 |φ δ₀| < t/2`
  obtain ⟨δ₀, hφδ, hδ₀⟩ := ((hφ.eventually (Metric.ball_mem_nhds 0
    (by positivity : (0 : ℝ) < t / 160))).and self_mem_nhdsWithin).exists
  have hδ₀ : 0 < δ₀ := hδ₀
  set a := |φ δ₀|
  have ha : 0 ≤ a := abs_nonneg _
  have h80 : 80 * a < t / 2 := by
    have : |φ δ₀| < t / 160 := by
      simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hφδ
    linarith
  have hsqrt : Tendsto (fun n => Real.sqrt (m n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hm)
  filter_upwards [hm.eventually_gt_atTop 0, hB δ₀ hδ₀, hJev,
    hsqrt.eventually_ge_atTop (160 * a ^ 2 / (δ₀ ^ 2 * t))] with n hmn hBn hJn hsn
  have hs : 0 < Real.sqrt (m n : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 hmn)
  have hBall : ∀ g ∈ f n '' K,
      Measurable g ∧ bernsteinFun P g ≤ ENNReal.ofReal δ₀ := by
    rintro _ ⟨h, hh, rfl⟩
    exact ⟨hfm n h, hBn h hh⟩
  have hJ : bBracketingIntegral P δ₀ (f n '' K) ≤ ENNReal.ofReal a :=
    (hJn δ₀ hδ₀).trans (ENNReal.ofReal_le_ofReal (le_abs_self _))
  refine (EmpiricalProcess.outerLIntegral_sample_empProcSup_le hXm hXi hXl (f n '' K) hmn hδ₀
    hBall).trans
    ((maximal_bound_le_of_le ha hδ₀ hs hJ).trans (le_trans (ENNReal.ofReal_le_ofReal ?_) htε.le))
  -- `80 a + 80 a²/(δ₀² √(m n)) ≤ t`, since `√(m n) ≥ 160 a²/(δ₀² t)`
  have hq : 80 * a ^ 2 / (δ₀ ^ 2 * Real.sqrt (m n : ℝ)) ≤ t / 2 := by
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity)] at hsn
    nlinarith
  linarith

/-! ### The primitive condition -/

/-- `remFun` is the library's local linear error at scale `(√n)⁻¹`, for every `n`. -/
theorem remFun_eq_localLinearError {α : Type*} (g : E → α → ℝ) (ġ : α → E) (θ₀ : E) (n : ℕ) :
    remFun g ġ θ₀ n =
      EmpiricalProcess.localLinearError g (fun x => innerSL ℝ (ġ x)) θ₀ (Real.sqrt n)⁻¹ := by
  funext h x
  rw [remFun, EmpiricalProcess.localLinearError, div_inv_eq_mul, innerSL_apply_apply,
    real_inner_comm h (ġ x)]
  ring

/-- **The primitive condition** (item 19 of `docs/Deviations.md`): differentiability at `θ₀`
almost everywhere and a square-integrable Lipschitz envelope near `θ₀`, holding almost
everywhere, make `E* sup_{h ∈ K} |𝔾_{m n} (remFun n h)|` tend to `0` for every bounded `K` and
any sample sizes `m n → ∞`. -/
theorem tendsto_outerLIntegral_empProcSup_remFun_of_lipschitz
    {Ω : Type u} [MeasurableSpace Ω] {Pr : Measure Ω} [IsProbabilityMeasure Pr]
    {α : Type v} [MeasurableSpace α] {P : Measure α} [IsProbabilityMeasure P]
    {X : ℕ → Ω → α} (hXm : ∀ i, Measurable (X i)) (hXi : ProbabilityTheory.iIndepFun X Pr)
    (hXl : ∀ i, Pr.map (X i) = P)
    {g : E → α → ℝ} {ġ : α → E} {θ₀ : E} (hgm : ∀ θ, Measurable (g θ)) (hġm : Measurable ġ)
    {ρ : ℝ} (hρ : 0 < ρ) {M : α → ℝ} (hMm : Measurable M) (hM2 : MemLp M 2 P)
    (hlip : ∀ᵐ x ∂P, ∀ θ ∈ Metric.ball θ₀ ρ, ∀ θ' ∈ Metric.ball θ₀ ρ,
      |g θ x - g θ' x| ≤ M x * ‖θ - θ'‖)
    (hdiff : ∀ᵐ x ∂P, HasGradientAt (fun θ => g θ x) (ġ x) θ₀)
    {K : Set E} (hK : Bornology.IsBounded K) {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) :
    Tendsto (fun n => outerLIntegral Pr fun ω =>
      empProcSup P (remFun g ġ θ₀ n '' K) fun i : Fin (m n) => X i ω) atTop (𝓝 0) := by
  have hinv : Tendsto (fun n : ℕ => (Real.sqrt n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hne : ∀ᶠ n : ℕ in atTop, (Real.sqrt n)⁻¹ ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact inv_ne_zero (Real.sqrt_pos.2 (by exact_mod_cast hn)).ne'
  -- each finite sample has the product law
  have hX : ∀ n, MeasurePreserving (fun ω (i : Fin (m n)) => X i ω) Pr
      (Measure.pi fun _ => P) := fun n =>
    ⟨measurable_pi_iff.2 fun i => hXm i, EmpiricalProcess.map_sample_eq_pi hXm hXi hXl (m n)⟩
  have hD : ∀ u, Measurable fun x => innerSL ℝ (ġ x) u := fun u => by
    simpa only [innerSL_apply_apply] using hġm.inner measurable_const
  have hd : ∀ᵐ x ∂P, HasFDerivAt (fun θ => g θ x) (innerSL ℝ (ġ x)) θ₀ :=
    hdiff.mono fun x hx => by
      convert hasGradientAt_iff_hasFDerivAt.1 hx using 1
      ext u
      simp [InnerProductSpace.toDual_apply_apply]
  refine (EmpiricalProcess.tendsto_outerLIntegral_empProcSup_localLinearError hX
    (hm.eventually_gt_atTop 0) hgm hD hM2 hMm hρ hlip hd hinv hne hK).congr fun n => ?_
  rw [remFun_eq_localLinearError]
  rfl

end Adversarial
