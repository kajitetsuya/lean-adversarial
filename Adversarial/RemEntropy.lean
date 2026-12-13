/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/

import Adversarial.ParamBracketing
import EmpiricalProcess.Bracketing.Maximal
import EmpiricalProcess.Donsker.UniformMore
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Normed.Lp.MeasurableSpace

/-!
# The entropy condition for the rescaled remainders

A class `{f h : h ∈ K}` with `K` in the ball of radius `R` of `ℝᵏ`, `|f h| ≤ R G` and
`|f h − f h'| ≤ ‖h − h'‖ G`, where the envelope `G` has exponential moments of every order, has
at most `(⌈a/η²⌉₊ + 1)^k` Bernstein brackets of size `η`
(`bracketingNumber_le_of_lipschitz_bernstein`). The constant `a` depends only on `P`, `R` and
`G`; `bracketingNumber_le_of_lipschitz_bernstein_explicit` gives it as
`a = 32 k R² ∫ G² e^{4√k R G} dP`. Such a `G` also bounds the Bernstein "norm" of every function
below `R G` (`bernsteinFun_le_of_abs_le`). The rest of the file builds on these:

* `remFun`: the rescaled first-order remainder `√n (g_{θ₀ + h/√n} − g_{θ₀}) − h'ġ`.
* `RemEntropy`: the entropy condition on the remainder classes `{f n h : h ∈ K}`.
* `tendsto_outerLIntegral_empProcSup`: by E4, `RemEntropy` makes the outer expectation of
  `sup_{h ∈ K} |𝔾_{m n} (f n h)|` tend to `0`.
* `remEntropy_of_lipschitz`: the primitive condition (a.e. differentiability at `θ₀`, a
  Lipschitz envelope `M` near `θ₀` with exponential moments) gives `RemEntropy` for `remFun`.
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
`P`, `R` and `G` (namely `B` with `B² = 2R² ∫ G² e^{RG} dP`). -/
theorem bernsteinFun_le_of_abs_le {α : Type*} [MeasurableSpace α] (P : Measure α)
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

/-- The bracketing bound of `bracketingNumber_le_of_lipschitz_bernstein` with its constant
written out: `a = W² B²` with `W = 4√k R` and `B² = 2∫ G² e^{WG} dP`, that is
`a = 32 k R² ∫ G² e^{4√k R G} dP`. -/
theorem bracketingNumber_le_of_lipschitz_bernstein_explicit {α : Type*} [MeasurableSpace α]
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
    choose κ hκ using fun i => exists_cell hNpos hr0 hCr (hcoord i)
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
depends only on `P`, `R` and `G`, not on the class (`remEntropy_of_lipschitz` applies the lemma
to a sequence of classes); `bracketingNumber_le_of_lipschitz_bernstein_explicit` gives it. -/
theorem bracketingNumber_le_of_lipschitz_bernstein {α : Type*} [MeasurableSpace α]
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
    bracketingNumber_le_of_lipschitz_bernstein_explicit P hR hK hGm hG hGexp⟩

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
private theorem e4_bound_le_of_le {J : ℝ≥0∞} {a δ s : ℝ} (ha : 0 ≤ a) (hδ : 0 < δ)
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
theorem tendsto_outerLIntegral_empProcSup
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
    ((e4_bound_le_of_le ha hδ₀ hs hJ).trans (le_trans (ENNReal.ofReal_le_ofReal ?_) htε.le))
  -- `80 a + 80 a²/(δ₀² √(m n)) ≤ t`, since `√(m n) ≥ 160 a²/(δ₀² t)`
  have hq : 80 * a ^ 2 / (δ₀ ^ 2 * Real.sqrt (m n : ℝ)) ≤ t / 2 := by
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity)] at hsn
    nlinarith
  linarith

/-! ### The primitive condition -/

/-- A gradient is bounded by a local Lipschitz constant. -/
private theorem norm_le_of_hasGradientAt {f : E → ℝ} {v θ₀ : E} {ρ C : ℝ} (hρ : 0 < ρ)
    (hC : 0 ≤ C) (hf : HasGradientAt f v θ₀)
    (hlip : ∀ θ ∈ Metric.ball θ₀ ρ, |f θ - f θ₀| ≤ C * ‖θ - θ₀‖) : ‖v‖ ≤ C := by
  have h := (hasGradientAt_iff_hasFDerivAt.1 hf).le_of_lip' hC
    (Filter.eventually_of_mem (Metric.ball_mem_nhds θ₀ hρ) fun θ hθ => by
      rw [Real.norm_eq_abs]; exact hlip θ hθ)
  simpa using h

/-- The remainder is Lipschitz in `h` with constant `M + ‖ġ‖` while `θ₀ + h/√n` stays in the
ball where `g` is Lipschitz. -/
private theorem abs_remFun_sub_le {α : Type*} {g : E → α → ℝ} {ġ : α → E} {θ₀ : E} {ρ : ℝ}
    {M : α → ℝ} (hM : ∀ x, 0 ≤ M x)
    (hlip : ∀ θ ∈ Metric.ball θ₀ ρ, ∀ θ' ∈ Metric.ball θ₀ ρ, ∀ x,
      |g θ x - g θ' x| ≤ M x * ‖θ - θ'‖)
    {n : ℕ} {R : ℝ} (hn : (Real.sqrt n)⁻¹ * R < ρ) {h h' : E} (hh : ‖h‖ ≤ R)
    (hh' : ‖h'‖ ≤ R) (x : α) :
    |remFun g ġ θ₀ n h x - remFun g ġ θ₀ n h' x| ≤ ‖h - h'‖ * (M x + ‖ġ x‖) := by
  set s := Real.sqrt n with hs_def
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hsi : 0 ≤ s⁻¹ := inv_nonneg.2 hs
  have hss : s * s⁻¹ ≤ 1 := by
    rcases hs.eq_or_lt with h0 | hpos
    · rw [← h0]; simp
    · rw [mul_inv_cancel₀ hpos.ne']
  have hball : ∀ h₁ : E, ‖h₁‖ ≤ R → θ₀ + s⁻¹ • h₁ ∈ Metric.ball θ₀ ρ := by
    intro h₁ hh₁
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hsi]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hh₁ hsi) hn
  have h1 := hlip _ (hball h hh) _ (hball h' hh') x
  rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg hsi] at h1
  have h2 : |⟪h - h', ġ x⟫_ℝ| ≤ ‖h - h'‖ * ‖ġ x‖ := abs_real_inner_le_norm _ _
  have heq : remFun g ġ θ₀ n h x - remFun g ġ θ₀ n h' x =
      s * (g (θ₀ + s⁻¹ • h) x - g (θ₀ + s⁻¹ • h') x) - ⟪h - h', ġ x⟫_ℝ := by
    simp only [remFun, inner_sub_left]
    ring
  have h3 : |s * (g (θ₀ + s⁻¹ • h) x - g (θ₀ + s⁻¹ • h') x)| ≤ M x * ‖h - h'‖ := by
    rw [abs_mul, abs_of_nonneg hs]
    calc s * |g (θ₀ + s⁻¹ • h) x - g (θ₀ + s⁻¹ • h') x|
        ≤ s * (M x * (s⁻¹ * ‖h - h'‖)) := mul_le_mul_of_nonneg_left h1 hs
      _ = (s * s⁻¹) * (M x * ‖h - h'‖) := by ring
      _ ≤ 1 * (M x * ‖h - h'‖) :=
          mul_le_mul_of_nonneg_right hss (mul_nonneg (hM x) (norm_nonneg _))
      _ = M x * ‖h - h'‖ := one_mul _
  rw [heq]
  calc _ ≤ |s * (g (θ₀ + s⁻¹ • h) x - g (θ₀ + s⁻¹ • h') x)| + |⟪h - h', ġ x⟫_ℝ| :=
        abs_sub _ _
    _ ≤ M x * ‖h - h'‖ + ‖h - h'‖ * ‖ġ x‖ := add_le_add h3 h2
    _ = ‖h - h'‖ * (M x + ‖ġ x‖) := by ring

/-- The remainder vanishes at `h = 0`. -/
private theorem remFun_zero {α : Type*} (g : E → α → ℝ) (ġ : α → E) (θ₀ : E) (n : ℕ)
    (x : α) : remFun g ġ θ₀ n 0 x = 0 := by
  simp [remFun]

/-- Where `g` is differentiable at `θ₀`, `remFun n hₙ x → 0` for every bounded sequence `hₙ`. -/
private theorem tendsto_remFun {α : Type*} {g : E → α → ℝ} {ġ : α → E} {θ₀ : E} {x : α}
    (hx : HasGradientAt (fun θ => g θ x) (ġ x) θ₀) {R : ℝ} {hs : ℕ → E}
    (hR : ∀ n, ‖hs n‖ ≤ R) :
    Tendsto (fun n => remFun g ġ θ₀ n (hs n) x) atTop (𝓝 0) := by
  have hd := hasFDerivAt_iff_isLittleO_nhds_zero.1 (hasGradientAt_iff_hasFDerivAt.1 hx)
  have hinv : Tendsto (fun n : ℕ => (Real.sqrt n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hv : Tendsto (fun n : ℕ => (Real.sqrt n)⁻¹ • hs n) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) (by simpa using hinv.mul_const R)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]
    exact mul_le_mul_of_nonneg_left (hR n) (inv_nonneg.2 (Real.sqrt_nonneg _))
  rw [← Asymptotics.isLittleO_one_iff ℝ]
  refine Asymptotics.isLittleO_iff.2 fun c hc => ?_
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR 0)
  have hc' : 0 < c / (R + 1) := by positivity
  filter_upwards [hv.eventually (Asymptotics.isLittleO_iff.1 hd hc'), eventually_ge_atTop 1]
    with n hn hn1
  set s := Real.sqrt n with hs_def
  have hspos : 0 < s := Real.sqrt_pos.2 (by exact_mod_cast hn1)
  rw [InnerProductSpace.toDual_apply_apply, inner_smul_right, norm_smul, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos (inv_pos.2 hspos)] at hn
  have heq : remFun g ġ θ₀ n (hs n) x =
      s * (g (θ₀ + s⁻¹ • hs n) x - g θ₀ x - s⁻¹ * ⟪ġ x, hs n⟫_ℝ) := by
    simp only [remFun, real_inner_comm (hs n)]
    rw [← hs_def]
    field_simp
  rw [heq, norm_mul, Real.norm_eq_abs, abs_of_pos hspos, norm_one, mul_one]
  calc s * ‖g (θ₀ + s⁻¹ • hs n) x - g θ₀ x - s⁻¹ * ⟪ġ x, hs n⟫_ℝ‖
      ≤ s * (c / (R + 1) * (s⁻¹ * ‖hs n‖)) := mul_le_mul_of_nonneg_left hn hspos.le
    _ = c / (R + 1) * ‖hs n‖ := by field_simp
    _ ≤ c / (R + 1) * (R + 1) := mul_le_mul_of_nonneg_left (by linarith [hR n]) hc'.le
    _ = c := by field_simp

/-- **The primitive condition** (item 19 of `docs/Deviations.md`):
differentiability at `θ₀` almost everywhere, a Lipschitz envelope near `θ₀`, and exponential
moments of every order of the envelope give the entropy condition for the rescaled remainders. -/
theorem remEntropy_of_lipschitz {α : Type*} [MeasurableSpace α] (P : Measure α)
    {g : E → α → ℝ} {ġ : α → E} {θ₀ : E} (hgm : ∀ θ, Measurable (g θ))
    (hġm : Measurable ġ) {ρ : ℝ} (hρ : 0 < ρ) {M : α → ℝ} (hMm : Measurable M)
    (hM : ∀ x, 0 ≤ M x) (hMexp : ∀ c : ℝ, Integrable (fun x => Real.exp (c * M x)) P)
    (hlip : ∀ θ ∈ Metric.ball θ₀ ρ, ∀ θ' ∈ Metric.ball θ₀ ρ, ∀ x,
      |g θ x - g θ' x| ≤ M x * ‖θ - θ'‖)
    (hdiff : ∀ᵐ x ∂P, HasGradientAt (fun θ => g θ x) (ġ x) θ₀) :
    RemEntropy P (remFun g ġ θ₀) := by
  -- the everywhere envelope `G = M + ‖ġ‖`
  set G : α → ℝ := fun x => M x + ‖ġ x‖ with hGdef
  have hGm : Measurable G := hMm.add hġm.norm
  have hG : ∀ x, 0 ≤ G x := fun x => add_nonneg (hM x) (norm_nonneg _)
  -- `‖ġ‖ ≤ M` wherever `g` is differentiable at `θ₀`
  have hġle : ∀ᵐ x ∂P, ‖ġ x‖ ≤ M x := hdiff.mono fun x hx =>
    norm_le_of_hasGradientAt hρ (hM x) hx fun θ hθ =>
      hlip θ hθ θ₀ (Metric.mem_ball_self hρ) x
  have hGexp : ∀ c : ℝ, Integrable (fun x => Real.exp (c * G x)) P := by
    intro c
    have hmeas : AEStronglyMeasurable (fun x => Real.exp (c * G x)) P :=
      (Real.measurable_exp.comp (measurable_const.mul hGm)).aestronglyMeasurable
    rcases le_or_gt 0 c with hc | hc
    · refine (hMexp (2 * c)).mono' hmeas ?_
      filter_upwards [hġle] with x hx
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.2 (by simp only [hGdef]; nlinarith)
    · have h1 : Integrable (fun _ : α => (1 : ℝ)) P := by
        have := hMexp 0
        simp only [zero_mul, Real.exp_zero] at this
        exact this
      refine h1.mono' hmeas (Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.2 (by nlinarith [hG x])
  have hfm : ∀ n h, Measurable (remFun g ġ θ₀ n h) := fun n h =>
    (measurable_const.mul ((hgm _).sub (hgm _))).sub
      ((innerSL ℝ h).continuous.measurable.comp hġm)
  have hinv : Tendsto (fun n : ℕ => (Real.sqrt n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hev : ∀ R : ℝ, ∀ᶠ n : ℕ in atTop, (Real.sqrt n)⁻¹ * R < ρ := fun R =>
    (hinv.mul_const R).eventually (gt_mem_nhds (by rwa [zero_mul]))
  -- the bound `|remFun n h| ≤ R G`
  have hbd : ∀ {n : ℕ} {R : ℝ}, (Real.sqrt n)⁻¹ * R < ρ → ∀ {h : E}, ‖h‖ ≤ R → ∀ x,
      |remFun g ġ θ₀ n h x| ≤ R * G x := by
    intro n R hn h hh x
    have h0R : ‖(0 : E)‖ ≤ R := by rw [norm_zero]; exact (norm_nonneg _).trans hh
    have := abs_remFun_sub_le (ġ := ġ) hM hlip hn hh h0R x
    rw [remFun_zero, sub_zero, sub_zero] at this
    exact this.trans (mul_le_mul_of_nonneg_right hh (hG x))
  intro K hK
  obtain ⟨R, hRpos, hKR⟩ := hK.isBounded.subset_closedBall_lt 0 (0 : E)
  have hKn : ∀ h ∈ K, ‖h‖ ≤ R := fun h hh => mem_closedBall_zero_iff.1 (hKR hh)
  refine ⟨fun ε hε => ?_, ?_⟩
  · -- the Bernstein part: `‖remFun n hₙ‖_{P,B} → 0` along any sequence in the ball
    have hseq : ∀ hs : ℕ → E, (∀ n, ‖hs n‖ ≤ R) →
        Tendsto (fun n => bernsteinFun P (remFun g ġ θ₀ n (hs n))) atTop (𝓝 0) := by
      intro hs hsR
      have hsq : Tendsto (fun n => bernsteinFunSq P (remFun g ġ θ₀ n (hs n)))
          atTop (𝓝 0) := by
        have := tendsto_lintegral_filter_of_dominated_convergence (μ := P) (l := atTop)
          (F := fun n x => ENNReal.ofReal (bernsteinKernel 1 (remFun g ġ θ₀ n (hs n) x)))
          (f := fun _ => 0) (fun x => ENNReal.ofReal (2 * Real.exp (R * G x)))
          (Eventually.of_forall fun n => ?_) ?_ ((hGexp R).const_mul 2).lintegral_lt_top.ne ?_
        · simpa [bernsteinFunSq] using this
        · exact ENNReal.measurable_ofReal.comp
            ((by unfold bernsteinKernel; fun_prop : Continuous
              (bernsteinKernel 1)).measurable.comp (hfm n (hs n)))
        · filter_upwards [hev R] with n hn
          refine Eventually.of_forall fun x => ENNReal.ofReal_le_ofReal ?_
          calc bernsteinKernel 1 (remFun g ġ θ₀ n (hs n) x)
              ≤ 2 * Real.exp |remFun g ġ θ₀ n (hs n) x| := bernsteinKernel_one_le_exp _
            _ ≤ 2 * Real.exp (R * G x) := by gcongr; exact hbd hn (hsR n) x
        · filter_upwards [hdiff] with x hx
          have hk : Continuous (bernsteinKernel 1) := by
            unfold bernsteinKernel; fun_prop
          have := (ENNReal.continuous_ofReal.comp hk).continuousAt.tendsto.comp
            (tendsto_remFun hx hsR)
          simpa [Function.comp_def, bernsteinKernel] using this
      have := (ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).continuousAt.tendsto.comp hsq
      simpa [Function.comp_def, bernsteinFun,
        ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] using this
    classical
    -- a sequence picking a bad `h ∈ K` whenever one exists
    let hs : ℕ → E := fun n =>
      if hb : ∃ h ∈ K, ENNReal.ofReal ε < bernsteinFun P (remFun g ġ θ₀ n h)
      then hb.choose else 0
    have hsR : ∀ n, ‖hs n‖ ≤ R := by
      intro n
      by_cases hb : ∃ h ∈ K, ENNReal.ofReal ε < bernsteinFun P (remFun g ġ θ₀ n h)
      · simp only [hs, hb, ↓reduceDIte]; exact hKn _ hb.choose_spec.1
      · simp only [hs, hb, ↓reduceDIte, norm_zero]; exact hRpos.le
    filter_upwards [(hseq hs hsR).eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hε))]
      with n hn h hh
    by_contra hlt
    have hb : ∃ h ∈ K, ENNReal.ofReal ε < bernsteinFun P (remFun g ġ θ₀ n h) :=
      ⟨h, hh, not_le.1 hlt⟩
    have hbad := hb.choose_spec.2
    simp only [hs, hb, ↓reduceDIte] at hn
    exact lt_asymm hn hbad
  · -- the entropy part: one `a` serves every `n` with `R/√n < ρ`
    obtain ⟨a, ha, hN⟩ := bracketingNumber_le_of_lipschitz_bernstein P hRpos.le hKR hGm hG hGexp
    refine ⟨entropyMajorant k a, tendsto_entropyMajorant_zero (Nat.cast_nonneg k) ha, ?_⟩
    filter_upwards [hev R] with n hn δ hδ
    exact bracketingIntegral_le_entropyMajorant _ _ ha
      (hN (remFun g ġ θ₀ n) (hfm n) (fun h hh x => hbd hn (hKn h hh) x)
        (fun h hh h' hh' x => abs_remFun_sub_le hM hlip hn (hKn h hh) (hKn h' hh') x)) hδ

end Adversarial
