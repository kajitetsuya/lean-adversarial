/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/

import Adversarial.SmoothExpansion

/-!
# A second-order Taylor bound for the cross-entropy in the square-root density

With `φ(a, b) = a log(a/(a+b)) + b log(b/(a+b))` (`crossEnt`), let `F(u) = φ(a, u²)` on `u > 0`.
Then `F'(u) = 2u log(u²/(a+u²))` and `F''(u) = 2 log(u²/(a+u²)) + 4a/(a+u²)`.

* `sq_exp_half_sub_one_le`: `(e^{s/2} − 1)² ≤ (s²/4) e^{|s|}`;
  `sq_exp_half_sub_one_le_max`: the one-sided `(e^{s/2} − 1)² ≤ (s²/4) e^{max(s, 0)}`.
* `abs_crossEnt_sqrt_taylor_le`: the second-order Taylor remainder of `F` at `u₀ = √b₀`,
  evaluated at `u = √b`, is at most `3 |log(b/b₀)| (√b − √b₀)²`. As a function of `log u`, `F''`
  is Lipschitz, so `|F''(w) − F''(u₀)| ≤ 3 |log(b/b₀)|` between `u₀` and `u`; the mean value
  inequality, applied twice, gives the bound.
-/

namespace Adversarial

/-- `(e^{s/2} − 1)² ≤ (s²/4) e^{|s|}`, from `|e^y − 1| ≤ |y| e^{|y|}`. -/
theorem sq_exp_half_sub_one_le (s : ℝ) :
    (Real.exp (s / 2) - 1) ^ 2 ≤ s ^ 2 / 4 * Real.exp |s| := by
  have key : ∀ y : ℝ, |Real.exp y - 1| ≤ |y| * Real.exp |y| := by
    intro y
    rcases le_or_gt 0 y with hy | hy
    · -- `e^y − 1 ≤ y e^y`, from `1 − y ≤ e^{−y}`
      have h1 : (-y + 1) * Real.exp y ≤ 1 := by
        calc (-y + 1) * Real.exp y ≤ Real.exp (-y) * Real.exp y :=
              mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-y)) (Real.exp_pos y).le
          _ = 1 := by rw [← Real.exp_add]; simp
      rw [abs_of_nonneg (by linarith [Real.one_le_exp hy]), abs_of_nonneg hy]
      linarith
    · -- `1 − e^y ≤ −y ≤ −y e^{−y}`
      have h1 := Real.add_one_le_exp y
      have h2 := Real.one_le_exp (neg_nonneg.mpr hy.le)
      rw [abs_of_nonpos (by linarith [Real.exp_le_one_iff.mpr hy.le]), abs_of_neg hy]
      nlinarith
  have h := pow_le_pow_left₀ (abs_nonneg _) (key (s / 2)) 2
  rw [sq_abs, mul_pow, sq_abs, ← Real.exp_natCast_mul] at h
  convert h using 2
  · ring
  · rw [abs_div, abs_two]
    ring_nf

/-- One-sided weight: `(e^{s/2} − 1)² ≤ (s²/4) e^{max(s, 0)}`. For `s ≤ 0`,
`|e^{s/2} − 1| ≤ |s|/2` from `1 + s/2 ≤ e^{s/2} ≤ 1`. -/
theorem sq_exp_half_sub_one_le_max (s : ℝ) :
    (Real.exp (s / 2) - 1) ^ 2 ≤ s ^ 2 / 4 * Real.exp (max s 0) := by
  rcases le_or_gt 0 s with hs | hs
  · simpa [max_eq_left hs, abs_of_nonneg hs] using sq_exp_half_sub_one_le s
  · rw [max_eq_right hs.le, Real.exp_zero, mul_one]
    have h1 := Real.add_one_le_exp (s / 2)
    have h2 : Real.exp (s / 2) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    nlinarith

/-- The second-order Taylor remainder of `u ↦ φ(a, u²)` at `√b₀`, evaluated at `√b`, is at most
`3 |log(b/b₀)| (√b − √b₀)²`. -/
theorem abs_crossEnt_sqrt_taylor_le {a b₀ b : ℝ} (ha : 0 ≤ a) (hb₀ : 0 < b₀) (hb : 0 < b) :
    |crossEnt a b - crossEnt a b₀
        - 2 * Real.sqrt b₀ * Real.log (b₀ / (a + b₀)) * (Real.sqrt b - Real.sqrt b₀)
        - (Real.log (b₀ / (a + b₀)) + 2 * (a / (a + b₀))) * (Real.sqrt b - Real.sqrt b₀) ^ 2|
      ≤ 3 * |Real.log (b / b₀)| * (Real.sqrt b - Real.sqrt b₀) ^ 2 := by
  -- `F(v) = φ(a, v²)` and its first three derivatives on `v > 0`
  let F : ℝ → ℝ := fun v => crossEnt a (v ^ 2)
  let F₁ : ℝ → ℝ := fun v => 2 * v * Real.log (v ^ 2 / (a + v ^ 2))
  let F₂ : ℝ → ℝ := fun v => 2 * Real.log (v ^ 2 / (a + v ^ 2)) + 4 * a / (a + v ^ 2)
  let F₃ : ℝ → ℝ := fun v => 4 * a / (v * (a + v ^ 2)) - 8 * a * v / (a + v ^ 2) ^ 2
  have hF : ∀ v, 0 < v → HasDerivAt F (F₁ v) v := by
    intro v hv
    have h := (hasDerivAt_crossEnt ha (pow_pos hv 2)).comp (h := fun x : ℝ => x ^ 2) v
      (hasDerivAt_pow 2 v)
    refine h.congr_deriv ?_
    simp only [F₁]
    push_cast
    ring
  have hF₁ : ∀ v, 0 < v → HasDerivAt F₁ (F₂ v) v := by
    intro v hv
    have hav : 0 < a + v ^ 2 := by positivity
    have h := ((hasDerivAt_id v).const_mul 2).mul
      ((hasDerivAt_log_div_add ha (pow_pos hv 2)).comp (h := fun x : ℝ => x ^ 2) v
        (hasDerivAt_pow 2 v))
    refine h.congr_deriv ?_
    simp only [F₂, id, Function.comp_apply]
    field_simp
    ring
  have hF₂ : ∀ v, 0 < v → HasDerivAt F₂ (F₃ v) v := by
    intro v hv
    have hav : 0 < a + v ^ 2 := by positivity
    have h := (((hasDerivAt_log_div_add ha (pow_pos hv 2)).comp (h := fun x : ℝ => x ^ 2) v
        (hasDerivAt_pow 2 v)).const_mul
      2).add ((hasDerivAt_const v (4 * a)).div ((hasDerivAt_pow 2 v).const_add a) hav.ne')
    refine h.congr_deriv ?_
    simp only [F₃]
    field_simp
    ring
  -- in `t = log v`, `F''` is 6-Lipschitz
  have hg : ∀ t t' : ℝ, |F₂ (Real.exp t') - F₂ (Real.exp t)| ≤ 6 * |t' - t| := by
    have hd : ∀ t : ℝ, HasDerivAt (fun t => F₂ (Real.exp t))
        (F₃ (Real.exp t) * Real.exp t) t := fun t =>
      (hF₂ _ (Real.exp_pos t)).comp t (Real.hasDerivAt_exp t)
    have hb3 : ∀ t : ℝ, ‖F₃ (Real.exp t) * Real.exp t‖ ≤ 6 := by
      intro t
      have hy := Real.exp_pos t
      set y := Real.exp t
      have hay : 0 < a + y ^ 2 := by positivity
      have e : F₃ y * y = 4 * a / (a + y ^ 2) - 8 * a * y ^ 2 / (a + y ^ 2) ^ 2 := by
        simp only [F₃]
        field_simp
      have h1 : 4 * a / (a + y ^ 2) ≤ 4 := by
        rw [div_le_iff₀ hay]
        nlinarith
      have h2 : 8 * a * y ^ 2 / (a + y ^ 2) ^ 2 ≤ 2 := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith [sq_nonneg (a - y ^ 2)]
      have h3 : 0 ≤ 4 * a / (a + y ^ 2) := by positivity
      have h4 : 0 ≤ 8 * a * y ^ 2 / (a + y ^ 2) ^ 2 := by positivity
      rw [Real.norm_eq_abs, e, abs_le]
      constructor <;> linarith
    intro t t'
    simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ => (hd t).hasDerivWithinAt) (fun t _ => hb3 t) convex_univ
      (Set.mem_univ t) (Set.mem_univ t')
  -- the Taylor bound in `u₀ = √b₀` and `u = √b`
  have main : ∀ u₀ u : ℝ, 0 < u₀ → 0 < u →
      |F u - F u₀ - F₁ u₀ * (u - u₀) - F₂ u₀ / 2 * (u - u₀) ^ 2|
        ≤ 6 * |Real.log u - Real.log u₀| * (u - u₀) ^ 2 := by
    intro u₀ u hu₀ hu
    set L := 6 * |Real.log u - Real.log u₀| with hL
    have hL0 : 0 ≤ L := by positivity
    have hpos : ∀ w ∈ Set.uIcc u₀ u, 0 < w := by
      intro w hw
      rcases Set.mem_uIcc.mp hw with ⟨h1, -⟩ | ⟨h1, -⟩ <;> linarith
    -- `|F''(w) − F''(u₀)| ≤ L` between `u₀` and `u`
    have h2 : ∀ w ∈ Set.uIcc u₀ u, |F₂ w - F₂ u₀| ≤ L := by
      intro w hw
      have hw0 := hpos w hw
      have hlog : Real.log w ∈ Set.uIcc (Real.log u₀) (Real.log u) := by
        rcases Set.mem_uIcc.mp hw with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Set.mem_uIcc.mpr (Or.inl ⟨Real.log_le_log hu₀ h1, Real.log_le_log hw0 h2⟩)
        · exact Set.mem_uIcc.mpr (Or.inr ⟨Real.log_le_log hu h1, Real.log_le_log hw0 h2⟩)
      have := hg (Real.log u₀) (Real.log w)
      rw [Real.exp_log hw0, Real.exp_log hu₀] at this
      exact this.trans (mul_le_mul_of_nonneg_left (Set.abs_sub_left_of_mem_uIcc hlog)
        (by norm_num))
    -- `|R'(v)| ≤ L |u − u₀|` between `u₀` and `u`
    have h1 : ∀ v ∈ Set.uIcc u₀ u,
        |F₁ v - F₁ u₀ - F₂ u₀ * (v - u₀)| ≤ L * |u - u₀| := by
      intro v hv
      have hd : ∀ w ∈ Set.uIcc u₀ u, HasDerivWithinAt (fun w => F₁ w - F₂ u₀ * w)
          (F₂ w - F₂ u₀) (Set.uIcc u₀ u) w := fun w hw =>
        (((hF₁ w (hpos w hw)).sub ((hasDerivAt_id w).const_mul (F₂ u₀))).congr_deriv
          (by simp)).hasDerivWithinAt
      have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd
        (fun w hw => (Real.norm_eq_abs _).trans_le (h2 w hw)) (convex_uIcc _ _)
        Set.left_mem_uIcc hv
      rw [Real.norm_eq_abs, Real.norm_eq_abs] at this
      calc |F₁ v - F₁ u₀ - F₂ u₀ * (v - u₀)|
          = |F₁ v - F₂ u₀ * v - (F₁ u₀ - F₂ u₀ * u₀)| := by ring_nf
        _ ≤ L * |v - u₀| := this
        _ ≤ L * |u - u₀| :=
          mul_le_mul_of_nonneg_left (Set.abs_sub_left_of_mem_uIcc hv) hL0
    -- `|R(u)| ≤ L (u − u₀)²`
    have hd : ∀ v ∈ Set.uIcc u₀ u, HasDerivWithinAt
        (fun v => F v - F₁ u₀ * v - F₂ u₀ / 2 * (v - u₀) ^ 2)
        (F₁ v - F₁ u₀ - F₂ u₀ * (v - u₀)) (Set.uIcc u₀ u) v := fun v hv =>
      ((((hF v (hpos v hv)).sub ((hasDerivAt_id v).const_mul (F₁ u₀))).sub
        (((hasDerivAt_id v).sub_const u₀).pow 2 |>.const_mul (F₂ u₀ / 2))).congr_deriv
          (by simp only [id]; ring)).hasDerivWithinAt
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd
      (fun v hv => (Real.norm_eq_abs _).trans_le (h1 v hv)) (convex_uIcc _ _)
      Set.left_mem_uIcc Set.right_mem_uIcc
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at this
    calc |F u - F u₀ - F₁ u₀ * (u - u₀) - F₂ u₀ / 2 * (u - u₀) ^ 2|
        = |F u - F₁ u₀ * u - F₂ u₀ / 2 * (u - u₀) ^ 2
            - (F u₀ - F₁ u₀ * u₀ - F₂ u₀ / 2 * (u₀ - u₀) ^ 2)| := by ring_nf
      _ ≤ L * |u - u₀| * |u - u₀| := this
      _ = L * (u - u₀) ^ 2 := by rw [mul_assoc, abs_mul_abs_self, sq]
  have e1 : crossEnt a b - crossEnt a b₀
        - 2 * Real.sqrt b₀ * Real.log (b₀ / (a + b₀)) * (Real.sqrt b - Real.sqrt b₀)
        - (Real.log (b₀ / (a + b₀)) + 2 * (a / (a + b₀))) * (Real.sqrt b - Real.sqrt b₀) ^ 2
      = F (Real.sqrt b) - F (Real.sqrt b₀) - F₁ (Real.sqrt b₀) * (Real.sqrt b - Real.sqrt b₀)
        - F₂ (Real.sqrt b₀) / 2 * (Real.sqrt b - Real.sqrt b₀) ^ 2 := by
    simp only [F, F₁, F₂, Real.sq_sqrt hb.le, Real.sq_sqrt hb₀.le]
    ring
  have e2 : 3 * |Real.log (b / b₀)|
      = 6 * |Real.log (Real.sqrt b) - Real.log (Real.sqrt b₀)| := by
    rw [Real.log_sqrt hb.le, Real.log_sqrt hb₀.le, Real.log_div hb.ne' hb₀.ne',
      show Real.log b / 2 - Real.log b₀ / 2 = (Real.log b - Real.log b₀) / 2 by ring,
      abs_div, abs_two]
    ring
  rw [e1, e2]
  exact main _ _ (Real.sqrt_pos.mpr hb₀) (Real.sqrt_pos.mpr hb)

end Adversarial
