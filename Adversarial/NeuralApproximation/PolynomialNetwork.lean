/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/

import Adversarial.NeuralApproximation.RidgePowers
import Adversarial.NeuralApproximation.Defs
import Mathlib.Algebra.Group.ForwardDiff

/-!
# Powers and polynomials by one-layer σ-networks (Bauer and Kohler, Lemmas 4 and 5, Remark 2)

Let `σ` be `N`-admissible with `σ^(N)(t) ≠ 0`.

* `exists_powNet`: `N + 1` neurons with inner weights `k / R` and common shift `t` approximate
  `y ↦ y^N` with error `c₁₆ |y|^(N+1) / R`, for every real `y`. The proof is Taylor's formula for
  `σ` at `t` and the values of the alternating binomial sums `Σₖ (-1)^(N-k) C(N, k) k^j`.
* `exists_polyNet`: `C(d + N, d) (N + 1)` neurons approximate a polynomial `p` in `d` variables of
  total degree at most `N` on every cube `[-a, a]^d`, `a ≥ 1`, with error
  `c₁₇ · absCoeffSum p · a^(N+1) / R`. It applies `exists_powNet` to each ridge power of
  `exists_ridgeRep`.

The constants do not depend on `R`, `a`, or `p`. Both statements include `N = 0` and `d = 0`.
-/

namespace Adversarial

open MvPolynomial Finset
open scoped Nat fwdDiff

/-- `N`-admissibility is inherited by smaller orders. -/
theorem AdmissibleActivation.mono {N N' : ℕ} {σ : ℝ → ℝ} (h : AdmissibleActivation N σ)
    (hN : N' ≤ N) :
    AdmissibleActivation N' σ := by
  obtain ⟨hmono, hlip, hrange, hcd, hbd, ⟨t, ht⟩, hpos, hneg⟩ := h
  refine ⟨hmono, hlip, hrange, hcd.of_le ?_, fun j hj => hbd j (by omega),
    ⟨t, fun j hj => ht j (by omega)⟩, hpos, hneg⟩
  exact_mod_cast Nat.add_le_add_right hN 1

/-- The alternating binomial sums `Σₖ (-1)^(N-k) C(N, k) k^j` for `j ≤ N`: an `N`-th forward
difference of `r ↦ r^j` at `0`. -/
private lemma sum_altChoose_mul_pow {N j : ℕ} (hj : j ≤ N) :
    ∑ k ∈ range (N + 1), (-1 : ℝ) ^ (N - k) * (N.choose k : ℝ) * (k : ℝ) ^ j =
      if j = N then (N ! : ℝ) else 0 := by
  have hsum : ∑ k ∈ range (N + 1), (-1 : ℝ) ^ (N - k) * (N.choose k : ℝ) * (k : ℝ) ^ j =
      Δ_[(1 : ℝ)]^[N] (fun r : ℝ => r ^ j) 0 := by
    rw [fwdDiff_iter_eq_sum_shift]
    refine sum_congr rfl fun k _ => ?_
    simp [zsmul_eq_mul]
  rw [hsum]
  split_ifs with hjN
  · subst hjN
    rw [fwdDiff_iter_eq_factorial]
    simp
  · rw [fwdDiff_iter_pow_eq_zero_of_lt (lt_of_le_of_ne hj hjN)]
    rfl

/-- Taylor's theorem at `t` to order `N` with the Lagrange remainder bounded by `B`. -/
private lemma abs_sub_taylor_le {N : ℕ} {σ : ℝ → ℝ} (hcd : ContDiff ℝ (N + 1) σ) {B : ℝ}
    (hB : ∀ y, |iteratedDeriv (N + 1) σ y| ≤ B) (t h : ℝ) :
    |σ (t + h) - ∑ j ∈ range (N + 1), iteratedDeriv j σ t * h ^ j / (j ! : ℝ)| ≤
      B * |h| ^ (N + 1) / ((N + 1)! : ℝ) := by
  rcases eq_or_ne h 0 with rfl | h0
  · rw [sum_range_succ']
    simp
  have hne : t ≠ t + h := fun e => h0 (by linarith)
  obtain ⟨τ, -, hrem⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv (x₀ := t) (x := t + h) (n := N) hne
      hcd.contDiffOn
  have htay : taylorWithinEval σ N (Set.uIcc t (t + h)) t (t + h) =
      ∑ j ∈ range (N + 1), iteratedDeriv j σ t * h ^ j / (j ! : ℝ) := by
    rw [taylor_within_apply]
    refine sum_congr rfl fun j hj => ?_
    have hjN : ((j : ℕ) : WithTop ℕ∞) ≤ ((N + 1 : ℕ) : WithTop ℕ∞) := by
      exact_mod_cast (Nat.lt_succ_iff.mp (mem_range.mp hj)).trans N.le_succ
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hne)
      ((hcd.of_le (by exact_mod_cast hjN)).contDiffAt) Set.left_mem_uIcc, smul_eq_mul,
      add_sub_cancel_left]
    ring
  rw [← htay, hrem, add_sub_cancel_left, abs_div, abs_mul, abs_pow,
    abs_of_pos (by positivity : (0 : ℝ) < ((N + 1)! : ℝ))]
  gcongr
  exact hB τ

/-- `exists_powNet` with the additional information that the constants are nonnegative. -/
private lemma exists_powNet' {N : ℕ} {σ : ℝ → ℝ} (hσ : AdmissibleActivation N σ) {t : ℝ}
    (ht : iteratedDeriv N σ t ≠ 0) :
    ∃ c₁₅ c₁₆ : ℝ, 0 ≤ c₁₅ ∧ 0 ≤ c₁₆ ∧ ∀ R : ℝ, 0 < R → ∃ β γ : Fin (N + 1) → ℝ,
      (∀ k, |β k| ≤ c₁₅ * R ^ N) ∧ (∀ k, |γ k| ≤ N / R) ∧
      ∀ y : ℝ, |∑ k, β k * σ (γ k * y + t) - y ^ N| ≤ c₁₆ * |y| ^ (N + 1) / R := by
  obtain ⟨-, -, -, hcd, hbd, -⟩ := hσ
  obtain ⟨B, hB⟩ := hbd (N + 1) le_rfl
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  set D := iteratedDeriv N σ t with hD
  have hDpos : 0 < |D| := abs_pos.mpr ht
  refine ⟨2 ^ N / |D|, ((N : ℝ) + 1) * 2 ^ N * B * (N : ℝ) ^ (N + 1) / (|D| * ((N + 1)! : ℝ)),
    by positivity, by positivity, fun R hR => ?_⟩
  set c : ℕ → ℝ := fun k => (-1) ^ (N - k) * (N.choose k : ℝ) with hc
  have hβ : ∀ k : ℕ, |c k * R ^ N / D| ≤ 2 ^ N * R ^ N / |D| := fun k => by
    have hck : |c k| ≤ 2 ^ N := by
      simp only [hc, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.abs_cast]
      exact_mod_cast Nat.choose_le_two_pow N k
    rw [abs_div, abs_mul, abs_of_pos (pow_pos hR N)]
    gcongr
  refine ⟨fun k => c k * R ^ N / D, fun k => ((k : ℕ) : ℝ) / R, fun k => ?_, fun k => ?_,
    fun y => ?_⟩
  · rw [div_mul_eq_mul_div]
    exact hβ k
  · rw [abs_div, abs_of_pos hR, Nat.abs_cast]
    gcongr
    exact_mod_cast Nat.lt_succ_iff.mp k.isLt
  -- The Taylor polynomial of `σ` at `t`, evaluated at `t + h`.
  set T : ℝ → ℝ := fun h => ∑ j ∈ range (N + 1), iteratedDeriv j σ t * h ^ j / (j ! : ℝ)
    with hT
  have hmain : ∑ k : Fin (N + 1), c k * R ^ N / D * T (((k : ℕ) : ℝ) / R * y) = y ^ N := by
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => c k * R ^ N / D * T ((k : ℝ) / R * y)) (N + 1)]
    have hfac : (N ! : ℝ) ≠ 0 := by positivity
    calc ∑ k ∈ range (N + 1), c k * R ^ N / D * T ((k : ℝ) / R * y)
        = ∑ j ∈ range (N + 1), (iteratedDeriv j σ t / (j ! : ℝ) * (y / R) ^ j * R ^ N / D) *
            ∑ k ∈ range (N + 1), c k * (k : ℝ) ^ j := by
          simp_rw [hT, mul_sum]
          rw [sum_comm]
          refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
          rw [mul_pow, div_pow, div_pow]
          ring
      _ = ∑ j ∈ range (N + 1), (iteratedDeriv j σ t / (j ! : ℝ) * (y / R) ^ j * R ^ N / D) *
            (if j = N then (N ! : ℝ) else 0) := by
          refine sum_congr rfl fun j hj => ?_
          rw [hc, sum_altChoose_mul_pow (Nat.lt_succ_iff.mp (mem_range.mp hj))]
      _ = D / (N ! : ℝ) * (y / R) ^ N * R ^ N / D * (N ! : ℝ) := by
          simp only [mul_ite, mul_zero, sum_ite_eq', mem_range, Nat.lt_succ_self, ite_true]
          rw [← hD]
      _ = y ^ N := by
          rw [div_pow]
          field_simp
  -- Each neuron's Taylor remainder.
  have hrem : ∀ k : Fin (N + 1),
      |c k * R ^ N / D * (σ (t + ((k : ℕ) : ℝ) / R * y) - T (((k : ℕ) : ℝ) / R * y))| ≤
        2 ^ N * R ^ N / |D| * (B * ((N : ℝ) * |y| / R) ^ (N + 1) / ((N + 1)! : ℝ)) := by
    intro k
    have hk : ((k : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.mp k.isLt
    have hh : |((k : ℕ) : ℝ) / R * y| ≤ (N : ℝ) * |y| / R := by
      rw [abs_mul, abs_div, abs_of_pos hR, Nat.abs_cast, div_mul_eq_mul_div]
      gcongr
    rw [abs_mul]
    refine mul_le_mul (hβ k) ((abs_sub_taylor_le hcd hB t _).trans ?_) (abs_nonneg _)
      (by positivity)
    gcongr
  calc |∑ k : Fin (N + 1), c k * R ^ N / D * σ (((k : ℕ) : ℝ) / R * y + t) - y ^ N|
      = |∑ k : Fin (N + 1),
          c k * R ^ N / D * (σ (t + ((k : ℕ) : ℝ) / R * y) - T (((k : ℕ) : ℝ) / R * y))| := by
        rw [← hmain, ← sum_sub_distrib]
        congr 1
        refine sum_congr rfl fun k _ => ?_
        rw [add_comm _ t]
        ring
    _ ≤ ∑ k : Fin (N + 1),
          |c k * R ^ N / D * (σ (t + ((k : ℕ) : ℝ) / R * y) - T (((k : ℕ) : ℝ) / R * y))| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin (N + 1),
          2 ^ N * R ^ N / |D| * (B * ((N : ℝ) * |y| / R) ^ (N + 1) / ((N + 1)! : ℝ)) :=
        sum_le_sum fun k _ => hrem k
    _ = ((N : ℝ) + 1) * 2 ^ N * B * (N : ℝ) ^ (N + 1) / (|D| * ((N + 1)! : ℝ)) *
          |y| ^ (N + 1) / R := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        rw [div_pow, mul_pow, pow_succ R N]
        field_simp

/-- B&K Lemma 4: a one-layer network with `N + 1` neurons approximates `y^N` up to
`c₁₆ |y|^(N+1) / R`, for every real `y`. The proof takes
`β k = (-1)^(N-k) C(N, k) R^N / σ^(N)(t)` and `γ k = k / R`. Only `σ^(N)(t) ≠ 0` is asked of `t`,
and the error is stated pointwise; B&K state it on `[-a, a]`. -/
theorem exists_powNet {N : ℕ} {σ : ℝ → ℝ} (hσ : AdmissibleActivation N σ) {t : ℝ}
    (ht : iteratedDeriv N σ t ≠ 0) :
    ∃ c₁₅ c₁₆ : ℝ, ∀ R : ℝ, 0 < R → ∃ β γ : Fin (N + 1) → ℝ,
      (∀ k, |β k| ≤ c₁₅ * R ^ N) ∧ (∀ k, |γ k| ≤ N / R) ∧
      ∀ y : ℝ, |∑ k, β k * σ (γ k * y + t) - y ^ N| ≤ c₁₆ * |y| ^ (N + 1) / R := by
  obtain ⟨c₁₅, c₁₆, -, -, h⟩ := exists_powNet' hσ ht
  exact ⟨c₁₅, c₁₆, h⟩

/-- B&K Lemma 5 with Remark 2: a one-layer network with `K := (d + N).choose d * (N + 1)` neurons
approximates a polynomial `p` of total degree at most `N` on `[-a, a]^d`. The weights depend on `R`
and `p` but not on `a`; the error bound holds for every `a ≥ 1`. The outer weights are bounded by
`c₂₀ · absCoeffSum p · R^N`, the inner weights and the distance of the shifts from `t` by
`N / R`. -/
theorem exists_polyNet {d N : ℕ} {σ : ℝ → ℝ} (hσ : AdmissibleActivation N σ) {t : ℝ}
    (ht : iteratedDeriv N σ t ≠ 0) :
    ∃ c₁₇ c₂₀ : ℝ, ∀ R : ℝ, 0 < R → ∀ p : MvPolynomial (Fin d) ℝ, p.totalDegree ≤ N →
      ∃ (b : Fin ((d + N).choose d * (N + 1)) → ℝ)
        (A : Fin ((d + N).choose d * (N + 1)) → Fin d → ℝ)
        (A₀ : Fin ((d + N).choose d * (N + 1)) → ℝ),
        (∀ i, |b i| ≤ c₂₀ * absCoeffSum p * R ^ N) ∧ (∀ i v, |A i v| ≤ N / R) ∧
        (∀ i, |A₀ i - t| ≤ N / R) ∧
        ∀ a : ℝ, 1 ≤ a → ∀ x : Fin d → ℝ, (∀ v, |x v| ≤ a) →
          |∑ i, b i * σ (∑ v, A i v * x v + A₀ i) - MvPolynomial.eval x p| ≤
            c₁₇ * absCoeffSum p * a ^ (N + 1) / R := by
  obtain ⟨c₁₅, c₁₆, -, hc₁₆, hnet⟩ := exists_powNet' hσ ht
  obtain ⟨ℓ, D, c₁₉, hℓ, hD⟩ := exists_ridgeRep d N
  refine ⟨((d + N).choose d : ℝ) * (max c₁₉ 0 * c₁₆), max c₁₉ 0 * c₁₅,
    fun R hR p hp => ?_⟩
  obtain ⟨β, γ, hβ, hγ, herr⟩ := hnet R hR
  obtain ⟨hrep, hDb⟩ := hD p hp
  have hA0 : 0 ≤ max c₁₉ 0 * absCoeffSum p := mul_nonneg (le_max_right _ _) (absCoeffSum_nonneg p)
  have hDb' : ∀ j, |D p j| ≤ max c₁₉ 0 * absCoeffSum p := fun j =>
    (hDb j).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (absCoeffSum_nonneg p))
  have hd : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hℓ1 : ∀ j v, |ℓ j v| ≤ 1 := fun j v => (hℓ j v).trans (by
    rw [div_le_one hd]
    linarith [Nat.cast_nonneg (α := ℝ) d])
  have hγℓ : ∀ k j v, |γ k * ℓ j v| ≤ N / R := fun k j v => by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hℓ1 j v)).trans (hγ k)
  set e := (finProdFinEquiv : Fin ((d + N).choose d) × Fin (N + 1) ≃ _).symm with he
  refine ⟨fun i => D p (e i).1 * β (e i).2, fun i v => γ (e i).2 * ℓ (e i).1 v.succ,
    fun i => γ (e i).2 * ℓ (e i).1 0 + t, fun i => ?_, fun i v => hγℓ _ _ _, fun i => ?_,
    fun a ha x hx => ?_⟩
  · rw [abs_mul]
    calc |D p (e i).1| * |β (e i).2| ≤ (max c₁₉ 0 * absCoeffSum p) * (c₁₅ * R ^ N) :=
          mul_le_mul (hDb' _) (hβ _) (abs_nonneg _) hA0
      _ = max c₁₉ 0 * c₁₅ * absCoeffSum p * R ^ N := by ring
  · rw [add_sub_cancel_right]
    exact hγℓ _ _ _
  -- The affine forms stay in `[-a, a]` on the cube.
  have hL : ∀ j, |ℓ j 0 + ∑ v : Fin d, ℓ j v.succ * x v| ≤ a := fun j => by
    calc |ℓ j 0 + ∑ v : Fin d, ℓ j v.succ * x v|
        ≤ |ℓ j 0| + ∑ v : Fin d, |ℓ j v.succ * x v| :=
          (abs_add_le _ _).trans (add_le_add le_rfl (abs_sum_le_sum_abs _ _))
      _ ≤ 1 / ((d : ℝ) + 1) + ∑ _v : Fin d, 1 / ((d : ℝ) + 1) * a := by
          refine add_le_add (hℓ j 0) (sum_le_sum fun v _ => ?_)
          rw [abs_mul]
          exact mul_le_mul (hℓ j v.succ) (hx v) (abs_nonneg _) (by positivity)
      _ = a - (a - 1) / ((d : ℝ) + 1) := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp
          ring
      _ ≤ a := by
          have : 0 ≤ (a - 1) / ((d : ℝ) + 1) := div_nonneg (by linarith) hd.le
          linarith
  have hsum : ∑ i, D p (e i).1 * β (e i).2 *
        σ (∑ v, γ (e i).2 * ℓ (e i).1 v.succ * x v + (γ (e i).2 * ℓ (e i).1 0 + t)) =
      ∑ j, D p j * ∑ k, β k * σ (γ k * (ℓ j 0 + ∑ v : Fin d, ℓ j v.succ * x v) + t) := by
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    simp only [he, Equiv.symm_apply_apply]
    have harg : ∑ v, γ k * ℓ j v.succ * x v + (γ k * ℓ j 0 + t) =
        γ k * (ℓ j 0 + ∑ v : Fin d, ℓ j v.succ * x v) + t := by
      rw [mul_add, mul_sum]
      simp_rw [mul_assoc]
      ring
    rw [harg]
    ring
  rw [hsum, hrep x, ← sum_sub_distrib]
  calc |∑ j, (D p j * ∑ k, β k * σ (γ k * (ℓ j 0 + ∑ v : Fin d, ℓ j v.succ * x v) + t) -
          D p j * (ℓ j 0 + ∑ v : Fin d, ℓ j v.succ * x v) ^ N)|
      ≤ ∑ j, |D p j * (∑ k, β k * σ (γ k * (ℓ j 0 + ∑ v : Fin d, ℓ j v.succ * x v) + t) -
          (ℓ j 0 + ∑ v : Fin d, ℓ j v.succ * x v) ^ N)| := by
        simp_rw [← mul_sub]
        exact abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin ((d + N).choose d),
          (max c₁₉ 0 * absCoeffSum p) * (c₁₆ * a ^ (N + 1) / R) := by
        refine sum_le_sum fun j _ => ?_
        rw [abs_mul]
        refine mul_le_mul (hDb' j) ((herr _).trans ?_) (abs_nonneg _) hA0
        have := hL j
        gcongr
    _ = ((d + N).choose d : ℝ) * (max c₁₉ 0 * c₁₆) * absCoeffSum p * a ^ (N + 1) / R := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

end Adversarial
