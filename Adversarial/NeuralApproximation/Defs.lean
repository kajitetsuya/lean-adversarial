/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/

import Adversarial.HierNet

/-!
# Bauer and Kohler's approximation theorem: definitions and statement

Bauer and Kohler (2019), "On deep learning as a remedy for the curse of dimensionality in
nonparametric regression", *Annals of Statistics* 47, 2261–2285. Theorem 3 (pp. 2282–2283), called
L1 in the module documentation, approximates a smooth generalized hierarchical interaction model
by the networks `H^(l)` of Proposition S.3.a. The proof of Proposition S.3.b uses it.

This file states L1 as the proposition `HierModelApproximation`, from the paper and not from a Lean
source; `HierarchicalModel.lean` proves it. The class of networks in the conclusion is the
library's `HierNetIdx` and `hierNetEval`, which encode B&K's (5)–(6) (pp. 2268–2269); see
`HierNet.lean`.

The definitions `HolderSmooth`, `DerivBounded`, `HierModel`, and `AdmissibleActivation` are the
vocabulary of Theorem 3. Each docstring says how it relates to the printed text.
-/

namespace Adversarial

open MeasureTheory
open scoped NNReal ENNReal

section Vocabulary

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- B&K Definition 1 (p. 2262), `(p, C)`-smoothness with `p = q + s`, for the norm of `E`.

B&K ask for the partial derivatives of order `q` to exist and to satisfy a Hölder condition in the
Euclidean norm. Here the order-`q` derivative is `iteratedFDeriv ℝ q f`, with Lean's operator norm
for the sup norm of `Fin d → ℝ`; this implies B&K's form with the same constants. -/
def HolderSmooth (q : ℕ) (s C : ℝ) (f : E → ℝ) : Prop :=
  ContDiff ℝ q f ∧
    ∀ x z, ‖iteratedFDeriv ℝ q f x - iteratedFDeriv ℝ q f z‖ ≤ C * ‖x - z‖ ^ s

/-- B&K (16) (p. 2282): the derivatives of orders `0, …, q` are bounded by `B`. The bound is
stated for `iteratedFDeriv`, which implies B&K's bound on partial derivatives. -/
def DerivBounded (q : ℕ) (B : ℝ) (f : E → ℝ) : Prop :=
  ∀ j ≤ q, ∀ x, ‖iteratedFDeriv ℝ j f x‖ ≤ B

/-- B&K Definition 2 (p. 2264), with (c) and the hypotheses of Theorem 3 on its functions: a
`(p, C)`-smooth generalized hierarchical interaction model of order `d*` and level `l` with `K`
components, every function occurring in it satisfying (16), every `g_k` `L`-Lipschitz.

Smoothness and (16) are asked of every function occurring in the model: the level-`0` function `f`
and the composite functions `f_{j,k}` as well as the outer functions `g_k`. -/
inductive HierModel {d : ℕ} (dstar K q : ℕ) (s C B : ℝ) (L : NNReal) :
    ℕ → ((Fin d → ℝ) → ℝ) → Prop
  | zero (m : (Fin d → ℝ) → ℝ) (a : Fin dstar → Fin d → ℝ) (f : (Fin dstar → ℝ) → ℝ)
      (hf : HolderSmooth q s C f) (hfb : DerivBounded q B f)
      (hm : ∀ x, m x = f fun i => ∑ v, a i v * x v) :
      HierModel dstar K q s C B L 0 m
  | succ (l : ℕ) (m : (Fin d → ℝ) → ℝ) (g : Fin K → (Fin dstar → ℝ) → ℝ)
      (F : Fin K → Fin dstar → (Fin d → ℝ) → ℝ)
      (hg : ∀ k, HolderSmooth q s C (g k)) (hgb : ∀ k, DerivBounded q B (g k))
      (hgL : ∀ k, LipschitzWith L (g k))
      (hF : ∀ k j, HierModel dstar K q s C B L l (F k j))
      (hFs : ∀ k j, HolderSmooth q s C (F k j)) (hFb : ∀ k j, DerivBounded q B (F k j))
      (hm : ∀ x, m x = ∑ k, g k fun j => F k j x) :
      HierModel dstar K q s C B L (l + 1) m

/-- B&K Definition 3 (p. 2271), `N`-admissibility; "all derivatives up to the order `N`" is
read as orders `0, …, N`. -/
def AdmissibleActivation (N : ℕ) (σ : ℝ → ℝ) : Prop :=
  Monotone σ ∧ (∃ L : NNReal, LipschitzWith L σ) ∧ (∀ y, σ y ∈ Set.Icc 0 1) ∧
    ContDiff ℝ (N + 1) σ ∧ (∀ j ≤ N + 1, ∃ B, ∀ y, |iteratedDeriv j σ y| ≤ B) ∧
    (∃ t, ∀ j ≤ N, iteratedDeriv j σ t ≠ 0) ∧
    (∀ y, 0 < y → |σ y - 1| ≤ 1 / y) ∧ (∀ y, y < 0 → |σ y| ≤ 1 / |y|)

end Vocabulary

/-- **L1: Bauer and Kohler (2019), Theorem 3** (*Annals of Statistics* 47, pp. 2282–2283),
approximation of smooth generalized hierarchical interaction models by the networks `H^(l)`.

The statement is written from the paper; it is not copied from any Lean source. It is a
hypothesis that is *implied by* B&K Theorem 3: its inputs are at least B&K's, and its conclusion
is at most B&K's. In detail:

* Smoothness is stated with `iteratedFDeriv` and Lean's sup norms. This implies B&K's
  partial-derivative and Euclidean form with the same constants.
* Smoothness and the derivative bound (16) are asked of every function occurring in the model,
  the level-`0` function `f` and the composite functions `f_{j,k}` included, and each `g_k` is
  `L`-Lipschitz for the sup norm.
* `N`-admissibility (Definition 3, p. 2271) reads "all derivatives up to the order `N`" as the
  orders `0, …, N`.
* The conditions on the sequences `a_n`, `M_n`, and `η_n` are asked only from some `n₁` on. This is
  equivalent to the printed all-`n` form, by changing finitely many terms of the sequences.
* The constants `c₂₉` and `n₀` may depend on the sequences. The conclusion holds for `n ≥ n₀`.
* The weights have the printed size: the number of coefficients is
  `M* = C(d* + N, d*) (N + 1) (M_n + 1)^{d*}` and every coefficient, biases included, is bounded by
  `α = log n · M_n^{d* + p(2N+3) + 1} / η_n`, with `p = q + s`.
* The measure `ν` is a probability measure, and the exceptional set `E` is not required to be
  measurable; `ν E ≤ c η_n` is read for the outer measure.
* B&K's second conclusion, `|t(x)| ≤ c₃₀ a_n^q M_n^{d* + Np}`, is omitted. The proof of
  Proposition S.3.b does not use it.

The statement takes no universe parameter. Proved in
`Adversarial/NeuralApproximation/HierarchicalModel.lean` (`hierModelApproximation`). -/
def HierModelApproximation : Prop :=
  ∀ (d dstar K l q N : ℕ) (s C B : ℝ) (L : NNReal) (σ : ℝ → ℝ) (ν : Measure (Fin d → ℝ))
    (m : (Fin d → ℝ) → ℝ) (a : ℕ → ℝ) (M : ℕ → ℕ) (η : ℕ → ℝ),
    1 ≤ dstar → dstar ≤ d → 1 ≤ K → 0 < s → s ≤ 1 → 0 < C → 0 < L → q ≤ N →
    IsProbabilityMeasure ν → AdmissibleActivation N σ → HierModel dstar K q s C B L l m →
    (∃ n₁ : ℕ, MonotoneOn a (Set.Ici n₁) ∧ MonotoneOn M (Set.Ici n₁) ∧
      ∀ n ≥ n₁, 1 ≤ a n ∧ a n ≤ M n ∧ a n ^ (N + q + 3) ≤ (M n : ℝ) ^ ((q : ℝ) + s) ∧
        0 < η n ∧ η n ≤ 1) →
    ∀ c : ℝ, 0 < c → ∃ c₂₉ : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ∃ w : HierNetIdx ((dstar + N).choose dstar * (N + 1) * (M n + 1) ^ dstar) dstar d K l → ℝ,
        (∀ i, |w i| ≤
          Real.log n * (M n : ℝ) ^ ((dstar : ℝ) + ((q : ℝ) + s) * (2 * N + 3) + 1) / η n) ∧
        ∃ E : Set (Fin d → ℝ), ν E ≤ ENNReal.ofReal (c * η n) ∧
          ∀ x, (∀ v, |x v| ≤ a n) → x ∉ E →
            |hierNetEval σ l w x - m x| ≤ c₂₉ * a n ^ (N + q + 3) * (M n : ℝ) ^ (-((q : ℝ) + s))

/-- The zero function is a model at every level, so `HierModel` is not empty. -/
theorem hierModel_fun_zero {d : ℕ} (dstar K q : ℕ) {s C B : ℝ} (L : NNReal) (hC : 0 ≤ C)
    (hB : 0 ≤ B) (l : ℕ) : HierModel (d := d) dstar K q s C B L l fun _ => 0 := by
  have hs : ∀ {E : Type _} [NormedAddCommGroup E] [NormedSpace ℝ E],
      HolderSmooth q s C (fun _ : E => (0 : ℝ)) := fun {E} _ _ => by
    refine ⟨contDiff_const, fun x z => ?_⟩
    simp only [iteratedFDeriv_fun_zero, sub_self, norm_zero]
    exact mul_nonneg hC (Real.rpow_nonneg (norm_nonneg _) _)
  have hb : ∀ {E : Type _} [NormedAddCommGroup E] [NormedSpace ℝ E],
      DerivBounded q B (fun _ : E => (0 : ℝ)) := fun {E} _ _ j _ x => by
    simp only [iteratedFDeriv_fun_zero, norm_zero]
    exact hB
  induction l with
  | zero =>
    exact HierModel.zero _ (fun _ _ => 0) (fun _ => 0) hs hb (fun x => by simp)
  | succ l ih =>
    refine HierModel.succ l _ (fun _ _ => 0) (fun _ _ _ => 0) (fun _ => hs) (fun _ => hb)
      (fun _ => ?_) (fun _ _ => ih) (fun _ _ => hs) (fun _ _ => hb) (fun x => by simp)
    exact (LipschitzWith.const 0).weaken zero_le

/-- The logistic function is `0`-admissible, so `AdmissibleActivation` is not empty. -/
theorem admissibleActivation_sigmoid_zero : AdmissibleActivation 0 Real.sigmoid := by
  refine ⟨Real.sigmoid_monotone, ⟨1, lipschitzWith_sigmoid⟩,
    fun y => ⟨Real.sigmoid_nonneg y, Real.sigmoid_le_one y⟩,
    contDiff_sigmoid.of_le le_top, ?_, ⟨0, ?_⟩, ?_, ?_⟩
  · intro j hj
    interval_cases j
    · exact ⟨1, fun y => by
        rw [iteratedDeriv_zero, abs_of_nonneg (Real.sigmoid_nonneg y)]
        exact Real.sigmoid_le_one y⟩
    · refine ⟨1, fun y => ?_⟩
      rw [iteratedDeriv_one, Real.deriv_sigmoid, abs_le]
      have h0 := Real.sigmoid_pos y
      have h1 := Real.sigmoid_lt_one y
      constructor <;> nlinarith
  · intro j hj
    obtain rfl : j = 0 := Nat.le_zero.mp hj
    rw [iteratedDeriv_zero, Real.sigmoid_zero]
    norm_num
  · intro y hy
    have h : |Real.sigmoid y - 1| = (1 + Real.exp y)⁻¹ := by
      rw [abs_sub_comm, abs_of_nonneg (by linarith [Real.sigmoid_lt_one y]),
        ← Real.sigmoid_neg y, Real.sigmoid_def, neg_neg]
    rw [h, one_div]
    exact inv_anti₀ hy (by linarith [Real.add_one_le_exp y])
  · intro y hy
    have h : |Real.sigmoid y| = (1 + Real.exp (-y))⁻¹ := by
      rw [abs_of_nonneg (Real.sigmoid_nonneg y), Real.sigmoid_def]
    rw [h, one_div, abs_of_neg hy]
    exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp (-y)])

end Adversarial
