/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/

import Adversarial.NeuralApproximation.HierarchicalModel
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Tactic.ComputeDegree
import Mathlib.Topology.Algebra.Polynomial

/-!
# The logistic function is `N`-admissible

`admissibleActivation_sigmoid`: the logistic function `Λ` is `N`-admissible (B&K Definition 3, p.
2271) for every `N`. Its derivatives are polynomials in `Λ`: `Λ^{(j)} = P_j ∘ Λ` with `P_0 = X` and
`P_{j+1} = P_j' · X(1 − X)`. Since `Λ` takes values in `[0, 1]`, every derivative is bounded by
the maximum of `|P_j|` on `[0, 1]`. `P_j` has degree `j + 1`, so it is not zero and has finitely
many roots; a point `u ∈ (0, 1)` outside the roots of `P_0, …, P_N` is `Λ t` for some `t`, and
all derivatives of orders `0, …, N` are nonzero at that `t`.

`Setting.exists_mem_nnSieve_sigmoid_discDistSq_oracle_le`: Proposition S.3.b for the logistic
activation, with no admissibility hypothesis.
-/

namespace Adversarial

open Polynomial

/-- The polynomials `P_j` with `Λ^{(j)} = P_j ∘ Λ`: `P_0 = X`, `P_{j+1} = P_j' · X(1 − X)`. -/
private noncomputable def sigPoly : ℕ → ℝ[X]
  | 0 => X
  | j + 1 => derivative (sigPoly j) * (X * (1 - X))

/-- `Λ^{(j)} = P_j ∘ Λ`. -/
private lemma iteratedDeriv_sigmoid (j : ℕ) :
    iteratedDeriv j Real.sigmoid = fun y => (sigPoly j).eval (Real.sigmoid y) := by
  induction j with
  | zero =>
    funext y
    simp [sigPoly]
  | succ j ih =>
    rw [iteratedDeriv_succ, ih]
    funext y
    have h := ((sigPoly j).hasDerivAt (Real.sigmoid y)).comp y (Real.hasDerivAt_sigmoid y)
    refine h.deriv.trans ?_
    simp only [sigPoly, eval_mul, eval_X, eval_sub, eval_one]

/-- `P_j` has degree `j + 1`. -/
private lemma natDegree_sigPoly (j : ℕ) : (sigPoly j).natDegree = j + 1 := by
  induction j with
  | zero => simp [sigPoly]
  | succ j ih =>
    have hX : (X * (1 - X) : ℝ[X]).natDegree = 2 := by compute_degree!
    have hX0 : (X * (1 - X) : ℝ[X]) ≠ 0 := fun h => by
      rw [h, natDegree_zero] at hX
      omega
    have hD0 : derivative (sigPoly j) ≠ 0 := fun h => by
      rw [derivative_eq_zero, ih] at h
      omega
    rw [sigPoly, natDegree_mul hD0 hX0, natDegree_derivative, ih, hX]
    omega

private lemma sigPoly_ne_zero (j : ℕ) : sigPoly j ≠ 0 := fun h => by
  have h' := natDegree_sigPoly j
  rw [h, natDegree_zero] at h'
  omega

/-- Every derivative of `Λ` is bounded: `|P_j(Λ y)| ≤ max_{[0, 1]} |P_j|`. -/
private lemma exists_bound_iteratedDeriv_sigmoid (j : ℕ) :
    ∃ B, ∀ y, |iteratedDeriv j Real.sigmoid y| ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (f := fun u => (sigPoly j).eval u) (sigPoly j).continuous.continuousOn
  refine ⟨B, fun y => ?_⟩
  have h := hB _ ⟨Real.sigmoid_nonneg y, Real.sigmoid_le_one y⟩
  rw [Real.norm_eq_abs] at h
  rw [iteratedDeriv_sigmoid]
  exact h

/-- One `t` at which the derivatives of orders `0, …, N` are all nonzero: `Λ t = u` for a
`u ∈ (0, 1)` that is not a root of any of `P_0, …, P_N`. -/
private lemma exists_iteratedDeriv_sigmoid_ne_zero (N : ℕ) :
    ∃ t, ∀ j ≤ N, iteratedDeriv j Real.sigmoid t ≠ 0 := by
  obtain ⟨u, hu, huS⟩ := (Set.Ioo_infinite (by norm_num : (0 : ℝ) < 1)).exists_notMem_finset
    ((Finset.range (N + 1)).biUnion fun j => (sigPoly j).roots.toFinset)
  rw [← Real.range_sigmoid] at hu
  obtain ⟨t, rfl⟩ := hu
  refine ⟨t, fun j hj h => huS ?_⟩
  rw [iteratedDeriv_sigmoid] at h
  exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr (by omega),
    Multiset.mem_toFinset.mpr ((mem_roots (sigPoly_ne_zero j)).mpr h)⟩

/-- The logistic function is `N`-admissible for every `N`. -/
theorem admissibleActivation_sigmoid (N : ℕ) : AdmissibleActivation N Real.sigmoid := by
  obtain ⟨h1, h2, h3, -, -, -, h7, h8⟩ := admissibleActivation_sigmoid_zero
  exact ⟨h1, h2, h3, contDiff_sigmoid.of_le le_top,
    fun j _ => exists_bound_iteratedDeriv_sigmoid j, exists_iteratedDeriv_sigmoid_ne_zero N,
    h7, h8⟩

universe u

namespace Setting

variable {Ω : Type u} {𝒵 Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒵] {d : ℕ}

open Filter

/-- **Proposition S.3.b for the logistic activation**: `exists_mem_nnSieve_discDistSq_oracle_le`
with `σ = Λ`, whose admissibility is `admissibleActivation_sigmoid`. -/
theorem exists_mem_nnSieve_sigmoid_discDistSq_oracle_le
    (S : Setting Ω (Fin d → ℝ) 𝒵 Θ) (θ : Θ) (htail : SubexpTails (S.P₀ + S.model θ))
    {q dstar K l : ℕ} {s C B : ℝ} {L : NNReal}
    (hd1 : 1 ≤ dstar) (hd : dstar ≤ d) (hK : 1 ≤ K) (hs0 : 0 < s) (hs1 : s ≤ 1) (hC : 0 < C)
    (hL : 0 < L) {m : (Fin d → ℝ) → ℝ}
    (hm : HierModel dstar K q s C B L l m)
    (hDm : S.oracle θ =ᵐ[S.P₀ + S.model θ] fun x => Real.sigmoid (m x)) :
    ∃ c : ℝ, ∀ᶠ n in atTop, ∃ D ∈ nnSieve Real.sigmoid (nnWidth (q + s) q dstar n) dstar d K l
        (nnWeightBound (q + s) q dstar n),
      discDistSq (S.P₀ + S.model θ) D (S.oracle θ) ≤
        ENNReal.ofReal ((c * nnRate (q + s) q dstar n) ^ 2) :=
  exists_mem_nnSieve_discDistSq_oracle_le S θ htail hd1 hd hK hs0 hs1 hC hL
    (admissibleActivation_sigmoid q) hm
    hDm

end Setting

end Adversarial
