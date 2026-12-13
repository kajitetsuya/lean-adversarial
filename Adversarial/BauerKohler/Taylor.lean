/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/

import Adversarial.External.BauerKohler
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# Taylor polynomials for Bauer and Kohler's Lemma 8

The coefficient size `absCoeffSum` of a real multivariate polynomial (the sum of the absolute
values of its coefficients) and its algebra, and the Taylor polynomial `taylorPoly q f x₀` of total
degree `q` of a function `f : (Fin d → ℝ) → ℝ` at `x₀`, written as an `MvPolynomial` in the
coordinates. `eval_taylorPoly` shows that it evaluates to the usual Taylor sum
`∑_{j ≤ q} D^j f(x₀)(x − x₀, …, x − x₀) / j!`.
-/

namespace Adversarial

open MvPolynomial
open scoped Nat

section CoeffSum

variable {ι : Type*}

/-- The sum of the absolute values of the coefficients. -/
noncomputable def absCoeffSum (p : MvPolynomial ι ℝ) : ℝ :=
  ∑ μ ∈ p.support, |p.coeff μ|

/-- `absCoeffSum` may be computed over any finite set containing the support. -/
private lemma absCoeffSum_eq_sum_of_subset (p : MvPolynomial ι ℝ) {s : Finset (ι →₀ ℕ)}
    (hs : p.support ⊆ s) : absCoeffSum p = ∑ μ ∈ s, |p.coeff μ| :=
  Finset.sum_subset hs fun μ _ hμ => by rw [notMem_support_iff.mp hμ, abs_zero]

private lemma absCoeffSum_monomial (m : ι →₀ ℕ) (c : ℝ) :
    absCoeffSum (monomial m c) = |c| := by
  classical
  rw [absCoeffSum_eq_sum_of_subset _ support_monomial_subset, Finset.sum_singleton]
  simp [coeff_monomial]

theorem absCoeffSum_nonneg (p : MvPolynomial ι ℝ) : 0 ≤ absCoeffSum p :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem abs_coeff_le_absCoeffSum (p : MvPolynomial ι ℝ) (μ : ι →₀ ℕ) :
    |p.coeff μ| ≤ absCoeffSum p := by
  classical
  rw [absCoeffSum_eq_sum_of_subset p (Finset.subset_union_left (s₂ := {μ}))]
  exact Finset.single_le_sum (f := fun ν => |p.coeff ν|) (fun _ _ => abs_nonneg _)
    (Finset.mem_union_right _ (Finset.mem_singleton_self μ))

theorem absCoeffSum_add_le (p r : MvPolynomial ι ℝ) :
    absCoeffSum (p + r) ≤ absCoeffSum p + absCoeffSum r := by
  classical
  have hp : p.support ⊆ p.support ∪ r.support := Finset.subset_union_left
  have hr : r.support ⊆ p.support ∪ r.support := Finset.subset_union_right
  rw [absCoeffSum_eq_sum_of_subset _ support_add, absCoeffSum_eq_sum_of_subset _ hp,
    absCoeffSum_eq_sum_of_subset _ hr, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun μ _ => by
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    exact abs_add_le _ _

theorem absCoeffSum_sum_le {α : Type*} (s : Finset α) (p : α → MvPolynomial ι ℝ) :
    absCoeffSum (∑ i ∈ s, p i) ≤ ∑ i ∈ s, absCoeffSum (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [absCoeffSum]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (absCoeffSum_add_le _ _).trans (add_le_add le_rfl ih)

theorem absCoeffSum_C_mul (c : ℝ) (p : MvPolynomial ι ℝ) :
    absCoeffSum (MvPolynomial.C c * p) = |c| * absCoeffSum p := by
  classical
  have hp : p.support ⊆ p.support ∪ (C c * p).support := Finset.subset_union_left
  have hq : (C c * p).support ⊆ p.support ∪ (C c * p).support := Finset.subset_union_right
  rw [absCoeffSum_eq_sum_of_subset _ hq, absCoeffSum_eq_sum_of_subset _ hp, Finset.mul_sum]
  exact Finset.sum_congr rfl fun μ _ => by rw [coeff_C_mul, abs_mul]

theorem absCoeffSum_mul_le (p r : MvPolynomial ι ℝ) :
    absCoeffSum (p * r) ≤ absCoeffSum p * absCoeffSum r := by
  conv_lhs => rw [as_sum p, as_sum r, Finset.sum_mul_sum]
  refine (absCoeffSum_sum_le _ _).trans ?_
  rw [absCoeffSum, absCoeffSum, Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun a _ => (absCoeffSum_sum_le _ _).trans_eq ?_
  exact Finset.sum_congr rfl fun b _ => by
    rw [monomial_mul_monomial, absCoeffSum_monomial, abs_mul]

theorem absCoeffSum_prod_le {α : Type*} (s : Finset α) (p : α → MvPolynomial ι ℝ) :
    absCoeffSum (∏ i ∈ s, p i) ≤ ∏ i ∈ s, absCoeffSum (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.prod_empty, ← C_1, C_apply, absCoeffSum_monomial, abs_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (absCoeffSum_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left ih (absCoeffSum_nonneg _))

theorem absCoeffSum_X_sub_C (v : ι) (c : ℝ) :
    absCoeffSum (MvPolynomial.X v - MvPolynomial.C c) ≤ 1 + |c| := by
  rw [sub_eq_add_neg, ← C_neg, C_apply, X]
  refine (absCoeffSum_add_le _ _).trans_eq ?_
  rw [absCoeffSum_monomial, absCoeffSum_monomial, abs_one, abs_neg]

end CoeffSum

section TaylorPoly

variable {d : ℕ}

/-- The Taylor polynomial of total degree `q` of `f` at `x₀` (B&K Lemma 8). -/
noncomputable def taylorPoly (q : ℕ) (f : (Fin d → ℝ) → ℝ) (x₀ : Fin d → ℝ) :
    MvPolynomial (Fin d) ℝ :=
  ∑ j ∈ Finset.range (q + 1), ∑ ι : Fin j → Fin d,
    MvPolynomial.C ((j ! : ℝ)⁻¹ * iteratedFDeriv ℝ j f x₀ (fun k => Pi.single (ι k) 1)) *
      ∏ k, (MvPolynomial.X (ι k) - MvPolynomial.C (x₀ (ι k)))

theorem taylorPoly_zero (f : (Fin d → ℝ) → ℝ) (x₀ : Fin d → ℝ) :
    taylorPoly 0 f x₀ = MvPolynomial.C (f x₀) := by
  simp [taylorPoly]

theorem eval_taylorPoly (q : ℕ) (f : (Fin d → ℝ) → ℝ) (x₀ x : Fin d → ℝ) :
    MvPolynomial.eval x (taylorPoly q f x₀) =
      ∑ j ∈ Finset.range (q + 1), (j ! : ℝ)⁻¹ * iteratedFDeriv ℝ j f x₀ (fun _ => x - x₀) := by
  classical
  simp only [taylorPoly, map_sum, map_mul, map_prod, eval_C, map_sub, eval_X]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hy : (fun _ : Fin j => x - x₀) =
      fun _ => ∑ v : Fin d, (x - x₀) v • (Pi.single v 1 : Fin d → ℝ) := by
    funext _
    conv_lhs => rw [← Finset.univ_sum_single (x - x₀)]
    exact Finset.sum_congr rfl fun v _ => by rw [← Pi.single_smul, smul_eq_mul, mul_one]
  rw [hy, ContinuousMultilinearMap.map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ι _ => ?_
  rw [ContinuousMultilinearMap.map_smul_univ, smul_eq_mul, mul_assoc, mul_comm (_ : ℝ) (∏ _, _)]
  simp only [Pi.sub_apply]

theorem totalDegree_taylorPoly_le (q : ℕ) (f : (Fin d → ℝ) → ℝ) (x₀ : Fin d → ℝ) :
    (taylorPoly q f x₀).totalDegree ≤ q := by
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun j hj => ?_)
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun ι _ => ?_)
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ k, (X (ι k) - C (x₀ (ι k)) : MvPolynomial (Fin d) ℝ).totalDegree
      ≤ ∑ _k : Fin j, 1 :=
        Finset.sum_le_sum fun k _ => (totalDegree_sub_C_le _ _).trans (totalDegree_X _).le
    _ = j := by simp
    _ ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)

/-- The derivatives of `f` along the line `t ↦ x₀ + t • h`. -/
private lemma iteratedDeriv_line {q : ℕ} {f : (Fin d → ℝ) → ℝ} (hf : ContDiff ℝ q f)
    (x₀ h : Fin d → ℝ) {j : ℕ} (hj : j ≤ q) (t : ℝ) :
    iteratedDeriv j (fun t : ℝ => f (x₀ + t • h)) t =
      iteratedFDeriv ℝ j f (x₀ + t • h) (fun _ => h) := by
  have hcomp : (fun t : ℝ => f (x₀ + t • h)) =
      (fun y => f (x₀ + y)) ∘ ContinuousLinearMap.toSpanSingleton ℝ h := by
    funext t
    simp [ContinuousLinearMap.toSpanSingleton_apply]
  have hg : ContDiff ℝ q (fun y => f (x₀ + y)) := hf.comp (contDiff_const.add contDiff_id)
  rw [iteratedDeriv_eq_iteratedFDeriv, hcomp,
    ContinuousLinearMap.iteratedFDeriv_comp_right _ hg _ (by exact_mod_cast hj),
    ContinuousMultilinearMap.compContinuousLinearMap_apply, iteratedFDeriv_comp_add_left]
  simp [ContinuousLinearMap.toSpanSingleton_apply]

/-- B&K Lemma 8: Taylor's theorem with a Hölder remainder. -/
theorem abs_sub_eval_taylorPoly_le {q : ℕ} {s C : ℝ} {f : (Fin d → ℝ) → ℝ} (hs : 0 ≤ s)
    (hf : External.PCSmooth q s C f) (x₀ x : Fin d → ℝ) :
    |f x - MvPolynomial.eval x (taylorPoly q f x₀)| ≤
      C / (q ! : ℝ) * ‖x - x₀‖ ^ ((q : ℝ) + s) := by
  cases q with
  | zero =>
    rw [taylorPoly_zero, eval_C, Nat.factorial_zero, Nat.cast_one, div_one, Nat.cast_zero,
      zero_add]
    have h := hf.2 x x₀
    rwa [iteratedFDeriv_zero_eq_comp, Function.comp_apply, Function.comp_apply,
      ← LinearIsometryEquiv.map_sub, LinearIsometryEquiv.norm_map, Real.norm_eq_abs] at h
  | succ n =>
    set h := x - x₀ with hh
    set g : ℝ → ℝ := fun t => f (x₀ + t • h) with hg
    have hcd : ContDiff ℝ (n + 1) g :=
      hf.1.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
    obtain ⟨τ, hτ, hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (f := g) (x₀ := 0)
      (x := 1) (n := n) zero_ne_one hcd.contDiffOn
    rw [Set.uIoo_of_le zero_le_one] at hτ
    rw [iteratedDeriv_line hf.1 x₀ h le_rfl τ] at hrem
    have htay : taylorWithinEval g n (Set.uIcc 0 1) 0 1 =
        ∑ k ∈ Finset.range (n + 1), (k ! : ℝ)⁻¹ * iteratedFDeriv ℝ k f x₀ (fun _ => h) := by
      rw [taylor_within_apply]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkn : k ≤ n + 1 := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans n.le_succ
      have hk' : ((k : ℕ) : WithTop ℕ∞) ≤ ((n + 1 : ℕ) : WithTop ℕ∞) := by exact_mod_cast hkn
      rw [iteratedDerivWithin_eq_iteratedFDerivWithin,
        iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_uIcc zero_ne_one)
          ((hcd.of_le hk').contDiffAt) Set.left_mem_uIcc,
        ← iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_line hf.1 x₀ h hkn 0]
      simp
    have h1 : f x = g 1 := by simp [hg, hh]
    have hdiff : f x - MvPolynomial.eval x (taylorPoly (n + 1) f x₀) =
        ((n + 1)! : ℝ)⁻¹ * (iteratedFDeriv ℝ (n + 1) f (x₀ + τ • h) -
          iteratedFDeriv ℝ (n + 1) f x₀) (fun _ => h) := by
      rw [eval_taylorPoly, Finset.sum_range_succ, ← hh, ← htay, h1, sub_apply]
      linear_combination hrem
    have key : C * ‖τ • h‖ ^ s ≤ C * ‖h‖ ^ s := by
      rcases eq_or_ne h 0 with h0 | h0
      · rw [h0, smul_zero]
      · have hpos : 0 < ‖h‖ ^ s := Real.rpow_pos_of_pos (norm_pos_iff.mpr h0) s
        have hC : 0 ≤ C := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hf.2 x x₀)) hpos
        refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) ?_ hs) hC
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hτ.1]
        exact mul_le_of_le_one_left (norm_nonneg _) hτ.2.le
    have hH : ‖iteratedFDeriv ℝ (n + 1) f (x₀ + τ • h) - iteratedFDeriv ℝ (n + 1) f x₀‖ ≤
        C * ‖h‖ ^ s := (hf.2 _ _).trans (by rw [add_sub_cancel_left]; exact key)
    have hM := (iteratedFDeriv ℝ (n + 1) f (x₀ + τ • h) -
      iteratedFDeriv ℝ (n + 1) f x₀).le_opNorm (fun _ => h)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hM
    have hq : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hpow : ‖h‖ ^ (((n + 1 : ℕ) : ℝ) + s) = ‖h‖ ^ s * ‖h‖ ^ (n + 1) := by
      rw [add_comm, Real.rpow_add' (norm_nonneg _) (by linarith), Real.rpow_natCast]
    have hfac : (0 : ℝ) ≤ ((n + 1)! : ℝ)⁻¹ := by positivity
    rw [hdiff, abs_mul, abs_of_nonneg hfac, ← Real.norm_eq_abs, hpow]
    calc ((n + 1)! : ℝ)⁻¹ * ‖(iteratedFDeriv ℝ (n + 1) f (x₀ + τ • h) -
          iteratedFDeriv ℝ (n + 1) f x₀) (fun _ => h)‖
        ≤ ((n + 1)! : ℝ)⁻¹ * ((C * ‖h‖ ^ s) * ‖h‖ ^ (n + 1)) :=
          mul_le_mul_of_nonneg_left (hM.trans
            (mul_le_mul_of_nonneg_right hH (pow_nonneg (norm_nonneg _) _))) hfac
      _ = C / ((n + 1)! : ℝ) * (‖h‖ ^ s * ‖h‖ ^ (n + 1)) := by ring

/-- B&K (39): the coefficient size of the Taylor polynomial at a point of the cube `[-a, a]^d`. -/
theorem absCoeffSum_taylorPoly_le {q : ℕ} {B a : ℝ} {f : (Fin d → ℝ) → ℝ}
    (hfb : External.DerivBounded q B f) (ha : 1 ≤ a) {x₀ : Fin d → ℝ}
    (hx₀ : ∀ v, |x₀ v| ≤ a) :
    absCoeffSum (taylorPoly q f x₀) ≤ (q + 1) * (2 * (d + 1)) ^ q * B * a ^ q := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (hfb 0 (Nat.zero_le q) x₀)
  have hterm : ∀ j ∈ Finset.range (q + 1), ∀ ι : Fin j → Fin d,
      absCoeffSum (MvPolynomial.C ((j ! : ℝ)⁻¹ *
          iteratedFDeriv ℝ j f x₀ (fun k => Pi.single (ι k) 1)) *
        ∏ k, (MvPolynomial.X (ι k) - MvPolynomial.C (x₀ (ι k)))) ≤ B * (2 * a) ^ j := by
    intro j hj ι
    have hc : |(j ! : ℝ)⁻¹ * iteratedFDeriv ℝ j f x₀ (fun k => Pi.single (ι k) 1)| ≤ B := by
      have hop := (iteratedFDeriv ℝ j f x₀).le_opNorm
        (fun k => (Pi.single (ι k) 1 : Fin d → ℝ))
      simp only [Pi.norm_single, norm_one, Finset.prod_const_one, mul_one] at hop
      have hfac : (j ! : ℝ)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr j.factorial_ne_zero)
      rw [abs_mul, abs_of_pos (by positivity), ← Real.norm_eq_abs]
      calc (j ! : ℝ)⁻¹ * ‖iteratedFDeriv ℝ j f x₀ (fun k => Pi.single (ι k) 1)‖
          ≤ 1 * ‖iteratedFDeriv ℝ j f x₀‖ := mul_le_mul hfac hop (norm_nonneg _) zero_le_one
        _ ≤ B := by
          rw [one_mul]
          exact hfb j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) x₀
    have hp : absCoeffSum (∏ k, (MvPolynomial.X (ι k) - MvPolynomial.C (x₀ (ι k)))) ≤
        (2 * a) ^ j := by
      refine (absCoeffSum_prod_le _ _).trans ?_
      calc ∏ k, absCoeffSum (X (ι k) - C (x₀ (ι k)) : MvPolynomial (Fin d) ℝ)
          ≤ ∏ _k : Fin j, (2 * a) :=
            Finset.prod_le_prod₀ (fun k _ => absCoeffSum_nonneg _) fun k _ =>
              (absCoeffSum_X_sub_C _ _).trans (by linarith [hx₀ (ι k)])
        _ = (2 * a) ^ j := by simp
    rw [absCoeffSum_C_mul]
    exact mul_le_mul hc hp (absCoeffSum_nonneg _) hB
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hbase : 1 ≤ 2 * ((d : ℝ) + 1) * a :=
    one_le_mul_of_one_le_of_one_le (by linarith) ha
  have hle : 2 * (d : ℝ) * a ≤ 2 * ((d : ℝ) + 1) * a :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  unfold taylorPoly
  refine le_trans (absCoeffSum_sum_le _ _) (le_trans (Finset.sum_le_sum fun j hj =>
    le_trans (absCoeffSum_sum_le _ _) (Finset.sum_le_sum fun ι _ => hterm j hj ι)) ?_)
  calc ∑ j ∈ Finset.range (q + 1), ∑ _ι : Fin j → Fin d, B * (2 * a) ^ j
      = ∑ j ∈ Finset.range (q + 1), B * (2 * (d : ℝ) * a) ^ j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
        simp only [mul_pow]
        ring
    _ ≤ ∑ _j ∈ Finset.range (q + 1), B * (2 * ((d : ℝ) + 1) * a) ^ q :=
        Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
          ((pow_le_pow_left₀ (by positivity) hle j).trans
            (pow_le_pow_right₀ hbase (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))) hB
    _ = (q + 1) * (2 * (d + 1)) ^ q * B * a ^ q := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_pow]
        push_cast
        ring

end TaylorPoly

end Adversarial
