/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/

import Adversarial.NeuralApproximation.Taylor
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Data.Finsupp.Fin
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# The ridge representation of polynomials (Bauer and Kohler, Lemma 3 and (32))

Every real polynomial `p` in `d` variables of total degree at most `N` is a linear combination of
`C(d + N, d)` fixed ridge powers `(ℓⱼ₀ + ℓⱼ · x)^N`, whose coefficients lie in the box
`[-1/(d+1), 1/(d+1)]`, with weights bounded by `c₁₉ · absCoeffSum p`.

`polyIdx d N` is the set of exponents of total degree at most `N`; it has `C(d + N, d)` elements
(`card_polyIdx`). The powers of affine forms span the polynomials of degree at most `N` (a
separation argument with the multinomial theorem); a linearly independent subfamily of them has
exactly `C(d + N, d)` members, and rescaling each form puts its coefficients in the box.
-/

namespace Adversarial

open MvPolynomial

/-- The exponents of total degree at most `N` in `d` variables: tails of the exponents of total
degree exactly `N` in `d + 1` variables. -/
noncomputable def polyIdx (d N : ℕ) : Finset (Fin d →₀ ℕ) :=
  ((Finset.univ : Finset (Fin (d + 1))).finsuppAntidiag N).image Finsupp.tail

theorem mem_polyIdx {d N : ℕ} {μ : Fin d →₀ ℕ} : μ ∈ polyIdx d N ↔ μ.degree ≤ N := by
  simp only [polyIdx, Finset.mem_image, Finset.mem_finsuppAntidiag, Finset.subset_univ, and_true]
  constructor
  · rintro ⟨k, hk, rfl⟩
    rw [Finsupp.degree_eq_sum, ← hk, Fin.sum_univ_succ]
    simp only [Finsupp.tail_apply]
    omega
  · intro h
    refine ⟨Finsupp.cons (N - μ.degree) μ, ?_, Finsupp.tail_cons _ _⟩
    rw [Fin.sum_univ_succ, Finsupp.cons_zero]
    simp only [Finsupp.cons_succ]
    rw [← Finsupp.degree_eq_sum]
    omega

theorem card_polyIdx (d N : ℕ) : (polyIdx d N).card = (d + N).choose d := by
  rw [polyIdx, Finset.card_image_of_injOn, Finset.card_finsuppAntidiag_nat_eq_choose,
    Finset.card_univ, Fintype.card_fin, show d + 1 + N - 1 = d + N by omega,
    Nat.choose_symm_add]
  intro k hk k' hk' h
  rw [Finset.mem_coe, Finset.mem_finsuppAntidiag] at hk hk'
  have e1 := hk.1
  have e2 := hk'.1
  rw [Fin.sum_univ_succ] at e1 e2
  have hs : ∑ i : Fin d, k i.succ = ∑ i : Fin d, k' i.succ :=
    Finset.sum_congr rfl fun i _ => by
      simpa only [Finsupp.tail_apply] using DFunLike.congr_fun h i
  rw [← Finsupp.cons_tail k, ← Finsupp.cons_tail k', h]
  congr 1
  omega

/-- The `N`-th power of the affine form `α 0 + ∑ᵥ α (v + 1) Xᵥ`. -/
private noncomputable def ridgePow (d N : ℕ) (α : Fin (d + 1) → ℝ) : MvPolynomial (Fin d) ℝ :=
  (C (α 0) + ∑ v : Fin d, C (α v.succ) * X v) ^ N

private lemma eval_ridgePow {d N : ℕ} (α : Fin (d + 1) → ℝ) (x : Fin d → ℝ) :
    eval x (ridgePow d N α) = (α 0 + ∑ v : Fin d, α v.succ * x v) ^ N := by
  simp [ridgePow]

private lemma totalDegree_ridgePow_le {d N : ℕ} (α : Fin (d + 1) → ℝ) :
    (ridgePow d N α).totalDegree ≤ N := by
  refine (totalDegree_pow _ _).trans ?_
  suffices h : (C (α 0) + ∑ v : Fin d, C (α v.succ) * X v :
      MvPolynomial (Fin d) ℝ).totalDegree ≤ 1 by
    simpa using Nat.mul_le_mul_left N h
  refine (totalDegree_add _ _).trans (max_le (by simp) ?_)
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun v _ => ?_)
  refine (totalDegree_mul _ _).trans ?_
  simp

/-- The span of the monomials of total degree at most `N`. -/
private noncomputable def monoSpan (d N : ℕ) : Submodule ℝ (MvPolynomial (Fin d) ℝ) :=
  Submodule.span ℝ (Set.range fun μ : polyIdx d N => monomial (μ : Fin d →₀ ℕ) (1 : ℝ))

private lemma support_subset_polyIdx {d N : ℕ} {p : MvPolynomial (Fin d) ℝ}
    (h : p.totalDegree ≤ N) : p.support ⊆ polyIdx d N :=
  fun _ hμ => mem_polyIdx.mpr ((le_totalDegree hμ).trans h)

private lemma mem_monoSpan {d N : ℕ} {p : MvPolynomial (Fin d) ℝ} (h : p.totalDegree ≤ N) :
    p ∈ monoSpan d N := by
  rw [p.as_sum]
  refine Submodule.sum_mem _ fun μ hμ => ?_
  rw [show monomial μ (p.coeff μ) = p.coeff μ • monomial μ (1 : ℝ) by
    rw [smul_monomial, smul_eq_mul, mul_one]]
  exact Submodule.smul_mem _ _
    (Submodule.subset_span ⟨⟨μ, support_subset_polyIdx h hμ⟩, rfl⟩)

private lemma finrank_monoSpan (d N : ℕ) :
    Module.finrank ℝ (monoSpan d N) = (d + N).choose d := by
  rw [monoSpan, finrank_span_eq_card, Fintype.card_coe, card_polyIdx]
  exact (basisMonomials (Fin d) ℝ).linearIndependent.comp _ Subtype.val_injective

/-- The spanning lemma: every monomial of total degree at most `N` is a linear combination of
`N`-th powers of affine forms. -/
private lemma monomial_mem_span_ridgePow {d N : ℕ} {μ : Fin d →₀ ℕ} (hμ : μ.degree ≤ N) :
    monomial μ (1 : ℝ) ∈ Submodule.span ℝ (Set.range (ridgePow d N)) := by
  classical
  by_contra hnot
  obtain ⟨f, hf, hfS⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hnot inferInstance
  have hzero : ∀ α, f (ridgePow d N α) = 0 := fun α => by
    have h := Submodule.mem_map_of_mem (f := f) (Submodule.subset_span ⟨α, rfl⟩ :
      ridgePow d N α ∈ Submodule.span ℝ (Set.range (ridgePow d N)))
    rw [hfS] at h
    exact (Submodule.mem_bot ℝ).mp h
  obtain ⟨Z, hZ0, hZs⟩ : ∃ Z : Fin (d + 1) → MvPolynomial (Fin d) ℝ,
      Z 0 = 1 ∧ ∀ v, Z v.succ = X v := ⟨Fin.cons 1 X, rfl, fun _ => rfl⟩
  -- the multinomial expansion of a ridge power
  have hexp : ∀ α : Fin (d + 1) → ℝ, ridgePow d N α =
      ∑ k ∈ Finset.univ.piAntidiag N,
        ((Nat.multinomial Finset.univ k : ℝ) * ∏ i, α i ^ k i) • ∏ i, Z i ^ k i := by
    intro α
    have hform : (C (α 0) + ∑ v : Fin d, C (α v.succ) * X v : MvPolynomial (Fin d) ℝ) =
        ∑ i, C (α i) * Z i := by
      rw [Fin.sum_univ_succ, hZ0, mul_one]
      simp only [hZs]
    rw [ridgePow, hform, Finset.sum_pow_eq_sum_piAntidiag]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [MvPolynomial.smul_eq_C_mul]
    simp only [map_mul, map_natCast, map_prod, map_pow, mul_pow, Finset.prod_mul_distrib]
    ring
  -- the polynomial in the coefficients `α` that the functional produces
  have hf0 : ∀ α : Fin (d + 1) → ℝ, ∑ k ∈ Finset.univ.piAntidiag N,
      (Nat.multinomial Finset.univ k : ℝ) * f (∏ i, Z i ^ k i) * ∏ i, α i ^ k i = 0 := by
    intro α
    rw [← hzero α, hexp, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, smul_eq_mul]
    ring
  set Q : MvPolynomial (Fin (d + 1)) ℝ := ∑ k ∈ Finset.univ.piAntidiag N,
    monomial (Finsupp.equivFunOnFinite.symm k)
      ((Nat.multinomial Finset.univ k : ℝ) * f (∏ i, Z i ^ k i)) with hQdef
  have hQ : Q = 0 := MvPolynomial.funext fun α => by
    rw [map_zero, ← hf0 α, hQdef, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [eval_monomial, Finsupp.prod_pow]
    simp
  obtain ⟨k₀, hk0, hks⟩ : ∃ k₀ : Fin (d + 1) → ℕ, k₀ 0 = N - μ.degree ∧ ∀ v, k₀ v.succ = μ v :=
    ⟨Fin.cons (N - μ.degree) (fun v => μ v), rfl, fun _ => rfl⟩
  have hk₀ : k₀ ∈ Finset.univ.piAntidiag N := by
    rw [Finset.mem_piAntidiag]
    refine ⟨?_, fun i _ => Finset.mem_univ i⟩
    rw [Fin.sum_univ_succ, hk0]
    simp only [hks]
    rw [← Finsupp.degree_eq_sum]
    omega
  have hcoef := congrArg (fun q : MvPolynomial (Fin (d + 1)) ℝ =>
    q.coeff (Finsupp.equivFunOnFinite.symm k₀)) hQ
  simp only [hQdef, coeff_sum, AddMonoidAlgebra.coeff_zero] at hcoef
  simp only [coeff_monomial, EmbeddingLike.apply_eq_iff_eq, Finset.sum_ite_eq, hk₀,
    ite_true] at hcoef
  have hmono : ∏ i, Z i ^ k₀ i = monomial μ (1 : ℝ) := by
    rw [Fin.prod_univ_succ, hZ0, one_pow, one_mul, monomial_eq, C_1, one_mul, Finsupp.prod_pow]
    simp only [hZs, hks]
  rw [hmono] at hcoef
  exact hf ((mul_eq_zero.mp hcoef).resolve_left
    (Nat.cast_ne_zero.mpr (Nat.multinomial_pos _ _).ne'))

private lemma span_ridgePow (d N : ℕ) :
    Submodule.span ℝ (Set.range (ridgePow d N)) = monoSpan d N := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨α, rfl⟩
    exact mem_monoSpan (totalDegree_ridgePow_le α)
  · rw [monoSpan, Submodule.span_le]
    rintro _ ⟨μ, rfl⟩
    exact monomial_mem_span_ridgePow (mem_polyIdx.mp μ.2)

/-- Exactly `C(d + N, d)` ridge powers span the monomials of total degree at most `N`. -/
private lemma exists_ridgeForms (d N : ℕ) :
    ∃ a : Fin ((d + N).choose d) → Fin (d + 1) → ℝ,
      Submodule.span ℝ (Set.range (ridgePow d N ∘ a)) = monoSpan d N := by
  obtain ⟨κ, a, -, hspan, hli⟩ := exists_linearIndependent' ℝ (ridgePow d N)
  rw [span_ridgePow] at hspan
  have : Finite κ := hli.finite_of_le_span_finite _
    (Set.range fun μ : polyIdx d N => monomial (μ : Fin d →₀ ℕ) (1 : ℝ)) fun y hy => by
      have h := Submodule.subset_span (R := ℝ) hy
      rw [hspan] at h
      exact h
  let := Fintype.ofFinite κ
  have hcard : Fintype.card κ = (d + N).choose d := by
    rw [← finrank_span_eq_card hli, hspan, finrank_monoSpan]
  refine ⟨a ∘ (Fintype.equivFinOfCardEq hcard).symm, ?_⟩
  rw [← hspan]
  exact congrArg (Submodule.span ℝ) (EquivLike.range_comp (ridgePow d N ∘ a) _)

private lemma eval_eq_sum_polyIdx {d N : ℕ} {p : MvPolynomial (Fin d) ℝ}
    (hp : p.totalDegree ≤ N) (x : Fin d → ℝ) :
    eval x p = ∑ μ ∈ polyIdx d N, p.coeff μ * eval x (monomial μ (1 : ℝ)) := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum, Finset.sum_subset (support_subset_polyIdx hp)]
  · simp only [eval_monomial, one_mul]
  · intro μ _ hμ
    rw [notMem_support_iff.mp hμ, map_zero, map_zero]

/-- Bauer and Kohler's Lemma 3 with (32): `C(d + N, d)` ridge powers with coefficients in the box
`[-1/(d+1), 1/(d+1)]` represent every polynomial of total degree at most `N`, with weights at most
`c₁₉` times the coefficient size. -/
theorem exists_ridgeRep (d N : ℕ) :
    ∃ (ℓ : Fin ((d + N).choose d) → Fin (d + 1) → ℝ)
      (D : MvPolynomial (Fin d) ℝ → Fin ((d + N).choose d) → ℝ) (c₁₉ : ℝ),
      (∀ j v, |ℓ j v| ≤ 1 / ((d : ℝ) + 1)) ∧
      ∀ p : MvPolynomial (Fin d) ℝ, p.totalDegree ≤ N →
        (∀ x : Fin d → ℝ, MvPolynomial.eval x p =
          ∑ j, D p j * (ℓ j 0 + ∑ v : Fin d, ℓ j v.succ * x v) ^ N) ∧
        ∀ j, |D p j| ≤ c₁₉ * absCoeffSum p := by
  classical
  obtain ⟨a, ha⟩ := exists_ridgeForms d N
  -- the coordinates of each monomial in the ridge powers
  have hc : ∀ μ : Fin d →₀ ℕ, ∃ c : Fin ((d + N).choose d) → ℝ, μ ∈ polyIdx d N →
      ∑ j, c j • (ridgePow d N ∘ a) j = monomial μ (1 : ℝ) := by
    intro μ
    by_cases hμ : μ ∈ polyIdx d N
    · have hmem : monomial μ (1 : ℝ) ∈ Submodule.span ℝ (Set.range (ridgePow d N ∘ a)) := by
        rw [ha]
        exact Submodule.subset_span ⟨⟨μ, hμ⟩, rfl⟩
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hmem
      exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h => absurd h hμ⟩
  choose c hc using hc
  -- the scale factors
  set s : Fin ((d + N).choose d) → ℝ := fun j => 1 / (((d : ℝ) + 1) * (1 + ∑ w, |a j w|))
    with hsdef
  have hd : (0 : ℝ) < (d : ℝ) + 1 := by
    have := Nat.cast_nonneg (α := ℝ) d
    linarith
  have hB : ∀ j, (0 : ℝ) < 1 + ∑ w, |a j w| := fun j => by
    have := Finset.sum_nonneg fun w (_ : w ∈ Finset.univ) => abs_nonneg (a j w)
    linarith
  have hs : ∀ j, 0 < s j := fun j => div_pos one_pos (mul_pos hd (hB j))
  set Dm : (Fin d →₀ ℕ) → Fin ((d + N).choose d) → ℝ := fun μ j => c μ j * (s j)⁻¹ ^ N
    with hDmdef
  refine ⟨fun j v => s j * a j v, fun p j => ∑ μ ∈ polyIdx d N, p.coeff μ * Dm μ j,
    ∑ μ ∈ polyIdx d N, ∑ j, |Dm μ j|, ?_, ?_⟩
  · intro j v
    have hA : |a j v| ≤ 1 + ∑ w, |a j w| := by
      have := Finset.single_le_sum (f := fun w => |a j w|) (fun w _ => abs_nonneg _)
        (Finset.mem_univ v)
      linarith
    show |s j * a j v| ≤ 1 / ((d : ℝ) + 1)
    rw [abs_mul, abs_of_pos (hs j)]
    calc s j * |a j v| ≤ s j * (1 + ∑ w, |a j w|) := mul_le_mul_of_nonneg_left hA (hs j).le
      _ = 1 / ((d : ℝ) + 1) := by
        show 1 / (((d : ℝ) + 1) * (1 + ∑ w, |a j w|)) * (1 + ∑ w, |a j w|) = _
        rw [one_div, mul_inv, mul_assoc, inv_mul_cancel₀ (hB j).ne', mul_one, one_div]
  · intro p hp
    constructor
    · intro x
      set F : Fin ((d + N).choose d) → ℝ := fun j => a j 0 + ∑ v : Fin d, a j v.succ * x v
        with hFdef
      have hG : ∀ j, s j * a j 0 + ∑ v : Fin d, s j * a j v.succ * x v = s j * F j := by
        intro j
        rw [hFdef, mul_add, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun v _ => by ring
      have key : ∀ j, (s j)⁻¹ ^ N * (s j * F j) ^ N = F j ^ N := fun j => by
        rw [← mul_pow, ← mul_assoc, inv_mul_cancel₀ (hs j).ne', one_mul]
      have heval : ∀ μ ∈ polyIdx d N,
          eval x (monomial μ (1 : ℝ)) = ∑ j, c μ j * F j ^ N := by
        intro μ hμ
        rw [← hc μ hμ, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Function.comp_apply, smul_eval, eval_ridgePow]
      calc eval x p = ∑ μ ∈ polyIdx d N, p.coeff μ * eval x (monomial μ (1 : ℝ)) :=
            eval_eq_sum_polyIdx hp x
        _ = ∑ μ ∈ polyIdx d N, p.coeff μ * ∑ j, c μ j * F j ^ N :=
            Finset.sum_congr rfl fun μ hμ => by rw [heval μ hμ]
        _ = ∑ j, ∑ μ ∈ polyIdx d N, p.coeff μ * c μ j * F j ^ N := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun μ _ => by ring
        _ = ∑ j, (∑ μ ∈ polyIdx d N, p.coeff μ * Dm μ j) *
              (s j * a j 0 + ∑ v : Fin d, s j * a j v.succ * x v) ^ N := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [hG j, Finset.sum_mul]
            refine Finset.sum_congr rfl fun μ _ => ?_
            rw [← key j, hDmdef]
            ring
    · intro j
      have hDm : ∀ μ ∈ polyIdx d N, |Dm μ j| ≤ ∑ μ ∈ polyIdx d N, ∑ j, |Dm μ j| := by
        intro μ hμ
        exact (Finset.single_le_sum (f := fun j => |Dm μ j|) (fun j _ => abs_nonneg _)
          (Finset.mem_univ j)).trans
          (Finset.single_le_sum (f := fun μ => ∑ j, |Dm μ j|)
            (fun μ _ => Finset.sum_nonneg fun j _ => abs_nonneg _) hμ)
      have hsum : absCoeffSum p = ∑ μ ∈ polyIdx d N, |p.coeff μ| :=
        Finset.sum_subset (support_subset_polyIdx hp) fun μ _ hμ => by
          rw [notMem_support_iff.mp hμ, abs_zero]
      calc |∑ μ ∈ polyIdx d N, p.coeff μ * Dm μ j|
          ≤ ∑ μ ∈ polyIdx d N, |p.coeff μ * Dm μ j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ μ ∈ polyIdx d N, (∑ μ ∈ polyIdx d N, ∑ j, |Dm μ j|) * |p.coeff μ| :=
            Finset.sum_le_sum fun μ hμ => by
              rw [abs_mul, mul_comm]
              exact mul_le_mul_of_nonneg_right (hDm μ hμ) (abs_nonneg _)
        _ = (∑ μ ∈ polyIdx d N, ∑ j, |Dm μ j|) * absCoeffSum p := by
            rw [hsum, Finset.mul_sum]

end Adversarial
