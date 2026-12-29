/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/

import Adversarial.HierNet
import Adversarial.NeuralApproximation.Defs
import Adversarial.NeuralApproximation.PolynomialNetwork

/-!
# Networks on cubes (Bauer and Kohler, Lemmas 6 and 7)

Bauer and Kohler, Supplement A, pp. 14-19.
- Lemma 6 (`exists_cubeIndNet`): a one-layer `σ`-network with `2d` nodes is small on the inner
  part of a cube and close to `1` or more off a neighbourhood of it. For a cube
  `∏ᵥ [loᵥ, loᵥ + h]`, `cubeInner lo h δ` is the cube shrunk by `δ` and `cubeOuter lo h δ` is
  the complement of the cube enlarged by `δ`; points in the strip between them get no claim.
- Lemma 7 (`exists_localPolyNet`): for a polynomial `P`, a network in
  `F_{C(d+N,d)(N+1), d, d}` with `μ₀ = 0` and weights bounded by type (`TwoLayerBounded`). Its error
  is `c₂₂ · absCoeffSum P · a^(N+3) · M^(−p)` on `cubeInner` ∩ [−a,a]^d, and its size is
  `c₂₃ · absCoeffSum P · M^(−d−2p)` on `cubeOuter`.

`TwoLayerBounded` bounds the coefficients of `F_{M*,d*,e,α}` by type (`μ`, `λ`, `θ`).
-/

namespace Adversarial

/-- The coefficients of `F_{M*,d*,e,α}` bounded by type: `μ` by `bμ`, `λ` by `bl`, `θ` by
`bθ`. -/
def TwoLayerBounded {M dstar e : ℕ} (w : TwoLayerIdx M dstar e → ℝ) (bμ bl bθ : ℝ) : Prop :=
  (∀ i, |w (.mu i)| ≤ bμ) ∧ |w .mu0| ≤ bμ ∧ (∀ i j, |w (.lam i j)| ≤ bl) ∧
    (∀ i, |w (.lam0 i)| ≤ bl) ∧ (∀ i j v, |w (.th i j v)| ≤ bθ) ∧
    ∀ i j, |w (.th0 i j)| ≤ bθ

/-- Bounds by type give the bound `max bμ (max bl bθ)` on every coefficient. -/
theorem TwoLayerBounded.abs_le {M dstar e : ℕ} {w : TwoLayerIdx M dstar e → ℝ} {bμ bl bθ : ℝ}
    (h : TwoLayerBounded w bμ bl bθ) (i : TwoLayerIdx M dstar e) : |w i| ≤ max bμ (max bl bθ) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have hμ : bμ ≤ max bμ (max bl bθ) := le_max_left _ _
  have hl : bl ≤ max bμ (max bl bθ) := (le_max_left _ _).trans (le_max_right _ _)
  have hθ : bθ ≤ max bμ (max bl bθ) := (le_max_right _ _).trans (le_max_right _ _)
  cases i with
  | mu i => exact (h1 i).trans hμ
  | mu0 => exact h2.trans hμ
  | lam i j => exact (h3 i j).trans hl
  | lam0 i => exact (h4 i).trans hl
  | th i j v => exact (h5 i j v).trans hθ
  | th0 i j => exact (h6 i j).trans hθ

/-- The cube `∏ᵥ [loᵥ, loᵥ + h]` shrunk by `δ`. -/
def cubeInner {d : ℕ} (lo : Fin d → ℝ) (h δ : ℝ) : Set (Fin d → ℝ) :=
  {x | ∀ v, lo v + δ ≤ x v ∧ x v ≤ lo v + h - δ}

/-- The complement of the cube `∏ᵥ [loᵥ, loᵥ + h]` enlarged by `δ`. -/
def cubeOuter {d : ℕ} (lo : Fin d → ℝ) (h δ : ℝ) : Set (Fin d → ℝ) :=
  {x | ∃ v, x v ≤ lo v - δ ∨ lo v + h + δ ≤ x v}

/-- Lower tail of an admissible `σ`: `σ y ≤ ε` for `y ≤ -1/ε`. -/
private lemma sigma_le_of_le_neg {N : ℕ} {σ : ℝ → ℝ} (hσ : AdmissibleActivation N σ) {ε y : ℝ}
    (hε : 0 < ε) (hy : y ≤ -(1 / ε)) : σ y ≤ ε := by
  have hε' : 0 < 1 / ε := one_div_pos.2 hε
  have hy0 : y < 0 := by linarith
  have ht := hσ.2.2.2.2.2.2.2 y hy0
  have hm := mul_le_mul_of_nonneg_left (show 1 / ε ≤ -y by linarith) hε.le
  rw [mul_one_div_cancel hε.ne'] at hm
  have hq : 1 / |y| ≤ ε := by
    rw [abs_of_neg hy0, div_le_iff₀ (by linarith)]
    linarith
  linarith [le_abs_self (σ y)]

/-- Upper tail of an admissible `σ`: `1 - ε ≤ σ y` for `1/ε ≤ y`. -/
private lemma one_sub_le_sigma {N : ℕ} {σ : ℝ → ℝ} (hσ : AdmissibleActivation N σ) {ε y : ℝ}
    (hε : 0 < ε) (hy : 1 / ε ≤ y) : 1 - ε ≤ σ y := by
  have hε' : 0 < 1 / ε := one_div_pos.2 hε
  have hy0 : 0 < y := by linarith
  have ht := hσ.2.2.2.2.2.2.1 y hy0
  have hm := mul_le_mul_of_nonneg_left hy hε.le
  rw [mul_one_div_cancel hε.ne'] at hm
  have hq : 1 / y ≤ ε := by
    rw [div_le_iff₀ hy0]
    linarith
  linarith [neg_abs_le (σ y - 1)]

/-- **B&K Lemma 6, cubes.** For an `N`-admissible `σ`, the `2d`-node network
`∑ₗ σ(⟨uₗ, x⟩ + u₀ₗ)` is at most `2dε` on `cubeInner lo h δ` and at least `1 - ε` on
`cubeOuter lo h δ`, with weights at most `1/(εδ)` and biases at most `(‖lo‖ + |h|)/(εδ)`. -/
theorem exists_cubeIndNet {d N : ℕ} {σ : ℝ → ℝ} (hσ : AdmissibleActivation N σ)
    (lo : Fin d → ℝ) (h : ℝ) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ (u : Fin (2 * d) → Fin d → ℝ) (u₀ : Fin (2 * d) → ℝ),
      (∀ l v, |u l v| ≤ 1 / (ε * δ)) ∧ (∀ l, |u₀ l| ≤ (‖lo‖ + |h|) / (ε * δ)) ∧
      (∀ x ∈ cubeInner lo h δ, ∑ l, σ (∑ v, u l v * x v + u₀ l) ≤ 2 * d * ε) ∧
      ∀ x ∈ cubeOuter lo h δ, 1 - ε ≤ ∑ l, σ (∑ v, u l v * x v + u₀ l) := by
  obtain ⟨c, hc_def⟩ : ∃ c : ℝ, c = 1 / (ε * δ) := ⟨_, rfl⟩
  have hc : 0 < c := by rw [hc_def]; exact one_div_pos.2 (mul_pos hε hδ)
  have hcδ : c * δ = 1 / ε := by rw [hc_def]; field_simp
  have hσ0 : ∀ y, 0 ≤ σ y := fun y => (hσ.2.2.1 y).1
  let e : Fin d ⊕ Fin d ≃ Fin (2 * d) := finSumFinEquiv.trans (finCongr (two_mul d).symm)
  let U : Fin d ⊕ Fin d → Fin d → ℝ :=
    Sum.elim (fun v w => if w = v then -c else 0) (fun v w => if w = v then c else 0)
  let U₀ : Fin d ⊕ Fin d → ℝ := Sum.elim (fun v => c * lo v) (fun v => -(c * (lo v + h)))
  have hA : ∀ x : Fin d → ℝ, ∀ s, ∑ w, U s w * x w + U₀ s =
      Sum.elim (fun v => c * (lo v - x v)) (fun v => c * (x v - (lo v + h))) s := by
    intro x s
    cases s with
    | inl v => simp [U, U₀, ite_mul]; ring
    | inr v => simp [U, U₀, ite_mul]; ring
  have hsum : ∀ x : Fin d → ℝ,
      ∑ l, σ (∑ v, U (e.symm l) v * x v + U₀ (e.symm l)) =
        ∑ v, σ (c * (lo v - x v)) + ∑ v, σ (c * (x v - (lo v + h))) := by
    intro x
    rw [e.symm.sum_comp (fun s => σ (∑ v, U s v * x v + U₀ s)), Fintype.sum_sum_type]
    simp only [hA, Sum.elim_inl, Sum.elim_inr]
  refine ⟨fun l => U (e.symm l), fun l => U₀ (e.symm l), ?_, ?_, ?_, ?_⟩
  · intro l v
    rw [← hc_def]
    show |U (e.symm l) v| ≤ c
    generalize e.symm l = s
    cases s with
    | inl w =>
      simp only [U, Sum.elim_inl]
      split_ifs <;> simp [abs_of_pos hc, hc.le]
    | inr w =>
      simp only [U, Sum.elim_inr]
      split_ifs <;> simp [abs_of_pos hc, hc.le]
  · intro l
    rw [show (‖lo‖ + |h|) / (ε * δ) = c * (‖lo‖ + |h|) by rw [hc_def]; ring]
    have hlo : ∀ v, |lo v| ≤ ‖lo‖ := fun v => by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm lo v
    show |U₀ (e.symm l)| ≤ c * (‖lo‖ + |h|)
    generalize e.symm l = s
    cases s with
    | inl v =>
      simp only [U₀, Sum.elim_inl, abs_mul, abs_of_pos hc]
      exact mul_le_mul_of_nonneg_left (by linarith [hlo v, abs_nonneg h]) hc.le
    | inr v =>
      simp only [U₀, Sum.elim_inr, abs_neg, abs_mul, abs_of_pos hc]
      exact mul_le_mul_of_nonneg_left (by linarith [hlo v, abs_add_le (lo v) h]) hc.le
  · intro x hx
    rw [hsum x]
    have h1 : ∀ v, σ (c * (lo v - x v)) ≤ ε := fun v => by
      refine sigma_le_of_le_neg hσ hε ?_
      have := mul_le_mul_of_nonneg_left (show lo v - x v ≤ -δ by linarith [(hx v).1]) hc.le
      rw [mul_neg, hcδ] at this
      exact this
    have h2 : ∀ v, σ (c * (x v - (lo v + h))) ≤ ε := fun v => by
      refine sigma_le_of_le_neg hσ hε ?_
      have := mul_le_mul_of_nonneg_left
        (show x v - (lo v + h) ≤ -δ by linarith [(hx v).2]) hc.le
      rw [mul_neg, hcδ] at this
      exact this
    have s1 := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => h1 v
    have s2 := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => h2 v
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at s1 s2
    linarith
  · intro x hx
    rw [hsum x]
    obtain ⟨v, hv | hv⟩ := hx
    · have hy : 1 / ε ≤ c * (lo v - x v) := by
        rw [← hcδ]
        exact mul_le_mul_of_nonneg_left (by linarith) hc.le
      have h1 := one_sub_le_sigma hσ hε hy
      have s1 : σ (c * (lo v - x v)) ≤ ∑ w, σ (c * (lo w - x w)) :=
        Finset.single_le_sum (f := fun w => σ (c * (lo w - x w))) (fun w _ => hσ0 _)
          (Finset.mem_univ v)
      have s2 : 0 ≤ ∑ w, σ (c * (x w - (lo w + h))) := Finset.sum_nonneg fun w _ => hσ0 _
      linarith
    · have hy : 1 / ε ≤ c * (x v - (lo v + h)) := by
        rw [← hcδ]
        exact mul_le_mul_of_nonneg_left (by linarith) hc.le
      have h1 := one_sub_le_sigma hσ hε hy
      have s1 : σ (c * (x v - (lo v + h))) ≤ ∑ w, σ (c * (x w - (lo w + h))) :=
        Finset.single_le_sum (f := fun w => σ (c * (x w - (lo w + h)))) (fun w _ => hσ0 _)
          (Finset.mem_univ v)
      have s2 : 0 ≤ ∑ w, σ (c * (lo w - x w)) := Finset.sum_nonneg fun w _ => hσ0 _
      linarith

/-! ### Lemma 7: the localized polynomial network -/

/-- The identity sub-network: B&K Lemma 4 with `N = 1`, two neurons with outer weights at most
`c₁₅ R` and inner weights at most `1 / R`. The error is multiplied by `N`: for `N = 0` the weights
are zero and no approximation is claimed (item 48 of `docs/Deviations.md`). -/
private lemma exists_idNet {N : ℕ} {σ : ℝ → ℝ} (hσ : AdmissibleActivation N σ) {t : ℝ}
    (ht : ∀ j ≤ N, iteratedDeriv j σ t ≠ 0) :
    ∃ c₁₅ c₁₆ : ℝ, 0 ≤ c₁₅ ∧ 0 ≤ c₁₆ ∧ ∀ R : ℝ, 0 < R → ∃ β γ : Fin 2 → ℝ,
      (∀ k, |β k| ≤ c₁₅ * R) ∧ (∀ k, |γ k| ≤ 1 / R) ∧
      ∀ y : ℝ, (N : ℝ) * |∑ k, β k * σ (γ k * y + t) - y| ≤ N * (c₁₆ * y ^ 2 / R) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · refine ⟨0, 0, le_rfl, le_rfl, fun R hR => ⟨0, 0, fun k => by simp, fun k => ?_,
      fun y => by simp⟩⟩
    simp only [Pi.zero_apply, abs_zero]
    exact (one_div_pos.2 hR).le
  · obtain ⟨c₁₅, c₁₆, h⟩ := exists_powNet (AdmissibleActivation.mono hσ hN) (ht 1 hN)
    refine ⟨max c₁₅ 0, max c₁₆ 0, le_max_right _ _, le_max_right _ _, fun R hR => ?_⟩
    obtain ⟨β, γ, hβ, hγ, herr⟩ := h R hR
    refine ⟨β, γ, fun k => ?_, fun k => ?_, fun y => ?_⟩
    · have := hβ k
      rw [pow_one] at this
      exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hR.le)
    · have := hγ k
      rwa [Nat.cast_one] at this
    · have h1 := herr y
      rw [pow_one, show |y| ^ (Nat.succ 0 + 1) = y ^ 2 from sq_abs y] at h1
      have h2 : c₁₆ * y ^ 2 / R ≤ max c₁₆ 0 * y ^ 2 / R :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg y)) hR.le
      exact mul_le_mul_of_nonneg_left (h1.trans h2) (Nat.cast_nonneg N)

/-- Inner index of the localized network: identity neurons, then cube neurons. -/
private def idxJ (d : ℕ) : Fin (2 * d) ⊕ Fin (2 * d) ≃ Fin (4 * d) :=
  finSumFinEquiv.trans (finCongr (by omega))

/-- Identity neurons: two per coordinate. -/
private def idxI (d : ℕ) : Fin 2 × Fin d ≃ Fin (2 * d) := finProdFinEquiv

/-- The weights of the localized network: outer `μᵢ = bᵢ`, `μ₀ = 0`; middle `Aᵢᵥ βₖ` for the
identity neuron `(k, v)`, `-B` for each cube neuron, `λᵢ₀ = A₀ᵢ`; inner `γₖ` on coordinate `v`
with bias `t` for the identity neuron `(k, v)`, and `u`, `u₀` for the cube neurons. -/
private noncomputable def locW {K d : ℕ} (b A₀ : Fin K → ℝ) (A : Fin K → Fin d → ℝ)
    (β γ : Fin 2 → ℝ) (t B : ℝ) (u : Fin (2 * d) → Fin d → ℝ) (u₀ : Fin (2 * d) → ℝ) :
    TwoLayerIdx K d d → ℝ
  | .mu i => b i
  | .mu0 => 0
  | .lam i j => Sum.elim (fun l => A i ((idxI d).symm l).2 * β ((idxI d).symm l).1)
      (fun _ => -B) ((idxJ d).symm j)
  | .lam0 i => A₀ i
  | .th _ j v => Sum.elim
      (fun l => if v = ((idxI d).symm l).2 then γ ((idxI d).symm l).1 else 0)
      (fun l => u l v) ((idxJ d).symm j)
  | .th0 _ j => Sum.elim (fun _ => t) u₀ ((idxJ d).symm j)

/-- The localized network in closed form. -/
private lemma twoLayerEval_locW {K d : ℕ} (σ : ℝ → ℝ) (b A₀ : Fin K → ℝ) (A : Fin K → Fin d → ℝ)
    (β γ : Fin 2 → ℝ) (t B : ℝ) (u : Fin (2 * d) → Fin d → ℝ) (u₀ : Fin (2 * d) → ℝ)
    (x : Fin d → ℝ) :
    twoLayerEval σ (locW b A₀ A β γ t B u u₀) x =
      ∑ i, b i * σ (∑ v, A i v * ∑ k, β k * σ (γ k * x v + t) + A₀ i -
        B * ∑ l, σ (∑ v, u l v * x v + u₀ l)) := by
  simp only [twoLayerEval, locW, add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hid : ∑ l : Fin (2 * d), A i ((idxI d).symm l).2 * β ((idxI d).symm l).1 *
      σ (∑ w, (if w = ((idxI d).symm l).2 then γ ((idxI d).symm l).1 else 0) * x w + t) =
      ∑ v, A i v * ∑ k, β k * σ (γ k * x v + t) := by
    rw [← (idxI d).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Equiv.symm_apply_apply, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
    ring
  have hcube : ∑ l : Fin (2 * d), -B * σ (∑ w, u l w * x w + u₀ l) =
      -(B * ∑ l, σ (∑ v, u l v * x v + u₀ l)) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    simp only [neg_mul]
  rw [← (idxJ d).sum_comp, Fintype.sum_sum_type]
  simp only [Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]
  rw [hid, hcube]
  congr 2
  ring

/-- Bounds by type for `locW`, with `B = Md R^(N+2)` and the cube neurons' `ε = 1/(Md R^(2N+3))`. -/
private lemma locW_twoLayerBounded {K d N : ℕ} {c₁₅ c₂₀ S R Md t h δ : ℝ} {lo : Fin d → ℝ}
    (hc₁₅ : 0 ≤ c₁₅) (hc₂₀ : 0 ≤ c₂₀) (hS : 0 ≤ S) (hR : 1 ≤ R) (hMd : 1 ≤ Md) (hδ : 0 < δ)
    {b A₀ : Fin K → ℝ} {A : Fin K → Fin d → ℝ} {β γ : Fin 2 → ℝ}
    {u : Fin (2 * d) → Fin d → ℝ} {u₀ : Fin (2 * d) → ℝ}
    (hb : ∀ i, |b i| ≤ c₂₀ * S * R ^ N) (hA : ∀ i v, |A i v| ≤ N / R)
    (hA₀ : ∀ i, |A₀ i - t| ≤ N / R) (hβ : ∀ k, |β k| ≤ c₁₅ * R ^ (N + 1))
    (hγ : ∀ k, |γ k| ≤ 1 / R ^ (N + 1))
    (hu : ∀ l v, |u l v| ≤ 1 / (1 / (Md * R ^ (2 * N + 3)) * δ))
    (hu₀ : ∀ l, |u₀ l| ≤ (‖lo‖ + |h|) / (1 / (Md * R ^ (2 * N + 3)) * δ)) :
    TwoLayerBounded (locW b A₀ A β γ t (Md * R ^ (N + 2)) u u₀) (c₂₀ * S * R ^ N)
      ((1 + |t| + N + N * c₁₅) * (Md * R ^ (N + 2)))
      ((1 + |t| + N + N * c₁₅) * (1 + ‖lo‖ + |h|) * (1 + 1 / δ) * (Md * R ^ (2 * N + 3))) := by
  have hR0 : 0 < R := by linarith
  have hMd0 : 0 < Md := by linarith
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hNc : 0 ≤ (N : ℝ) * c₁₅ := mul_nonneg hN0 hc₁₅
  have hlh : 0 ≤ ‖lo‖ + |h| := add_nonneg (norm_nonneg _) (abs_nonneg _)
  have hδ' : 0 < 1 / δ := one_div_pos.2 hδ
  -- the scales
  have hRN : 1 ≤ R ^ N := one_le_pow₀ hR
  have hRB : R ^ N ≤ Md * R ^ (N + 2) :=
    (pow_le_pow_right₀ hR (by omega)).trans (le_mul_of_one_le_left (by positivity) hMd)
  have hB1 : 1 ≤ Md * R ^ (N + 2) := hRN.trans hRB
  have hE1 : 1 ≤ Md * R ^ (2 * N + 3) :=
    (one_le_pow₀ hR).trans (le_mul_of_one_le_left (by positivity) hMd)
  -- the constant `c₂₅`
  have hc1 : 1 ≤ 1 + |t| + N + N * c₁₅ := by linarith [abs_nonneg t]
  have hct : |t| + N ≤ 1 + |t| + N + N * c₁₅ := by linarith
  have hcN : N * c₁₅ ≤ 1 + |t| + N + N * c₁₅ := by linarith [abs_nonneg t]
  -- the factor `(1 + ‖lo‖ + |h|)(1 + 1/δ)`
  have hX1 : 1 ≤ (1 + ‖lo‖ + |h|) * (1 + 1 / δ) :=
    one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
  have hXδ : (‖lo‖ + |h|) / δ ≤ (1 + ‖lo‖ + |h|) * (1 + 1 / δ) := by
    have : (1 + ‖lo‖ + |h|) * (1 + 1 / δ) = (1 + ‖lo‖ + |h|) + 1 / δ + (‖lo‖ + |h|) / δ := by
      ring
    rw [this]
    linarith
  have hXδ1 : 1 / δ ≤ (1 + ‖lo‖ + |h|) * (1 + 1 / δ) := by
    have : (1 + ‖lo‖ + |h|) * (1 + 1 / δ) = (1 + ‖lo‖ + |h|) + 1 / δ + (‖lo‖ + |h|) / δ := by
      ring
    have : 0 ≤ (‖lo‖ + |h|) / δ := div_nonneg hlh hδ.le
    linarith
  set c := 1 + |t| + N + N * c₁₅ with hc
  set X := (1 + ‖lo‖ + |h|) * (1 + 1 / δ) with hX
  set E := Md * R ^ (2 * N + 3) with hE
  have hE0 : 0 < E := by linarith
  have hXE : 1 ≤ X * E := one_le_mul_of_one_le_of_one_le hX1 hE1
  have hXE0 : 0 ≤ X * E := by linarith
  have hG : c ≤ c * X * E :=
    (le_mul_of_one_le_right (by linarith) hXE).trans_eq (mul_assoc _ _ _).symm
  have hXform : c * (1 + ‖lo‖ + |h|) * (1 + 1 / δ) * E = c * X * E := by
    rw [hX]
    ring
  have hGu : 1 / (1 / E * δ) ≤ c * X * E := by
    have h1 : 1 / (1 / E * δ) = 1 / δ * E := by field_simp
    have h2 : 1 / δ * E ≤ X * E := mul_le_mul_of_nonneg_right hXδ1 hE0.le
    have h3 : X * E ≤ c * X * E :=
      (le_mul_of_one_le_left hXE0 hc1).trans_eq (mul_assoc _ _ _).symm
    rw [h1]
    linarith
  have hGu₀ : (‖lo‖ + |h|) / (1 / E * δ) ≤ c * X * E := by
    have h1 : (‖lo‖ + |h|) / (1 / E * δ) = (‖lo‖ + |h|) / δ * E := by field_simp
    have h2 : (‖lo‖ + |h|) / δ * E ≤ X * E := mul_le_mul_of_nonneg_right hXδ hE0.le
    have h3 : X * E ≤ c * X * E :=
      (le_mul_of_one_le_left hXE0 hc1).trans_eq (mul_assoc _ _ _).symm
    rw [h1]
    linarith
  unfold TwoLayerBounded
  rw [hXform]
  refine ⟨fun i => hb i, ?_, fun i j => ?_, fun i => ?_, fun i j v => ?_, fun i j => ?_⟩
  · simp only [locW, abs_zero]
    positivity
  · simp only [locW]
    generalize (idxJ d).symm j = s
    cases s with
    | inl l =>
      simp only [Sum.elim_inl, abs_mul]
      have h1 : |A i ((idxI d).symm l).2| * |β ((idxI d).symm l).1| ≤
          N / R * (c₁₅ * R ^ (N + 1)) :=
        mul_le_mul (hA _ _) (hβ _) (abs_nonneg _) (div_nonneg hN0 hR0.le)
      have h2 : (N : ℝ) / R * (c₁₅ * R ^ (N + 1)) = N * c₁₅ * R ^ N := by
        field_simp
        ring
      have h3 : N * c₁₅ * R ^ N ≤ c * (Md * R ^ (N + 2)) :=
        mul_le_mul hcN hRB (by positivity) (by linarith)
      linarith
    | inr l =>
      simp only [Sum.elim_inr, abs_neg, abs_of_pos (by linarith : (0 : ℝ) < Md * R ^ (N + 2))]
      exact le_mul_of_one_le_left (by linarith) hc1
  · simp only [locW]
    have h1 : |A₀ i| ≤ |A₀ i - t| + |t| := by
      simpa using abs_add_le (A₀ i - t) t
    have h2 : (N : ℝ) / R ≤ N := div_le_self hN0 hR
    have h3 : c ≤ c * (Md * R ^ (N + 2)) := le_mul_of_one_le_right (by linarith) hB1
    linarith [hA₀ i]
  · simp only [locW]
    generalize (idxJ d).symm j = s
    cases s with
    | inl l =>
      simp only [Sum.elim_inl]
      split_ifs
      · have h1 : 1 / R ^ (N + 1) ≤ 1 := by
          rw [div_le_one (by positivity)]
          exact one_le_pow₀ hR
        linarith [hγ ((idxI d).symm l).1]
      · simp only [abs_zero]
        linarith
    | inr l =>
      simp only [Sum.elim_inr]
      exact (hu l v).trans hGu
  · simp only [locW]
    generalize (idxJ d).symm j = s
    cases s with
    | inl l =>
      simp only [Sum.elim_inl]
      linarith
    | inr l =>
      simp only [Sum.elim_inr]
      exact (hu₀ l).trans hGu₀

/-- The generic interior step: replacing each `xᵥ` by `Iᵥ` and subtracting `C ∈ [0, eC]` moves
each outer argument by at most `d eA + eC`. -/
private lemma interior_core {K d : ℕ} {σ : ℝ → ℝ} {L : ℝ}
    (hL : ∀ y z, |σ y - σ z| ≤ L * |y - z|) (hL0 : 0 ≤ L) (b A₀ : Fin K → ℝ)
    (A : Fin K → Fin d → ℝ) (x I : Fin d → ℝ) (C : ℝ) {bb eA eC : ℝ}
    (hb : ∀ i, |b i| ≤ bb) (hAI : ∀ i v, |A i v * (I v - x v)| ≤ eA)
    (hC : 0 ≤ C) (hCe : C ≤ eC) :
    |∑ i, b i * σ (∑ v, A i v * I v + A₀ i - C) - ∑ i, b i * σ (∑ v, A i v * x v + A₀ i)| ≤
      K * (bb * (L * (d * eA + eC))) := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hi : ∀ i, |b i * σ (∑ v, A i v * I v + A₀ i - C) - b i * σ (∑ v, A i v * x v + A₀ i)| ≤
      bb * (L * (d * eA + eC)) := by
    intro i
    rw [← mul_sub, abs_mul]
    have he : (∑ v, A i v * I v + A₀ i - C) - (∑ v, A i v * x v + A₀ i) =
        ∑ v, A i v * (I v - x v) - C := by
      simp only [mul_sub, Finset.sum_sub_distrib]
      ring
    have h2 : |∑ v, A i v * (I v - x v)| ≤ d * eA := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum fun v _ => hAI i v).trans (le_of_eq ?_)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h3 := abs_sub (∑ v, A i v * (I v - x v)) C
    rw [abs_of_nonneg hC] at h3
    have h1 : |(∑ v, A i v * I v + A₀ i - C) - (∑ v, A i v * x v + A₀ i)| ≤ d * eA + eC := by
      rw [he]
      linarith
    have h4 := (hL (∑ v, A i v * I v + A₀ i - C) (∑ v, A i v * x v + A₀ i)).trans
      (mul_le_mul_of_nonneg_left h1 hL0)
    exact mul_le_mul (hb i) h4 (abs_nonneg _) ((abs_nonneg _).trans (hb i))
  refine (Finset.sum_le_sum fun i _ => hi i).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Interior estimate (Supplement A pp. 16–17): the cube neurons, the identity approximations, and
the error of `exists_polyNet`, each at most a constant times `S a^(N+3) / R`. -/
private lemma interior_bound {K d N : ℕ} {σ : ℝ → ℝ} {L c₁₆ c₁₇ c₂₀ S R Md a Q Cs t : ℝ}
    (hL : ∀ y z, |σ y - σ z| ≤ L * |y - z|) (hL0 : 0 ≤ L) (hc₁₆ : 0 ≤ c₁₆)
    (hc₂₀ : 0 ≤ c₂₀) (hS : 0 ≤ S) (hR : 1 ≤ R) (hMd : 1 ≤ Md) (ha : 1 ≤ a)
    {b A₀ : Fin K → ℝ} {A : Fin K → Fin d → ℝ} {β γ : Fin 2 → ℝ} {x : Fin d → ℝ}
    (hb : ∀ i, |b i| ≤ c₂₀ * S * R ^ N) (hA : ∀ i v, |A i v| ≤ N / R)
    (hid : ∀ y, (N : ℝ) * |∑ k, β k * σ (γ k * y + t) - y| ≤ N * (c₁₆ * y ^ 2 / R ^ (N + 1)))
    (hx : ∀ v, |x v| ≤ a)
    (hP : |∑ i, b i * σ (∑ v, A i v * x v + A₀ i) - Q| ≤ c₁₇ * S * a ^ (N + 1) / R)
    (hCs0 : 0 ≤ Cs) (hCs : Cs ≤ 2 * d * (1 / (Md * R ^ (2 * N + 3)))) :
    |∑ i, b i * σ (∑ v, A i v * ∑ k, β k * σ (γ k * x v + t) + A₀ i -
        Md * R ^ (N + 2) * Cs) - Q| ≤
      (K * c₂₀ * L * d * (N * c₁₆ + 2) + max c₁₇ 0) * S * a ^ (N + 3) * R⁻¹ := by
  have hR0 : 0 < R := by linarith
  have hMd0 : 0 < Md := by linarith
  have ha0 : 0 < a := by linarith
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  -- the identity approximations
  have hAI : ∀ i v, |A i v * (∑ k, β k * σ (γ k * x v + t) - x v)| ≤
      c₁₆ * N * a ^ 2 / R ^ (N + 2) := by
    intro i v
    have h1 : |A i v| * |∑ k, β k * σ (γ k * x v + t) - x v| ≤
        N / R * |∑ k, β k * σ (γ k * x v + t) - x v| :=
      mul_le_mul_of_nonneg_right (hA i v) (abs_nonneg _)
    have h2 : x v ^ 2 ≤ a ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hx v) 2
    have h3 : (N : ℝ) * |∑ k, β k * σ (γ k * x v + t) - x v| ≤
        N * (c₁₆ * a ^ 2 / R ^ (N + 1)) :=
      (hid (x v)).trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left h2 hc₁₆) (by positivity)) hN0)
    have h4 : (N : ℝ) / R * |∑ k, β k * σ (γ k * x v + t) - x v| =
        N * |∑ k, β k * σ (γ k * x v + t) - x v| / R := by
      ring
    have h5 : (N : ℝ) * (c₁₆ * a ^ 2 / R ^ (N + 1)) / R = c₁₆ * N * a ^ 2 / R ^ (N + 2) := by
      field_simp
      ring
    rw [abs_mul]
    calc |A i v| * |∑ k, β k * σ (γ k * x v + t) - x v|
        ≤ N / R * |∑ k, β k * σ (γ k * x v + t) - x v| := h1
      _ = N * |∑ k, β k * σ (γ k * x v + t) - x v| / R := h4
      _ ≤ N * (c₁₆ * a ^ 2 / R ^ (N + 1)) / R := div_le_div_of_nonneg_right h3 hR0.le
      _ = c₁₆ * N * a ^ 2 / R ^ (N + 2) := h5
  -- the cube neurons
  have hC : Md * R ^ (N + 2) * Cs ≤ 2 * d / R ^ (N + 1) := by
    calc Md * R ^ (N + 2) * Cs ≤ Md * R ^ (N + 2) * (2 * d * (1 / (Md * R ^ (2 * N + 3)))) :=
          mul_le_mul_of_nonneg_left hCs (by positivity)
      _ = 2 * d / R ^ (N + 1) := by
          field_simp
          ring
  have hcore := interior_core hL hL0 b A₀ A x (fun v => ∑ k, β k * σ (γ k * x v + t))
    (Md * R ^ (N + 2) * Cs) hb hAI (by positivity) hC
  -- the algebra
  have hpow : a ^ 2 ≤ a ^ (N + 3) := pow_le_pow_right₀ ha (by omega)
  have hpow1 : 1 ≤ a ^ (N + 3) := one_le_pow₀ ha
  have hRinv : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR
  have heq : (K : ℝ) * (c₂₀ * S * R ^ N * (L * (d * (c₁₆ * N * a ^ 2 / R ^ (N + 2)) +
      2 * d / R ^ (N + 1)))) =
      K * c₂₀ * S * L * d * ((c₁₆ * N * (a ^ 2 * R⁻¹) + 2) * R⁻¹) := by
    field_simp
    ring
  have hk : c₁₆ * N * (a ^ 2 * R⁻¹) + 2 ≤ (N * c₁₆ + 2) * a ^ (N + 3) := by
    have h1 : a ^ 2 * R⁻¹ ≤ a ^ (N + 3) :=
      (mul_le_of_le_one_right (by positivity) hRinv).trans hpow
    have h2 : c₁₆ * N * (a ^ 2 * R⁻¹) ≤ c₁₆ * N * a ^ (N + 3) :=
      mul_le_mul_of_nonneg_left h1 (mul_nonneg hc₁₆ hN0)
    have h3 : (N * c₁₆ + 2) * a ^ (N + 3) = c₁₆ * N * a ^ (N + 3) + 2 * a ^ (N + 3) := by ring
    linarith
  have hT1 : (K : ℝ) * (c₂₀ * S * R ^ N * (L * (d * (c₁₆ * N * a ^ 2 / R ^ (N + 2)) +
      2 * d / R ^ (N + 1)))) ≤ K * c₂₀ * L * d * (N * c₁₆ + 2) * S * a ^ (N + 3) * R⁻¹ := by
    rw [heq]
    have hK : 0 ≤ (K : ℝ) * c₂₀ * S * L * d := by positivity
    calc (K : ℝ) * c₂₀ * S * L * d * ((c₁₆ * N * (a ^ 2 * R⁻¹) + 2) * R⁻¹)
        ≤ K * c₂₀ * S * L * d * (((N * c₁₆ + 2) * a ^ (N + 3)) * R⁻¹) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hk (by positivity)) hK
      _ = K * c₂₀ * L * d * (N * c₁₆ + 2) * S * a ^ (N + 3) * R⁻¹ := by ring
  have hT2 : c₁₇ * S * a ^ (N + 1) / R ≤ max c₁₇ 0 * S * a ^ (N + 3) * R⁻¹ := by
    have h1 : c₁₇ * S * a ^ (N + 1) ≤ max c₁₇ 0 * S * a ^ (N + 1) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hS)
        (by positivity)
    have h2 : max c₁₇ 0 * S * a ^ (N + 1) ≤ max c₁₇ 0 * S * a ^ (N + 3) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha (by omega))
        (mul_nonneg (le_max_right _ _) hS)
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (h1.trans h2) (by positivity)
  calc _ ≤ |∑ i, b i * σ (∑ v, A i v * ∑ k, β k * σ (γ k * x v + t) + A₀ i -
          Md * R ^ (N + 2) * Cs) - ∑ i, b i * σ (∑ v, A i v * x v + A₀ i)| +
        |∑ i, b i * σ (∑ v, A i v * x v + A₀ i) - Q| := abs_sub_le _ _ _
    _ ≤ K * c₂₀ * L * d * (N * c₁₆ + 2) * S * a ^ (N + 3) * R⁻¹ +
        max c₁₇ 0 * S * a ^ (N + 3) * R⁻¹ := add_le_add (hcore.trans hT1) (hP.trans hT2)
    _ = _ := by ring

/-- Exterior estimate (Supplement A p. 17): each identity sub-network is at most `Σₖ|βₖ|`, so each
outer argument is at most `-B/2`, and each outer `σ` at most `2/B`. -/
private lemma exterior_bound {K d N : ℕ} {σ : ℝ → ℝ} (hσ : AdmissibleActivation N σ)
    {c₁₅ c₂₀ S R Md t Cs : ℝ} (hR : 1 ≤ R) (hMd : 1 ≤ Md)
    (hRM : 2 * (2 * d * N * c₁₅ + |t| + N + 1) ≤ R ^ 2)
    {b A₀ : Fin K → ℝ} {A : Fin K → Fin d → ℝ} {β γ : Fin 2 → ℝ} {x : Fin d → ℝ}
    (hb : ∀ i, |b i| ≤ c₂₀ * S * R ^ N) (hA : ∀ i v, |A i v| ≤ N / R)
    (hA₀ : ∀ i, |A₀ i - t| ≤ N / R) (hβ : ∀ k, |β k| ≤ c₁₅ * R ^ (N + 1))
    (hCs : 1 - 1 / (Md * R ^ (2 * N + 3)) ≤ Cs) :
    |∑ i, b i * σ (∑ v, A i v * ∑ k, β k * σ (γ k * x v + t) + A₀ i -
        Md * R ^ (N + 2) * Cs)| ≤ 2 * K * c₂₀ * S * (Md * R ^ 2)⁻¹ := by
  have hR0 : 0 < R := by linarith
  have hMd0 : 0 < Md := by linarith
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hσ01 : ∀ y, 0 ≤ σ y ∧ σ y ≤ 1 := fun y => hσ.2.2.1 y
  have hRN : 1 ≤ R ^ N := one_le_pow₀ hR
  -- each identity sub-network is at most `Σₖ|βₖ|`
  have hI : ∀ y, |∑ k, β k * σ (γ k * y + t)| ≤ 2 * (c₁₅ * R ^ (N + 1)) := by
    intro y
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hk : ∀ k, |β k * σ (γ k * y + t)| ≤ c₁₅ * R ^ (N + 1) := fun k => by
      rw [abs_mul, abs_of_nonneg (hσ01 _).1]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hσ01 _).2).trans (hβ k)
    refine (Finset.sum_le_sum fun k _ => hk k).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have hAI : ∀ i, ∑ v, A i v * ∑ k, β k * σ (γ k * x v + t) ≤ 2 * d * N * c₁₅ * R ^ N := by
    intro i
    refine (le_abs_self _).trans ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
    have hv : ∀ v, |A i v * ∑ k, β k * σ (γ k * x v + t)| ≤
        N / R * (2 * (c₁₅ * R ^ (N + 1))) := fun v => by
      rw [abs_mul]
      exact mul_le_mul (hA i v) (hI _) (abs_nonneg _) (div_nonneg hN0 hR0.le)
    refine (Finset.sum_le_sum fun v _ => hv v).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  have hA₀' : ∀ i, A₀ i ≤ |t| + N := fun i => by
    have h1 := le_abs_self (A₀ i - t)
    have h2 : (N : ℝ) / R ≤ N := div_le_self hN0 hR
    linarith [hA₀ i, le_abs_self t]
  -- the cube neurons
  have hBC : Md * R ^ (N + 2) - 1 ≤ Md * R ^ (N + 2) * Cs := by
    have h1 := mul_le_mul_of_nonneg_left hCs (by positivity : (0 : ℝ) ≤ Md * R ^ (N + 2))
    have h2 : Md * R ^ (N + 2) * (1 - 1 / (Md * R ^ (2 * N + 3))) =
        Md * R ^ (N + 2) - 1 / R ^ (N + 1) := by
      field_simp
      ring
    have h3 : 1 / R ^ (N + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact one_le_pow₀ hR
    linarith
  -- `M₀`: the constants are at most `B / 2`
  have hconst : 2 * d * N * c₁₅ * R ^ N + |t| + N + 1 ≤ Md * R ^ (N + 2) / 2 := by
    have h1 : |t| + N + 1 ≤ (|t| + N + 1) * R ^ N :=
      le_mul_of_one_le_right (by positivity) hRN
    have h2 : 2 * (2 * d * N * c₁₅ + |t| + N + 1) * R ^ N ≤ R ^ 2 * R ^ N :=
      mul_le_mul_of_nonneg_right hRM (by positivity)
    have h3 : R ^ 2 * R ^ N ≤ Md * R ^ (N + 2) := by
      rw [← pow_add, add_comm]
      exact le_mul_of_one_le_left (by positivity) hMd
    have h4 : 2 * d * N * c₁₅ * R ^ N + (|t| + N + 1) * R ^ N =
        (2 * d * N * c₁₅ + |t| + N + 1) * R ^ N := by ring
    linarith
  have harg : ∀ i, ∑ v, A i v * ∑ k, β k * σ (γ k * x v + t) + A₀ i - Md * R ^ (N + 2) * Cs ≤
      -(1 / (2 / (Md * R ^ (N + 2)))) := by
    intro i
    rw [one_div_div]
    linarith [hAI i, hA₀' i]
  have hσi : ∀ i, σ (∑ v, A i v * ∑ k, β k * σ (γ k * x v + t) + A₀ i -
      Md * R ^ (N + 2) * Cs) ≤ 2 / (Md * R ^ (N + 2)) := fun i =>
    sigma_le_of_le_neg hσ (by positivity) (harg i)
  have hi : ∀ i, |b i * σ (∑ v, A i v * ∑ k, β k * σ (γ k * x v + t) + A₀ i -
      Md * R ^ (N + 2) * Cs)| ≤ c₂₀ * S * R ^ N * (2 / (Md * R ^ (N + 2))) := fun i => by
    rw [abs_mul, abs_of_nonneg (hσ01 _).1]
    exact mul_le_mul (hb i) (hσi i) (hσ01 _).1 ((abs_nonneg _).trans (hb i))
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => hi i).trans
    (le_of_eq ?_))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

/-- **B&K Lemma 7, cubes.** Let `σ` be `N`-admissible with `σ^(j)(t) ≠ 0` for `j ≤ N`, and
`p > 0`. For `M ≥ M₀` and a polynomial `P` of total degree at most `N`, a network of the shape
`F_{C(d+N,d)(N+1), d, d}` with zero outer bias approximates `P` on `cubeInner lo h δ ∩ [-a, a]^d`
within `c₂₂ · absCoeffSum P · a^(N+3) M^(-p)` and is at most `c₂₃ · absCoeffSum P · M^(-d-2p)` on
`cubeOuter lo h δ`. Its weights are bounded by type (item 48 of `docs/Deviations.md`).
The constants depend on `d, N, σ, t, p` only.

The network takes the `Σᵢ bᵢ σ(Aᵢ·x + A₀ᵢ)` of `exists_polyNet` (`R = M^p`), replaces each
`xᵥ` inside by Lemma 4's two-neuron identity (`R^(N+1)`), and subtracts `B = M^(d+p(N+2))` times
the cube indicator of `exists_cubeIndNet` (`ε = M^(-d-p(2N+3))`). -/
theorem exists_localPolyNet {d N : ℕ} {σ : ℝ → ℝ}
    (hσ : AdmissibleActivation N σ) {t : ℝ} (ht : ∀ j ≤ N, iteratedDeriv j σ t ≠ 0)
    {p : ℝ} (hp : 0 < p) :
    ∃ c₂₀ c₂₂ c₂₃ c₂₅ : ℝ, ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → ∀ a : ℝ, 1 ≤ a →
      ∀ P : MvPolynomial (Fin d) ℝ, P.totalDegree ≤ N →
      ∀ (lo : Fin d → ℝ) (h δ : ℝ), 0 < δ →
      ∃ w : TwoLayerIdx ((d + N).choose d * (N + 1)) d d → ℝ, w .mu0 = 0 ∧
        TwoLayerBounded w (c₂₀ * absCoeffSum P * (M : ℝ) ^ ((N : ℝ) * p))
          (c₂₅ * (M : ℝ) ^ ((d : ℝ) + p * (N + 2)))
          (c₂₅ * (1 + ‖lo‖ + |h|) * (1 + 1 / δ) * (M : ℝ) ^ ((d : ℝ) + p * (2 * N + 3))) ∧
        (∀ x ∈ cubeInner lo h δ, (∀ v, |x v| ≤ a) →
          |twoLayerEval σ w x - MvPolynomial.eval x P| ≤
            c₂₂ * absCoeffSum P * a ^ (N + 3) * (M : ℝ) ^ (-p)) ∧
        ∀ x ∈ cubeOuter lo h δ,
          |twoLayerEval σ w x| ≤ c₂₃ * absCoeffSum P * (M : ℝ) ^ (-((d : ℝ) + 2 * p)) := by
  obtain ⟨c₁₇, c₂₀, hpoly⟩ := exists_polyNet (d := d) hσ (ht N le_rfl)
  obtain ⟨c₁₅, c₁₆, hc₁₅, hc₁₆, hidn⟩ := exists_idNet hσ ht
  obtain ⟨L, hLip⟩ := hσ.2.1
  have hL : ∀ y z, |σ y - σ z| ≤ (L : ℝ) * |y - z| := fun y z => by
    simpa only [Real.dist_eq] using hLip.dist_le_mul y z
  obtain ⟨M₁, hM₁⟩ : ∃ M₁ : ℕ, ∀ M : ℕ, M₁ ≤ M →
      2 * (2 * d * N * c₁₅ + |t| + N + 1) ≤ (M : ℝ) ^ (2 * p) :=
    Filter.eventually_atTop.1 (((tendsto_rpow_atTop (by linarith : 0 < 2 * p)).comp
      tendsto_natCast_atTop_atTop).eventually_ge_atTop _)
  refine ⟨max c₂₀ 0,
    ((d + N).choose d * (N + 1) : ℕ) * max c₂₀ 0 * L * d * (N * c₁₆ + 2) + max c₁₇ 0,
    2 * ((d + N).choose d * (N + 1) : ℕ) * max c₂₀ 0, 1 + |t| + N + N * c₁₅, max M₁ 1,
    fun M hM a ha P hP lo h δ hδ => ?_⟩
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (le_max_right M₁ 1).trans hM
  have hM0 : (0 : ℝ) < M := by linarith
  have hR : 1 ≤ (M : ℝ) ^ p := Real.one_le_rpow hM1 hp.le
  have hMd : 1 ≤ (M : ℝ) ^ d := one_le_pow₀ hM1
  have hRM : 2 * (2 * d * N * c₁₅ + |t| + N + 1) ≤ ((M : ℝ) ^ p) ^ 2 := by
    have h1 := hM₁ M ((le_max_left M₁ 1).trans hM)
    have h2 : ((M : ℝ) ^ p) ^ 2 = (M : ℝ) ^ (2 * p) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hM0.le, mul_comm]
      norm_num
    rw [h2]
    exact h1
  have e1 : (M : ℝ) ^ ((N : ℝ) * p) = ((M : ℝ) ^ p) ^ N := by
    rw [mul_comm, Real.rpow_mul hM0.le, Real.rpow_natCast]
  have e2 : (M : ℝ) ^ ((d : ℝ) + p * (N + 2)) = (M : ℝ) ^ d * ((M : ℝ) ^ p) ^ (N + 2) := by
    rw [Real.rpow_add hM0, Real.rpow_natCast, Real.rpow_mul hM0.le,
      ← Real.rpow_natCast ((M : ℝ) ^ p) (N + 2)]
    push_cast
    rfl
  have e3 : (M : ℝ) ^ ((d : ℝ) + p * (2 * N + 3)) =
      (M : ℝ) ^ d * ((M : ℝ) ^ p) ^ (2 * N + 3) := by
    rw [Real.rpow_add hM0, Real.rpow_natCast, Real.rpow_mul hM0.le,
      ← Real.rpow_natCast ((M : ℝ) ^ p) (2 * N + 3)]
    push_cast
    rfl
  have e4 : (M : ℝ) ^ (-p) = ((M : ℝ) ^ p)⁻¹ := Real.rpow_neg hM0.le p
  have e5 : (M : ℝ) ^ (-((d : ℝ) + 2 * p)) = ((M : ℝ) ^ d * ((M : ℝ) ^ p) ^ 2)⁻¹ := by
    rw [Real.rpow_neg hM0.le, Real.rpow_add hM0, Real.rpow_natCast, mul_comm 2 p,
      Real.rpow_mul hM0.le, Real.rpow_two]
  rw [e1, e2, e3, e4, e5]
  set R := (M : ℝ) ^ p with hRdef
  set Md := (M : ℝ) ^ d with hMddef
  have hR0 : 0 < R := by linarith
  have hMd0 : 0 < Md := by linarith
  obtain ⟨b, A, A₀, hb, hA, hA₀, hpe⟩ := hpoly R hR0 P hP
  obtain ⟨β, γ, hβ, hγ, hid⟩ := hidn (R ^ (N + 1)) (by positivity)
  have hε : 0 < 1 / (Md * R ^ (2 * N + 3)) := by positivity
  obtain ⟨u, u₀, hu, hu₀, hin, hout⟩ := exists_cubeIndNet hσ lo h hδ hε
  have hS := absCoeffSum_nonneg P
  have hc₂₀ : (0 : ℝ) ≤ max c₂₀ 0 := le_max_right _ _
  have hb' : ∀ i, |b i| ≤ max c₂₀ 0 * absCoeffSum P * R ^ N := fun i =>
    (hb i).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hS) (by positivity))
  refine ⟨locW b A₀ A β γ t (Md * R ^ (N + 2)) u u₀, rfl, ?_, ?_, ?_⟩
  · exact locW_twoLayerBounded hc₁₅ hc₂₀ hS hR hMd hδ hb' hA hA₀ hβ hγ hu hu₀
  · intro x hx hxa
    rw [twoLayerEval_locW]
    exact interior_bound hL L.2 hc₁₆ hc₂₀ hS hR hMd ha hb' hA hid hxa (hpe a ha x hxa)
      (Finset.sum_nonneg fun l _ => (hσ.2.2.1 _).1) (hin x hx)
  · intro x hx
    rw [twoLayerEval_locW]
    exact exterior_bound hσ hR hMd hRM hb' hA hA₀ hβ (hout x hx)

end Adversarial
