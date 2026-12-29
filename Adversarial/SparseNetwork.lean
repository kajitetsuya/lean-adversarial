/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/

import Adversarial.ParamBracketing

/-!
# Lemma S.6: sparse networks with bounded weights

Lemma S.6 (Online Appendix, PDF pp. 61–62). A network with weights on a mask, bounded by `C`,
with at most `Ũ` nonzero incoming weights at every node after the first layer, is Lipschitz in
its weights: `|f(x; w) − f(x; w')| ≤ (L + 2) K (1 + KC)^(L + 1) ‖w − w'‖ (1 + σ₀ + ‖x‖)` with
`K = max d Ũ + 1` (`abs_netEval_sub_le`). With the bracketing bound of a Lipschitz-parametrized
class (`bracketingNumber_le_of_lipschitzParam`) this gives the bracketing numbers of the class
(`bracketingNumber_netClass_le`).

Here `NetPos d U L` has `L + 1` hidden layers; the paper's `L` is `L + 1`.
-/

namespace Adversarial

open MeasureTheory
open EmpiricalProcess (bracketingNumber)

/-- Weight positions of a network with input dimension `d`, hidden width `U`, and `L + 1` hidden
layers: first-layer weights and biases, `L` hidden-to-hidden maps, and the output. The paper's
`L` (number of hidden layers) is `L + 1` here. -/
inductive NetPos (d U L : ℕ) : Type
  | inW (i : Fin U) (v : Fin d)
  | inB (i : Fin U)
  | hidW (k : Fin L) (i j : Fin U)
  | hidB (k : Fin L) (i : Fin U)
  | outW (j : Fin U)
  | outB
  deriving DecidableEq, Fintype

/-- Hidden layer `k`: layer `0` is `σ(W_in x + b_in)`; layer `k + 1 ≤ L` is `σ(W_k z_k + b_k)`. -/
noncomputable def netLayer {d U L : ℕ} (σ : ℝ → ℝ) (θ : NetPos d U L → ℝ) (x : Fin d → ℝ) :
    ℕ → Fin U → ℝ
  | 0 => fun i => σ (∑ v, θ (.inW i v) * x v + θ (.inB i))
  | k + 1 => fun i => if h : k < L then
      σ (∑ j, θ (.hidW ⟨k, h⟩ i j) * netLayer σ θ x k j + θ (.hidB ⟨k, h⟩ i))
    else netLayer σ θ x k i

/-- `f(x; θ) = Λ(w_out · z_L + b_out)`. -/
noncomputable def netEval {d U L : ℕ} (σ Λ : ℝ → ℝ) (θ : NetPos d U L → ℝ) (x : Fin d → ℝ) :
    ℝ :=
  Λ (∑ j, θ (.outW j) * netLayer σ θ x L j + θ .outB)

/-- The weights of the free parameters `w` on the mask, `0` off it. -/
def maskExtend {d U L : ℕ} (mask : Finset (NetPos d U L)) (w : mask → ℝ) : NetPos d U L → ℝ :=
  fun p => if h : p ∈ mask then w ⟨p, h⟩ else 0

/-- Every node after the first layer has at most `Ũ` nonzero incoming weights (footnote 9). -/
def RowSparse {d U L : ℕ} (mask : Finset (NetPos d U L)) (Ut : ℕ) : Prop :=
  (∀ k i, (Finset.univ.filter fun j => NetPos.hidW k i j ∈ mask).card ≤ Ut) ∧
    (Finset.univ.filter fun j => NetPos.outW j ∈ mask).card ≤ Ut

/-- The class of networks with weights on `mask`, bounded by `C`. -/
noncomputable def netClass {d U L : ℕ} (σ Λ : ℝ → ℝ) (mask : Finset (NetPos d U L)) (C : ℝ) :
    Set ((Fin d → ℝ) → ℝ) :=
  (fun w : mask → ℝ => netEval σ Λ (maskExtend mask w)) '' {w | ∀ i, |w i| ≤ C}

/-- `(L + 2) K (1 + KC)^(L + 1)` with `K = max d Ũ + 1`. -/
noncomputable def netLipConst (d Ut L : ℕ) (C : ℝ) : ℝ :=
  (L + 2) * (max d Ut + 1) * (1 + (max d Ut + 1) * C) ^ (L + 1)

/-! ### Elementary bounds -/

/-- A `1`-Lipschitz map moves points by at most their distance. -/
private theorem abs_sub_le_of_lipschitz {f : ℝ → ℝ} (hf : LipschitzWith 1 f) (a b : ℝ) :
    |f a - f b| ≤ |a - b| := by
  simpa [Real.dist_eq] using hf.dist_le_mul a b

/-- `|f a| ≤ |f 0| + |a|` for a `1`-Lipschitz `f`. -/
private theorem abs_le_of_lipschitz {f : ℝ → ℝ} (hf : LipschitzWith 1 f) (a : ℝ) :
    |f a| ≤ |f 0| + |a| := by
  have h1 := abs_sub_le_of_lipschitz hf a 0
  have h2 := abs_sub_abs_le_abs_sub (f a) (f 0)
  rw [sub_zero] at h1
  linarith

/-- A sum whose terms vanish off `P`, are at most `M` on `P`, and `P` holds at most `m` times. -/
private theorem abs_sum_le_of_filter {n m : ℕ} (P : Fin n → Prop) [DecidablePred P]
    {a : Fin n → ℝ} {M : ℝ} (hM : 0 ≤ M) (hoff : ∀ j, ¬ P j → a j = 0)
    (hon : ∀ j, P j → |a j| ≤ M) (hcard : (Finset.univ.filter P).card ≤ m) :
    |∑ j, a j| ≤ m * M := by
  calc |∑ j, a j| ≤ ∑ j, |a j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, (if P j then M else 0) := Finset.sum_le_sum fun j _ => by
        split_ifs with h
        · exact hon j h
        · simp [hoff j h]
    _ = (Finset.univ.filter P).card * M := by
        rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, nsmul_eq_mul, add_zero]
    _ ≤ m * M := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hM

/-- The affine step on a sparse row: `|(a·z + b) − (a'·z' + b')| ≤ m(δY + CD) + δ`. -/
private theorem abs_affine_sub_le {n m : ℕ} (P : Fin n → Prop) [DecidablePred P]
    {a a' z z' : Fin n → ℝ} {b b' C δ Y D : ℝ} (hC : 0 ≤ C) (hδ : 0 ≤ δ) (hY : 0 ≤ Y)
    (hD : 0 ≤ D) (hoff : ∀ j, ¬ P j → a j = 0) (hoff' : ∀ j, ¬ P j → a' j = 0)
    (ha' : ∀ j, |a' j| ≤ C) (hda : ∀ j, |a j - a' j| ≤ δ) (hz : ∀ j, |z j| ≤ Y)
    (hdz : ∀ j, |z j - z' j| ≤ D) (hdb : |b - b'| ≤ δ)
    (hcard : (Finset.univ.filter P).card ≤ m) :
    |(∑ j, a j * z j + b) - (∑ j, a' j * z' j + b')| ≤ m * (δ * Y + C * D) + δ := by
  have hs : |∑ j, (a j * z j - a' j * z' j)| ≤ m * (δ * Y + C * D) := by
    refine abs_sum_le_of_filter P (by positivity) (fun j h => by simp [hoff j h, hoff' j h])
      (fun j _ => ?_) hcard
    rw [show a j * z j - a' j * z' j = (a j - a' j) * z j + a' j * (z j - z' j) by ring]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul]
    · exact mul_le_mul (hda j) (hz j) (abs_nonneg _) hδ
    · exact mul_le_mul (ha' j) (hdz j) (abs_nonneg _) hC
  rw [show (∑ j, a j * z j + b) - (∑ j, a' j * z' j + b') =
      ∑ j, (a j * z j - a' j * z' j) + (b - b') by rw [Finset.sum_sub_distrib]; ring]
  exact (abs_add_le _ _).trans (add_le_add hs hdb)

/-- The recursion `Ũ(δY + CD) + δ ≤ KYδ + (1 + KC)D` for `Ũ + 1 ≤ K` and `Y ≥ 1`. -/
private theorem step_le {K C Ut δ Y D : ℝ} (hC : 0 ≤ C) (hδ : 0 ≤ δ) (hY : 1 ≤ Y) (hD : 0 ≤ D)
    (hUK : Ut + 1 ≤ K) :
    Ut * (δ * Y + C * D) + δ ≤ K * Y * δ + (1 + K * C) * D := by
  nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ K - Ut - 1) (by linarith : 0 ≤ Y))
    hδ, mul_nonneg (by linarith : (0 : ℝ) ≤ Y - 1) hδ,
    mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ K - Ut) hC) hD]

/-! ### Size and Lipschitz bounds of the hidden layers -/

section Layers

variable {d U L Ut : ℕ} {σ : ℝ → ℝ} {mask : Finset (NetPos d U L)} {C K : ℝ}
  {θ θ' : NetPos d U L → ℝ}

/-- `|z_k| ≤ B^(k+1) G` with `B = 1 + KC` and `G = 1 + σ₀ + ‖x‖`. -/
private theorem abs_netLayer_le (hσ : LipschitzWith 1 σ) (hsp : RowSparse mask Ut)
    (hC : 0 ≤ C) (hdK : (d : ℝ) + 1 ≤ K) (hUK : (Ut : ℝ) + 1 ≤ K) (hθ : ∀ p, |θ p| ≤ C)
    (hoff : ∀ p, p ∉ mask → θ p = 0) (x : Fin d → ℝ) (k : ℕ) (i : Fin U) :
    |netLayer σ θ x k i| ≤ (1 + K * C) ^ (k + 1) * (1 + |σ 0| + ‖x‖) := by
  have hK1 : 1 ≤ K := by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  have hB1 : 1 ≤ 1 + K * C := by nlinarith
  have hs0 := abs_nonneg (σ 0)
  have hx0 := norm_nonneg x
  induction k generalizing i with
  | zero =>
    have hs : |∑ v, θ (.inW i v) * x v| ≤ d * (C * ‖x‖) :=
      abs_sum_le_of_filter (fun _ => True) (by positivity) (fun j h => absurd trivial h)
        (fun j _ => by
          rw [abs_mul]
          exact mul_le_mul (hθ _) (by simpa using norm_le_pi_norm x j) (abs_nonneg _) hC)
        (by simp)
    have h1 := abs_le_of_lipschitz hσ (∑ v, θ (.inW i v) * x v + θ (.inB i))
    have h2 := abs_add_le (∑ v, θ (.inW i v) * x v) (θ (.inB i))
    have hb := hθ (.inB i)
    simp only [netLayer, zero_add, pow_one]
    nlinarith [mul_nonneg (mul_nonneg hC hx0) (by linarith : (0 : ℝ) ≤ K - d - 1),
      mul_nonneg (mul_nonneg hC hs0) (by linarith : (0 : ℝ) ≤ K),
      mul_nonneg hC (by linarith : (0 : ℝ) ≤ K - 1)]
  | succ k ih =>
    have hYpow : 1 ≤ (1 + K * C) ^ (k + 1) := one_le_pow₀ hB1
    have hY1 : 1 + |σ 0| ≤ (1 + K * C) ^ (k + 1) * (1 + |σ 0| + ‖x‖) := by nlinarith
    have hYB : (1 + K * C) ^ (k + 1 + 1) * (1 + |σ 0| + ‖x‖) =
        (1 + K * C) * ((1 + K * C) ^ (k + 1) * (1 + |σ 0| + ‖x‖)) := by ring
    rw [hYB]
    simp only [netLayer]
    split_ifs with h
    · have hs : |∑ j, θ (.hidW ⟨k, h⟩ i j) * netLayer σ θ x k j| ≤
          Ut * (C * ((1 + K * C) ^ (k + 1) * (1 + |σ 0| + ‖x‖))) :=
        abs_sum_le_of_filter (fun j => NetPos.hidW ⟨k, h⟩ i j ∈ mask)
          (mul_nonneg hC (by linarith)) (fun j hj => by rw [hoff _ hj, zero_mul])
          (fun j _ => by rw [abs_mul]; exact mul_le_mul (hθ _) (ih j) (abs_nonneg _) hC)
          (hsp.1 _ _)
      have h1 := abs_le_of_lipschitz hσ
        (∑ j, θ (.hidW ⟨k, h⟩ i j) * netLayer σ θ x k j + θ (.hidB ⟨k, h⟩ i))
      have h2 := abs_add_le (∑ j, θ (.hidW ⟨k, h⟩ i j) * netLayer σ θ x k j)
        (θ (.hidB ⟨k, h⟩ i))
      have hb := hθ (.hidB ⟨k, h⟩ i)
      nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ K - Ut - 1) hC)
        (by linarith : (0 : ℝ) ≤ (1 + K * C) ^ (k + 1) * (1 + |σ 0| + ‖x‖)),
        mul_nonneg hC (by linarith : (0 : ℝ) ≤ (1 + K * C) ^ (k + 1) * (1 + |σ 0| + ‖x‖) - 1)]
    · exact (ih i).trans (le_mul_of_one_le_left (by linarith) hB1)

/-- `|z_k − z'_k| ≤ (k + 1) K B^k G δ` with `B = 1 + KC` and `G = 1 + σ₀ + ‖x‖`. -/
private theorem abs_netLayer_sub_le (hσ : LipschitzWith 1 σ) (hsp : RowSparse mask Ut)
    (hC : 0 ≤ C) (hdK : (d : ℝ) + 1 ≤ K) (hUK : (Ut : ℝ) + 1 ≤ K) (hθ : ∀ p, |θ p| ≤ C)
    (hθ' : ∀ p, |θ' p| ≤ C) (hoff : ∀ p, p ∉ mask → θ p = 0)
    (hoff' : ∀ p, p ∉ mask → θ' p = 0) {δ : ℝ} (hδ : ∀ p, |θ p - θ' p| ≤ δ) (x : Fin d → ℝ)
    (k : ℕ) (i : Fin U) :
    |netLayer σ θ x k i - netLayer σ θ' x k i| ≤
      (k + 1) * K * (1 + K * C) ^ k * (1 + |σ 0| + ‖x‖) * δ := by
  have hK1 : 1 ≤ K := by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  have hB1 : 1 ≤ 1 + K * C := by nlinarith
  have hs0 := abs_nonneg (σ 0)
  have hx0 := norm_nonneg x
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans (hδ .outB)
  induction k generalizing i with
  | zero =>
    have h1 := abs_sub_le_of_lipschitz hσ (∑ v, θ (.inW i v) * x v + θ (.inB i))
      (∑ v, θ' (.inW i v) * x v + θ' (.inB i))
    have h2 := abs_affine_sub_le (m := d) (a := fun v => θ (.inW i v))
      (a' := fun v => θ' (.inW i v)) (z' := x) (fun _ => True) hC hδ0 hx0 le_rfl
      (fun j h => absurd trivial h) (fun j h => absurd trivial h) (fun _ => hθ' _)
      (fun _ => hδ _) (fun j => by simpa using norm_le_pi_norm x j) (fun j => by simp)
      (hδ (.inB i)) (by simp)
    simp only [netLayer, CharP.cast_eq_zero, zero_add, pow_zero, one_mul, mul_one]
    nlinarith [mul_nonneg (mul_nonneg hx0 hδ0) (by linarith : (0 : ℝ) ≤ K - d - 1),
      mul_nonneg (mul_nonneg hs0 hδ0) (by linarith : (0 : ℝ) ≤ K),
      mul_nonneg hδ0 (by linarith : (0 : ℝ) ≤ K - 1)]
  | succ k ih =>
    have hG1 : 1 ≤ 1 + |σ 0| + ‖x‖ := by linarith
    have hpow : 1 ≤ (1 + K * C) ^ k := one_le_pow₀ hB1
    have hD0 : 0 ≤ (k + 1) * K * (1 + K * C) ^ k * (1 + |σ 0| + ‖x‖) * δ := by
      have : (0 : ℝ) ≤ 1 + K * C := by linarith
      have : (0 : ℝ) ≤ 1 + |σ 0| + ‖x‖ := by linarith
      have : (0 : ℝ) ≤ K := by linarith
      positivity
    have hYpow : 1 ≤ (1 + K * C) ^ (k + 1) := one_le_pow₀ hB1
    have hY1 : 1 ≤ (1 + K * C) ^ (k + 1) * (1 + |σ 0| + ‖x‖) :=
      one_le_mul_of_one_le_of_one_le hYpow hG1
    have hrhs : ((↑(k + 1) : ℝ) + 1) * K * (1 + K * C) ^ (k + 1) * (1 + |σ 0| + ‖x‖) * δ =
        K * ((1 + K * C) ^ (k + 1) * (1 + |σ 0| + ‖x‖)) * δ +
          (1 + K * C) * ((k + 1) * K * (1 + K * C) ^ k * (1 + |σ 0| + ‖x‖) * δ) := by
      push_cast; ring
    rw [hrhs]
    simp only [netLayer]
    split_ifs with h
    · have h1 := abs_sub_le_of_lipschitz hσ
        (∑ j, θ (.hidW ⟨k, h⟩ i j) * netLayer σ θ x k j + θ (.hidB ⟨k, h⟩ i))
        (∑ j, θ' (.hidW ⟨k, h⟩ i j) * netLayer σ θ' x k j + θ' (.hidB ⟨k, h⟩ i))
      have h2 := abs_affine_sub_le (m := Ut)
        (a := fun j => θ (.hidW ⟨k, h⟩ i j)) (a' := fun j => θ' (.hidW ⟨k, h⟩ i j))
        (fun j => NetPos.hidW ⟨k, h⟩ i j ∈ mask) hC hδ0 (by linarith) hD0
        (fun j hj => hoff _ hj) (fun j hj => hoff' _ hj) (fun _ => hθ' _) (fun _ => hδ _)
        (abs_netLayer_le hσ hsp hC hdK hUK hθ hoff x k) ih (hδ (.hidB ⟨k, h⟩ i)) (hsp.1 _ _)
      exact h1.trans (h2.trans (step_le hC hδ0 hY1 hD0 hUK))
    · refine (ih i).trans ?_
      have := mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ K) (by linarith : (0 : ℝ) ≤
        (1 + K * C) ^ (k + 1) * (1 + |σ 0| + ‖x‖))) hδ0
      nlinarith [mul_le_mul_of_nonneg_right hB1 hD0]

end Layers

/-! ### Lemma S.6 -/

/-- The network is Lipschitz in its weights, with constant `netLipConst d Ũ L C` times
`1 + σ₀ + ‖x‖`. -/
theorem abs_netEval_sub_le {d U L Ut : ℕ} {σ Λ : ℝ → ℝ} (hσ : LipschitzWith 1 σ)
    (hΛ : LipschitzWith 1 Λ) {mask : Finset (NetPos d U L)} (hsp : RowSparse mask Ut) {C : ℝ}
    (hC : 0 ≤ C) {w w' : mask → ℝ} (hw : ∀ i, |w i| ≤ C) (hw' : ∀ i, |w' i| ≤ C)
    (x : Fin d → ℝ) :
    |netEval σ Λ (maskExtend mask w) x - netEval σ Λ (maskExtend mask w') x| ≤
      netLipConst d Ut L C * ‖w - w'‖ * (1 + |σ 0| + ‖x‖) := by
  set K : ℝ := ((max d Ut : ℕ) : ℝ) + 1 with hK
  have hdK : (d : ℝ) + 1 ≤ K := by
    rw [hK]; gcongr; exact_mod_cast le_max_left d Ut
  have hUK : (Ut : ℝ) + 1 ≤ K := by
    rw [hK]; gcongr; exact_mod_cast le_max_right d Ut
  have hK1 : 1 ≤ K := by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
  have hB1 : 1 ≤ 1 + K * C := by nlinarith
  have hs0 := abs_nonneg (σ 0)
  have hx0 := norm_nonneg x
  have hδ0 := norm_nonneg (w - w')
  have hbd : ∀ {v : mask → ℝ}, (∀ i, |v i| ≤ C) → ∀ p, |maskExtend mask v p| ≤ C :=
    fun hv p => by
      unfold maskExtend
      split_ifs
      · exact hv _
      · simpa using hC
  have hoff : ∀ (v : mask → ℝ) p, p ∉ mask → maskExtend mask v p = 0 :=
    fun v p hp => by simp [maskExtend, hp]
  have hδ : ∀ p, |maskExtend mask w p - maskExtend mask w' p| ≤ ‖w - w'‖ := fun p => by
    unfold maskExtend
    split_ifs with hp
    · simpa using norm_le_pi_norm (w - w') ⟨p, hp⟩
    · simp
  have hY1 : 1 ≤ (1 + K * C) ^ (L + 1) * (1 + |σ 0| + ‖x‖) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hB1) (by linarith)
  have hD0 : 0 ≤ (L + 1) * K * (1 + K * C) ^ L * (1 + |σ 0| + ‖x‖) * ‖w - w'‖ := by
    have := pow_nonneg (by linarith : (0 : ℝ) ≤ 1 + K * C) L
    have : (0 : ℝ) ≤ 1 + |σ 0| + ‖x‖ := by linarith
    have : (0 : ℝ) ≤ K := by linarith
    positivity
  have h1 := abs_sub_le_of_lipschitz hΛ
    (∑ j, maskExtend mask w (.outW j) * netLayer σ (maskExtend mask w) x L j +
      maskExtend mask w .outB)
    (∑ j, maskExtend mask w' (.outW j) * netLayer σ (maskExtend mask w') x L j +
      maskExtend mask w' .outB)
  have h2 := abs_affine_sub_le (m := Ut) (a := fun j => maskExtend mask w (.outW j))
    (a' := fun j => maskExtend mask w' (.outW j)) (fun j => NetPos.outW j ∈ mask) hC hδ0
    (by linarith) hD0 (fun j hj => hoff w _ hj) (fun j hj => hoff w' _ hj)
    (fun _ => hbd hw' _) (fun _ => hδ _)
    (abs_netLayer_le hσ hsp hC hdK hUK (hbd hw) (hoff w) x L)
    (abs_netLayer_sub_le hσ hsp hC hdK hUK (hbd hw) (hbd hw') (hoff w) (hoff w') hδ x L)
    (hδ .outB) hsp.2
  have h3 := step_le hC hδ0 hY1 hD0 hUK
  refine h1.trans (h2.trans (h3.trans (le_of_eq ?_)))
  rw [netLipConst, ← hK]
  ring

/-- **Lemma S.6** (PDF pp. 61–62), for the discriminator distance, with explicit constants. -/
theorem bracketingNumber_netClass_le {d U L Ut : ℕ} (Q : Measure (Fin d → ℝ)) [IsFiniteMeasure Q]
    {σ Λ : ℝ → ℝ}
    (hσ : LipschitzWith 1 σ) (hΛ : LipschitzWith 1 Λ) (hΛ01 : ∀ t, Λ t ∈ Set.Icc 0 1)
    {mask : Finset (NetPos d U L)} (hsp : RowSparse mask Ut) {C : ℝ} (hC : 0 ≤ C)
    (hmom : Integrable (fun x => ‖x‖) Q) {η : ℝ} (hη : 0 < η) :
    bracketingNumber DiscBracketAdm (discBracketSize Q) (ENNReal.ofReal η)
        (netClass σ Λ mask C) ≤
      ((⌈8 * netLipConst d Ut L C * C * (∫ x, (1 + |σ 0| + ‖x‖) ∂Q) / η ^ 2⌉₊ + 1) ^
        mask.card : ℕ) := by
  have hcont : ∀ θ : NetPos d U L → ℝ, Continuous (netEval σ Λ θ) := by
    intro θ
    have hl : ∀ k i, Continuous fun x => netLayer σ θ x k i := by
      intro k
      induction k with
      | zero =>
        intro i
        simp only [netLayer]
        have := hσ.continuous
        fun_prop
      | succ k ih =>
        intro i
        simp only [netLayer]
        split_ifs
        · exact hσ.continuous.comp ((continuous_finsetSum _ fun j _ =>
            continuous_const.mul (ih j)).add continuous_const)
        · exact ih i
    exact hΛ.continuous.comp ((continuous_finsetSum _ fun j _ =>
      continuous_const.mul (hl L j)).add continuous_const)
  have hA : 0 ≤ netLipConst d Ut L C := by
    unfold netLipConst
    have : (0 : ℝ) ≤ 1 + ((max d Ut : ℕ) + 1) * C := by positivity
    positivity
  have h := bracketingNumber_le_of_lipschitzParam Q
    (f := fun w : mask → ℝ => netEval σ Λ (maskExtend mask w))
    (fun w => (hcont _).measurable) (fun w x => hΛ01 _) hC hA
    (G := fun x => 1 + |σ 0| + ‖x‖) (measurable_const.add measurable_norm)
    (fun x => by positivity) ((integrable_const _).add hmom)
    (fun w w' hw hw' x => abs_netEval_sub_le hσ hΛ hsp hC hw hw' x) hη
  rwa [Fintype.card_coe] at h

end Adversarial
