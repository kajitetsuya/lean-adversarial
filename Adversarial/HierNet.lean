/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/

import Adversarial.ParamBracketing
import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# The hierarchical networks `H^(l)`

Proposition S.3.a (Online Appendix, PDF p. 58; the classes below are on PDF p. 57).
The class `F_{M*,d*,e,α}` of one-hidden-level
networks `f(y) = ∑ᵢ μᵢ σ(∑ⱼ λᵢⱼ σ(∑ᵥ θᵢⱼᵥ yᵥ + θᵢⱼ₀) + λᵢ₀) + μ₀` (`twoLayerEval`), with `M*` outer
nodes, `4d*` inner nodes per outer node, and all coefficients bounded by `α`, and the hierarchical
networks `H^(0) = F_{M*,d*,d,α}`, `H^(l+1) = {∑ₖ g_k(f_{1,k}, …, f_{d*,k}) : g_k ∈ F_{M*,d*,d*,α},
f_{j,k} ∈ H^(l)}` (`hierNetEval`), of Bauer and Kohler.

With `Z = (1 + α)(M* + 5d* + d + K + 2)` (`hierBase`), the networks of `H^(l)` are bounded and
Lipschitz in their coefficients with constant `(4Z)^(4(l+1))` times `1 + σ₀ + ‖x‖`
(`abs_hierNetEval_le`, `abs_hierNetEval_sub_le`). With the bracketing bound of a
Lipschitz-parametrized class (`bracketingNumber_le_of_lipschitzParam`) this gives the bracketing
numbers of the sieve `Λ(H^(l))`, `Λ` the logistic function (`bracketingNumber_nnSieve_le`).
-/

namespace Adversarial

open MeasureTheory
open EmpiricalProcess (bracketingNumber)

/-- Coefficients of `F_{M*,d*,e,α}`: `μᵢ`, `μ₀`, `λᵢⱼ`, `λᵢ₀`, `θᵢⱼᵥ`, `θᵢⱼ₀` (PDF p. 57). -/
inductive TwoLayerIdx (M dstar e : ℕ) : Type
  | mu (i : Fin M)
  | mu0
  | lam (i : Fin M) (j : Fin (4 * dstar))
  | lam0 (i : Fin M)
  | th (i : Fin M) (j : Fin (4 * dstar)) (v : Fin e)
  | th0 (i : Fin M) (j : Fin (4 * dstar))
  deriving DecidableEq, Fintype

/-- `f(y) = ∑ᵢ μᵢ σ(∑ⱼ λᵢⱼ σ(∑ᵥ θᵢⱼᵥ yᵥ + θᵢⱼ₀) + λᵢ₀) + μ₀`. -/
noncomputable def twoLayerEval {M dstar e : ℕ} (σ : ℝ → ℝ) (w : TwoLayerIdx M dstar e → ℝ)
    (y : Fin e → ℝ) : ℝ :=
  ∑ i, w (.mu i) * σ (∑ j, w (.lam i j) * σ (∑ v, w (.th i j v) * y v + w (.th0 i j)) +
    w (.lam0 i)) + w .mu0

/-- Coefficients of `H^(l)`: level `0` is `F_{M*,d*,d,α}`; level `l + 1` has, for each `k < K`,
the coefficients of `g_k ∈ F_{M*,d*,d*,α}` and of `f_{j,k} ∈ H^(l)`, `j < d*`. -/
def HierNetIdx (M dstar d K : ℕ) : ℕ → Type
  | 0 => TwoLayerIdx M dstar d
  | l + 1 => Fin K × (TwoLayerIdx M dstar dstar ⊕ Fin dstar × HierNetIdx M dstar d K l)

instance (M dstar d K l : ℕ) : Fintype (HierNetIdx M dstar d K l) := by
  induction l with
  | zero => exact inferInstanceAs (Fintype (TwoLayerIdx M dstar d))
  | succ l ih =>
    exact inferInstanceAs
      (Fintype (Fin K × (TwoLayerIdx M dstar dstar ⊕ Fin dstar × HierNetIdx M dstar d K l)))

/-- `h(x) = ∑ₖ g_k(f_{1,k}(x), …, f_{d*,k}(x))` (PDF p. 57). -/
noncomputable def hierNetEval {M dstar d K : ℕ} (σ : ℝ → ℝ) :
    (l : ℕ) → (HierNetIdx M dstar d K l → ℝ) → (Fin d → ℝ) → ℝ
  | 0, w, x => twoLayerEval σ w x
  | l + 1, w, x => ∑ k : Fin K, twoLayerEval σ (fun i => w (k, .inl i))
      (fun j => hierNetEval σ l (fun i => w (k, .inr (j, i))) x)

/-- The sieve `Λ(H^(l)_{M*,d*,d,α})`, `Λ` the logistic function (Assumption S.4). -/
noncomputable def nnSieve (σ : ℝ → ℝ) (M dstar d K l : ℕ) (α : ℝ) : Set ((Fin d → ℝ) → ℝ) :=
  (fun w : HierNetIdx M dstar d K l → ℝ => fun x => Real.sigmoid (hierNetEval σ l w x)) ''
    {w | ∀ i, |w i| ≤ α}

/-- `Z = (1 + α)(M + 5d* + d + K + 2)`. -/
noncomputable def hierBase (M dstar d K : ℕ) (α : ℝ) : ℝ :=
  (1 + α) * (M + 5 * dstar + d + K + 2)

/-! ### Counting the coefficients -/

/-- The coefficients of `F_{M*,d*,e,α}`, grouped by kind. -/
private def twoLayerIdxEquiv (M dstar e : ℕ) : TwoLayerIdx M dstar e ≃
    (Fin M ⊕ Unit) ⊕ (Fin M × Fin (4 * dstar)) ⊕ Fin M ⊕ (Fin M × Fin (4 * dstar) × Fin e) ⊕
      (Fin M × Fin (4 * dstar)) where
  toFun
    | .mu i => .inl (.inl i)
    | .mu0 => .inl (.inr ())
    | .lam i j => .inr (.inl (i, j))
    | .lam0 i => .inr (.inr (.inl i))
    | .th i j v => .inr (.inr (.inr (.inl (i, j, v))))
    | .th0 i j => .inr (.inr (.inr (.inr (i, j))))
  invFun
    | .inl (.inl i) => .mu i
    | .inl (.inr _) => .mu0
    | .inr (.inl (i, j)) => .lam i j
    | .inr (.inr (.inl i)) => .lam0 i
    | .inr (.inr (.inr (.inl (i, j, v)))) => .th i j v
    | .inr (.inr (.inr (.inr (i, j)))) => .th0 i j
  left_inv p := by cases p <;> rfl
  right_inv p := by rcases p with (i | ⟨⟩) | ⟨i, j⟩ | i | ⟨i, j, v⟩ | ⟨i, j⟩ <;> rfl

/-- `|F_{M*,d*,e,α}| = M*(2 + 4d*(e + 2)) + 1`. -/
private theorem card_twoLayerIdx (M dstar e : ℕ) :
    Fintype.card (TwoLayerIdx M dstar e) = M * (2 + 4 * dstar * (e + 2)) + 1 := by
  rw [Fintype.card_congr (twoLayerIdxEquiv M dstar e)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  ring

/-- The logistic function is `1`-Lipschitz. -/
theorem lipschitzWith_sigmoid : LipschitzWith 1 Real.sigmoid := by
  refine lipschitzWith_of_nnNorm_deriv_le differentiable_sigmoid fun x => ?_
  rw [Real.deriv_sigmoid, ← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, NNReal.coe_one,
    abs_le]
  have h0 := Real.sigmoid_pos x
  have h1 := Real.sigmoid_lt_one x
  constructor <;> nlinarith

/-- `|H^(l)| ≤ (K d* + K + 1)^l (2 + 4d*(d + d* + 2)) (M* + 1)`. -/
theorem card_hierNetIdx_le (M dstar d K l : ℕ) :
    Fintype.card (HierNetIdx M dstar d K l) ≤
      (K * dstar + K + 1) ^ l * (2 + 4 * dstar * (d + dstar + 2)) * (M + 1) := by
  have hF : ∀ e ≤ d + dstar, Fintype.card (TwoLayerIdx M dstar e) ≤
      (2 + 4 * dstar * (d + dstar + 2)) * (M + 1) := fun e he => by
    rw [card_twoLayerIdx]
    have : 4 * dstar * (e + 2) ≤ 4 * dstar * (d + dstar + 2) := by gcongr
    nlinarith
  induction l with
  | zero =>
    rw [show Fintype.card (HierNetIdx M dstar d K 0) = Fintype.card (TwoLayerIdx M dstar d) from
      Fintype.card_congr' rfl, pow_zero, one_mul]
    exact hF d (by omega)
  | succ l ih =>
    rw [show Fintype.card (HierNetIdx M dstar d K (l + 1)) =
        Fintype.card (Fin K ×
        (TwoLayerIdx M dstar dstar ⊕ Fin dstar × HierNetIdx M dstar d K l)) from
      Fintype.card_congr' rfl, Fintype.card_prod, Fintype.card_sum, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin]
    set Q := (K * dstar + K + 1) ^ l * (2 + 4 * dstar * (d + dstar + 2)) * (M + 1) with hQ
    have hQ1 : (2 + 4 * dstar * (d + dstar + 2)) * (M + 1) ≤ Q := by
      rw [hQ, mul_assoc ((K * dstar + K + 1) ^ l)]
      exact Nat.le_mul_of_pos_left _ (pow_pos (by omega) _)
    calc K * (Fintype.card (TwoLayerIdx M dstar dstar) +
          dstar * Fintype.card (HierNetIdx M dstar d K l))
        ≤ K * (Q + dstar * Q) := by gcongr; exact (hF dstar (by omega)).trans hQ1
      _ ≤ (K * dstar + K + 1) * Q := by nlinarith
      _ = (K * dstar + K + 1) ^ (l + 1) * (2 + 4 * dstar * (d + dstar + 2)) * (M + 1) := by
          rw [hQ, pow_succ]; ring

/-! ### One level: bounds for `F_{M*,d*,e,α}` -/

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

/-- An affine map with coefficients bounded by `α` on inputs bounded by `SG`:
`s + |a·z + b| ≤ ZSG` if `(n + 1)(1 + α) ≤ Z`, `S ≥ 1`, and `G ≥ 1 + s`. -/
private theorem layer_le {n : ℕ} {a z : Fin n → ℝ} {b α s S G Z : ℝ} (hα : 0 ≤ α)
    (hs : 0 ≤ s) (hS : 1 ≤ S) (hG : 1 + s ≤ G) (hZ : ((n : ℝ) + 1) * (1 + α) ≤ Z)
    (ha : ∀ j, |a j| ≤ α) (hb : |b| ≤ α) (hz : ∀ j, |z j| ≤ S * G) :
    s + |∑ j, a j * z j + b| ≤ Z * S * G := by
  have hsum : |∑ j, a j * z j| ≤ n * (α * (S * G)) :=
    calc |∑ j, a j * z j| ≤ ∑ j, |a j * z j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin n, α * (S * G) := Finset.sum_le_sum fun j _ => by
          rw [abs_mul]; exact mul_le_mul (ha j) (hz j) (abs_nonneg _) hα
      _ = n * (α * (S * G)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h1 := abs_add_le (∑ j, a j * z j) b
  have hG0 : 0 ≤ G := by linarith
  have hSG : 1 ≤ S * G := one_le_mul_of_one_le_of_one_le hS (by linarith)
  nlinarith [mul_le_mul_of_nonneg_right hZ (by linarith : (0 : ℝ) ≤ S * G),
    mul_le_mul_of_nonneg_left hSG hα, mul_nonneg (by linarith : (0 : ℝ) ≤ S - 1) hG0,
    mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) (by linarith : (0 : ℝ) ≤ S * G)]

/-- The difference of two affine maps with coefficients bounded by `α`:
`|(a·z + b) − (a'·z' + b')| ≤ ZS(δG + D)` if the inputs are bounded by `SG`, the coefficients
differ by at most `δ`, and the inputs by at most `S(δG + D)`. -/
private theorem layer_sub_le {n : ℕ} {a a' z z' : Fin n → ℝ} {b b' α S G Z δ D : ℝ}
    (hα : 0 ≤ α) (hS : 1 ≤ S) (hG : 1 ≤ G) (hZ : ((n : ℝ) + 1) * (1 + α) ≤ Z) (hδ : 0 ≤ δ)
    (hD : 0 ≤ D) (ha' : ∀ j, |a' j| ≤ α) (hda : ∀ j, |a j - a' j| ≤ δ) (hdb : |b - b'| ≤ δ)
    (hz : ∀ j, |z j| ≤ S * G) (hdz : ∀ j, |z j - z' j| ≤ S * (δ * G + D)) :
    |(∑ j, a j * z j + b) - (∑ j, a' j * z' j + b')| ≤ Z * S * (δ * G + D) := by
  have hsum : |∑ j, (a j * z j - a' j * z' j)| ≤ n * (δ * (S * G) + α * (S * (δ * G + D))) :=
    calc |∑ j, (a j * z j - a' j * z' j)| ≤ ∑ j, |a j * z j - a' j * z' j| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin n, (δ * (S * G) + α * (S * (δ * G + D))) :=
          Finset.sum_le_sum fun j _ => by
            rw [show a j * z j - a' j * z' j = (a j - a' j) * z j + a' j * (z j - z' j) by
              ring]
            refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul]
            · exact mul_le_mul (hda j) (hz j) (abs_nonneg _) hδ
            · exact mul_le_mul (ha' j) (hdz j) (abs_nonneg _) hα
      _ = n * (δ * (S * G) + α * (S * (δ * G + D))) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [show (∑ j, a j * z j + b) - (∑ j, a' j * z' j + b') =
      ∑ j, (a j * z j - a' j * z' j) + (b - b') by rw [Finset.sum_sub_distrib]; ring]
  have h1 := abs_add_le (∑ j, (a j * z j - a' j * z' j)) (b - b')
  have hSG : 1 ≤ S * G := one_le_mul_of_one_le_of_one_le hS hG
  have hS0 : 0 ≤ S := by linarith
  have hX : 0 ≤ S * (δ * G + D) := mul_nonneg hS0 (by nlinarith)
  nlinarith [mul_le_mul_of_nonneg_right hZ hX, mul_nonneg hδ (by linarith : (0 : ℝ) ≤ S * G - 1),
    mul_nonneg hα (mul_nonneg hδ (by linarith : (0 : ℝ) ≤ S * G)),
    mul_nonneg (mul_nonneg hS0 hD) (by positivity : (0 : ℝ) ≤ n + 1 + α)]

section OneLevel

variable {M dstar e : ℕ} {σ : ℝ → ℝ} {α Z G : ℝ}

/-- `|f_w(y)| ≤ Z³ G` if `|y| ≤ G`, `G ≥ 1 + σ₀`, and `Z` exceeds each layer's
`(fan-in + 1)(1 + α)`. -/
private theorem abs_twoLayerEval_le (hσ : LipschitzWith 1 σ) (hα : 0 ≤ α)
    (hZe : ((e : ℝ) + 1) * (1 + α) ≤ Z) (hZd : (((4 * dstar : ℕ) : ℝ) + 1) * (1 + α) ≤ Z)
    (hZM : ((M : ℝ) + 1) * (1 + α) ≤ Z) (hG : 1 + |σ 0| ≤ G) {w : TwoLayerIdx M dstar e → ℝ}
    (hw : ∀ p, |w p| ≤ α) {y : Fin e → ℝ} (hy : ∀ v, |y v| ≤ G) :
    |twoLayerEval σ w y| ≤ Z ^ 3 * G := by
  have hs := abs_nonneg (σ 0)
  have hZ1 : 1 ≤ Z := by nlinarith [mul_nonneg (Nat.cast_nonneg M : (0 : ℝ) ≤ M) hα]
  have h1 : ∀ i j, |σ (∑ v, w (.th i j v) * y v + w (.th0 i j))| ≤ Z * 1 * G := fun i j =>
    (abs_le_of_lipschitz hσ _).trans (layer_le hα hs le_rfl hG hZe (fun v => hw _) (hw _)
      (fun v => by rw [one_mul]; exact hy v))
  have h2 : ∀ i, |σ (∑ j, w (.lam i j) * σ (∑ v, w (.th i j v) * y v + w (.th0 i j)) +
      w (.lam0 i))| ≤ Z * (Z * 1) * G := fun i =>
    (abs_le_of_lipschitz hσ _).trans (layer_le hα hs (by linarith) hG hZd (fun j => hw _)
      (hw _) (h1 i))
  have h3 := layer_le hα hs (by nlinarith) hG hZM (fun i => hw (.mu i)) (hw .mu0) h2
  calc |twoLayerEval σ w y| ≤ |σ 0| + |twoLayerEval σ w y| := le_add_of_nonneg_left hs
    _ ≤ Z * (Z * (Z * 1)) * G := h3
    _ = Z ^ 3 * G := by ring

/-- `|f_w(y) − f_{w'}(y')| ≤ Z³(δG + D)` if `|y| ≤ G`, `|w − w'| ≤ δ`, and `|y − y'| ≤ D`. -/
private theorem abs_twoLayerEval_sub_le (hσ : LipschitzWith 1 σ) (hα : 0 ≤ α)
    (hZe : ((e : ℝ) + 1) * (1 + α) ≤ Z) (hZd : (((4 * dstar : ℕ) : ℝ) + 1) * (1 + α) ≤ Z)
    (hZM : ((M : ℝ) + 1) * (1 + α) ≤ Z) (hG : 1 + |σ 0| ≤ G) {w w' : TwoLayerIdx M dstar e → ℝ}
    (hw : ∀ p, |w p| ≤ α) (hw' : ∀ p, |w' p| ≤ α) {δ D : ℝ} (hδ : ∀ p, |w p - w' p| ≤ δ)
    (hD : 0 ≤ D) {y y' : Fin e → ℝ} (hy : ∀ v, |y v| ≤ G) (hyy : ∀ v, |y v - y' v| ≤ D) :
    |twoLayerEval σ w y - twoLayerEval σ w' y'| ≤ Z ^ 3 * (δ * G + D) := by
  have hs := abs_nonneg (σ 0)
  have hZ1 : 1 ≤ Z := by nlinarith [mul_nonneg (Nat.cast_nonneg M : (0 : ℝ) ≤ M) hα]
  have hG1 : 1 ≤ G := by linarith
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans (hδ .mu0)
  have h1 : ∀ i j, |σ (∑ v, w (.th i j v) * y v + w (.th0 i j))| ≤ Z * 1 * G := fun i j =>
    (abs_le_of_lipschitz hσ _).trans (layer_le hα hs le_rfl hG hZe (fun v => hw _) (hw _)
      (fun v => by rw [one_mul]; exact hy v))
  have h1' : ∀ i j, |σ (∑ v, w (.th i j v) * y v + w (.th0 i j)) -
      σ (∑ v, w' (.th i j v) * y' v + w' (.th0 i j))| ≤ Z * 1 * (δ * G + D) := fun i j =>
    (abs_sub_le_of_lipschitz hσ _ _).trans (layer_sub_le hα le_rfl hG1 hZe hδ0 hD
      (fun v => hw' _) (fun v => hδ _) (hδ _) (fun v => by rw [one_mul]; exact hy v)
      (fun v => by nlinarith [hyy v]))
  have h2 : ∀ i, |σ (∑ j, w (.lam i j) * σ (∑ v, w (.th i j v) * y v + w (.th0 i j)) +
      w (.lam0 i))| ≤ Z * (Z * 1) * G := fun i =>
    (abs_le_of_lipschitz hσ _).trans (layer_le hα hs (by linarith) hG hZd (fun j => hw _)
      (hw _) (h1 i))
  have h2' : ∀ i, |σ (∑ j, w (.lam i j) * σ (∑ v, w (.th i j v) * y v + w (.th0 i j)) +
      w (.lam0 i)) - σ (∑ j, w' (.lam i j) * σ (∑ v, w' (.th i j v) * y' v + w' (.th0 i j)) +
      w' (.lam0 i))| ≤ Z * (Z * 1) * (δ * G + D) := fun i =>
    (abs_sub_le_of_lipschitz hσ _ _).trans (layer_sub_le hα (by linarith) hG1 hZd hδ0 hD
      (fun j => hw' _) (fun j => hδ _) (hδ _) (h1 i) (h1' i))
  have h3 := layer_sub_le hα (by nlinarith) hG1 hZM hδ0 hD (fun i => hw' (.mu i))
    (fun i => hδ (.mu i)) (hδ .mu0) h2 h2'
  calc |twoLayerEval σ w y - twoLayerEval σ w' y'| ≤ Z * (Z * (Z * 1)) * (δ * G + D) := h3
    _ = Z ^ 3 * (δ * G + D) := by ring

end OneLevel

/-- `(n + 1)(1 + α) ≤ Z = hierBase M dstar d K α` for `n ≤ M + 5d* + d + K + 1`. -/
private theorem le_hierBase {M dstar d K : ℕ} {α : ℝ} (hα : 0 ≤ α) {n : ℕ}
    (hn : n ≤ M + 5 * dstar + d + K + 1) :
    ((n : ℝ) + 1) * (1 + α) ≤ hierBase M dstar d K α := by
  have h : ((n + 1 : ℕ) : ℝ) ≤ ((M + 5 * dstar + d + K + 2 : ℕ) : ℝ) := Nat.cast_le.2 (by omega)
  push_cast at h
  rw [hierBase, mul_comm]
  exact mul_le_mul_of_nonneg_left h (by linarith)

/-- What the induction uses of `Z = hierBase M dstar d K α`: it exceeds the
`(fan-in + 1)(1 + α)` of every layer of `F_{M*,d*,d,α}` and `F_{M*,d*,d*,α}`, `1`, and `K`. -/
private theorem hierBase_facts {M dstar d K : ℕ} {α : ℝ} (hα : 0 ≤ α) :
    ((d : ℝ) + 1) * (1 + α) ≤ hierBase M dstar d K α ∧
      ((dstar : ℝ) + 1) * (1 + α) ≤ hierBase M dstar d K α ∧
      (((4 * dstar : ℕ) : ℝ) + 1) * (1 + α) ≤ hierBase M dstar d K α ∧
      ((M : ℝ) + 1) * (1 + α) ≤ hierBase M dstar d K α ∧
      1 ≤ hierBase M dstar d K α ∧ (K : ℝ) ≤ hierBase M dstar d K α := by
  have hM := le_hierBase (M := M) (dstar := dstar) (d := d) (K := K) hα (n := M) (by omega)
  have hK := le_hierBase (M := M) (dstar := dstar) (d := d) (K := K) hα (n := K) (by omega)
  refine ⟨le_hierBase hα (by omega), le_hierBase hα (by omega), le_hierBase hα (by omega), hM,
    ?_, ?_⟩
  · nlinarith [mul_nonneg (Nat.cast_nonneg M : (0 : ℝ) ≤ M) hα]
  · nlinarith [mul_nonneg (Nat.cast_nonneg K : (0 : ℝ) ≤ K) hα]

/-! ### `H^(l)`: bounds by induction on `l` -/

/-- The networks of `H^(l)` are bounded by `(4Z)^(4(l+1)) (1 + σ₀ + ‖x‖)`. -/
theorem abs_hierNetEval_le {M dstar d K : ℕ} {σ : ℝ → ℝ} (hσ : LipschitzWith 1 σ) {α : ℝ}
    (hα : 0 ≤ α) (l : ℕ) {w : HierNetIdx M dstar d K l → ℝ} (hw : ∀ i, |w i| ≤ α) (x : Fin d → ℝ) :
    |hierNetEval σ l w x| ≤ (4 * hierBase M dstar d K α) ^ (4 * (l + 1)) * (1 + |σ 0| + ‖x‖) := by
  obtain ⟨hZx, hZy, hZd, hZM, hZ1, hKZ⟩ := hierBase_facts (M := M) (dstar := dstar) (d := d)
    (K := K) hα
  set Z := hierBase M dstar d K α
  set G := 1 + |σ 0| + ‖x‖ with hGdef
  have hG : 1 + |σ 0| ≤ G := by linarith [norm_nonneg x]
  have hG0 : 0 ≤ G := by linarith [abs_nonneg (σ 0)]
  have hx : ∀ v, |x v| ≤ G := fun v => by
    have := norm_le_pi_norm x v
    rw [Real.norm_eq_abs] at this
    linarith [abs_nonneg (σ 0)]
  have hZ3 : 0 ≤ Z ^ 3 := pow_nonneg (by linarith) 3
  induction l with
  | zero =>
    have h := abs_twoLayerEval_le hσ hα hZx hZd hZM hG hw hx
    simp only [hierNetEval]
    refine h.trans (mul_le_mul_of_nonneg_right ?_ hG0)
    rw [show (4 * Z) ^ (4 * (0 + 1)) = 256 * Z * Z ^ 3 by ring]
    nlinarith
  | succ l ih =>
    set P := (4 * Z) ^ (4 * (l + 1)) with hP
    have hP1 : 1 ≤ P := one_le_pow₀ (by linarith)
    have hy : ∀ k j, |hierNetEval σ l (fun i => w (k, .inr (j, i))) x| ≤ (1 + P) * G := fun k j =>
      (ih fun i => hw _).trans (by nlinarith)
    have hf := fun k => abs_twoLayerEval_le hσ hα hZy hZd hZM (G := (1 + P) * G) (by nlinarith)
      (w := fun i => w (k, .inl i)) (fun i => hw _)
      (y := fun j => hierNetEval σ l (fun i => w (k, .inr (j, i))) x) (hy k)
    simp only [hierNetEval]
    calc _ ≤ _ := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin K, Z ^ 3 * ((1 + P) * G) := Finset.sum_le_sum fun k _ => hf k
      _ = K * (Z ^ 3 * ((1 + P) * G)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ (4 * Z) ^ (4 * (l + 1 + 1)) * G := by
          rw [show (4 * Z) ^ (4 * (l + 1 + 1)) = 256 * Z * Z ^ 3 * P by rw [hP]; ring]
          nlinarith [mul_le_mul_of_nonneg_right hKZ
            (mul_nonneg hZ3 (mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + P) hG0)),
            mul_nonneg (mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ Z) hZ3) hG0)
              (by linarith : (0 : ℝ) ≤ 255 * P - 1)]

/-- The networks of `H^(l)` are Lipschitz in their coefficients, with constant
`(4Z)^(4(l+1)) (1 + σ₀ + ‖x‖)`. -/
theorem abs_hierNetEval_sub_le {M dstar d K : ℕ} {σ : ℝ → ℝ} (hσ : LipschitzWith 1 σ) {α : ℝ}
    (hα : 0 ≤ α) (l : ℕ) {w w' : HierNetIdx M dstar d K l → ℝ} (hw : ∀ i, |w i| ≤ α)
    (hw' : ∀ i, |w' i| ≤ α) (x : Fin d → ℝ) :
    |hierNetEval σ l w x - hierNetEval σ l w' x| ≤
      (4 * hierBase M dstar d K α) ^ (4 * (l + 1)) * ‖w - w'‖ * (1 + |σ 0| + ‖x‖) := by
  obtain ⟨hZx, hZy, hZd, hZM, hZ1, hKZ⟩ := hierBase_facts (M := M) (dstar := dstar) (d := d)
    (K := K) hα
  set Z := hierBase M dstar d K α
  set G := 1 + |σ 0| + ‖x‖ with hGdef
  have hG : 1 + |σ 0| ≤ G := by linarith [norm_nonneg x]
  have hG0 : 0 ≤ G := by linarith [abs_nonneg (σ 0)]
  have hx : ∀ v, |x v| ≤ G := fun v => by
    have := norm_le_pi_norm x v
    rw [Real.norm_eq_abs] at this
    linarith [abs_nonneg (σ 0)]
  have hZ3 : 0 ≤ Z ^ 3 := pow_nonneg (by linarith) 3
  induction l with
  | zero =>
    have h := abs_twoLayerEval_sub_le hσ hα hZx hZd hZM hG hw hw'
      (fun p => norm_le_pi_norm (w - w') p) le_rfl (y' := x) hx (fun v => by simp)
    simp only [hierNetEval]
    calc _ ≤ Z ^ 3 * (‖w - w'‖ * G + 0) := h
      _ ≤ (4 * Z) ^ (4 * (0 + 1)) * ‖w - w'‖ * G := by
        rw [show (4 * Z) ^ (4 * (0 + 1)) = 256 * Z * Z ^ 3 by ring]
        nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hZ3 (norm_nonneg (w - w'))) hG0)
          (by linarith : (0 : ℝ) ≤ 256 * Z - 1)]
  | succ l ih =>
    set P := (4 * Z) ^ (4 * (l + 1)) with hP
    have hP1 : 1 ≤ P := one_le_pow₀ (by linarith)
    set δ := ‖w - w'‖
    have hδ0 : 0 ≤ δ := norm_nonneg _
    have hy : ∀ k j, |hierNetEval σ l (fun i => w (k, .inr (j, i))) x| ≤ (1 + P) * G := fun k j =>
      (abs_hierNetEval_le hσ hα l (fun i => hw _) x).trans (by nlinarith)
    have hyy : ∀ k j, |hierNetEval σ l (fun i => w (k, .inr (j, i))) x -
        hierNetEval σ l (fun i => w' (k, .inr (j, i))) x| ≤ P * δ * G := fun k j => by
      refine (ih (fun i => hw _) (fun i => hw' _)).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left ?_ (by linarith)) hG0)
      exact (pi_norm_le_iff_of_nonneg hδ0).2 fun i => norm_le_pi_norm (w - w') (k, .inr (j, i))
    have hf := fun k => abs_twoLayerEval_sub_le hσ hα hZy hZd hZM (G := (1 + P) * G) (by nlinarith)
      (w := fun i => w (k, .inl i)) (w' := fun i => w' (k, .inl i)) (fun i => hw _) (fun i => hw' _)
      (fun i => norm_le_pi_norm (w - w') (k, .inl i))
      (mul_nonneg (mul_nonneg (by linarith) hδ0) hG0)
      (y := fun j => hierNetEval σ l (fun i => w (k, .inr (j, i))) x)
      (y' := fun j => hierNetEval σ l (fun i => w' (k, .inr (j, i))) x) (hy k) (hyy k)
    simp only [hierNetEval]
    rw [← Finset.sum_sub_distrib]
    calc _ ≤ _ := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin K, Z ^ 3 * (δ * ((1 + P) * G) + P * δ * G) :=
          Finset.sum_le_sum fun k _ => hf k
      _ = K * (Z ^ 3 * (δ * ((1 + P) * G) + P * δ * G)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ (4 * Z) ^ (4 * (l + 1 + 1)) * δ * G := by
          rw [show (4 * Z) ^ (4 * (l + 1 + 1)) = 256 * Z * Z ^ 3 * P by rw [hP]; ring]
          have hX : 0 ≤ δ * ((1 + P) * G) + P * δ * G := by
            have : 0 ≤ P := by linarith
            positivity
          nlinarith [mul_le_mul_of_nonneg_right hKZ (mul_nonneg hZ3 hX),
            mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ Z) hZ3)
              hδ0) hG0) (by linarith : (0 : ℝ) ≤ 254 * P - 1)]

/-! ### The sieve `Λ(H^(l))` -/

/-- The networks of `H^(l)` are continuous in `x` if `σ` is. -/
theorem continuous_hierNetEval {M dstar d K : ℕ} {σ : ℝ → ℝ} (hσ : Continuous σ) (l : ℕ)
    (w : HierNetIdx M dstar d K l → ℝ) : Continuous (hierNetEval σ l w) := by
  have hf : ∀ {e : ℕ} (v : TwoLayerIdx M dstar e → ℝ), Continuous (twoLayerEval σ v) := fun v => by
    unfold twoLayerEval
    fun_prop
  induction l with
  | zero => exact hf w
  | succ l ih =>
    show Continuous fun x => hierNetEval σ (l + 1) w x
    simp only [hierNetEval]
    exact continuous_finsetSum _ fun k _ => (hf _).comp (continuous_pi fun j => ih _)

/-- The elements of the sieve `Λ(H^(l))` are discriminators. -/
theorem isDisc_of_mem_nnSieve {σ : ℝ → ℝ} (hσ : Continuous σ) {M dstar d K l : ℕ} {α : ℝ}
    {D : (Fin d → ℝ) → ℝ} (hD : D ∈ nnSieve σ M dstar d K l α) : IsDisc D := by
  obtain ⟨w, -, rfl⟩ := hD
  exact ⟨(continuous_sigmoid.comp (continuous_hierNetEval hσ l w)).measurable,
    fun x => ⟨Real.sigmoid_pos _, Real.sigmoid_lt_one _⟩⟩

/-- Bracketing numbers of the sieve `Λ(H^(l))` for the discriminator distance. -/
theorem bracketingNumber_nnSieve_le {d : ℕ} (Q : Measure (Fin d → ℝ)) [IsFiniteMeasure Q]
    {σ : ℝ → ℝ} (hσ : LipschitzWith 1 σ) (hmom : Integrable (fun x => ‖x‖) Q) {α : ℝ}
    (hα : 0 ≤ α) (M dstar K l : ℕ) {η : ℝ} (hη : 0 < η) :
    bracketingNumber DiscBracketAdm (discBracketSize Q) (ENNReal.ofReal η)
        (nnSieve σ M dstar d K l α) ≤
      ((⌈8 * (4 * hierBase M dstar d K α) ^ (4 * (l + 1)) * α *
          (∫ x, (1 + |σ 0| + ‖x‖) ∂Q) / η ^ 2⌉₊ + 1) ^ Fintype.card
          (HierNetIdx M dstar d K l) : ℕ) := by
  have hA : 0 ≤ (4 * hierBase M dstar d K α) ^ (4 * (l + 1)) :=
    pow_nonneg (by linarith [(hierBase_facts (M := M) (dstar := dstar) (d := d) (K := K)
      hα).2.2.2.2.1]) _
  exact bracketingNumber_le_of_lipschitzParam Q
    (f := fun w x => Real.sigmoid (hierNetEval σ l w x))
    (fun w => (continuous_sigmoid.comp (continuous_hierNetEval hσ.continuous l w)).measurable)
    (fun w x => ⟨Real.sigmoid_nonneg _, Real.sigmoid_le_one _⟩) hα hA
    (G := fun x => 1 + |σ 0| + ‖x‖) (measurable_const.add measurable_norm)
    (fun x => by positivity) ((integrable_const _).add hmom)
    (fun w w' hw hw' x => (abs_sub_le_of_lipschitz lipschitzWith_sigmoid _ _).trans
      (abs_hierNetEval_sub_le hσ hα l hw hw' x)) hη

/-! ### Padding with zero coefficients -/

/-- The coefficients of `F_{M*,d*,e,α}` extended by `0` to `M' ≥ M` outer nodes. -/
private def padF {M M' dstar e : ℕ} (w : TwoLayerIdx M dstar e → ℝ) : TwoLayerIdx M' dstar e → ℝ
  | .mu i => if h : (i : ℕ) < M then w (.mu ⟨i, h⟩) else 0
  | .mu0 => w .mu0
  | .lam i j => if h : (i : ℕ) < M then w (.lam ⟨i, h⟩ j) else 0
  | .lam0 i => if h : (i : ℕ) < M then w (.lam0 ⟨i, h⟩) else 0
  | .th i j v => if h : (i : ℕ) < M then w (.th ⟨i, h⟩ j v) else 0
  | .th0 i j => if h : (i : ℕ) < M then w (.th0 ⟨i, h⟩ j) else 0

private theorem abs_padF_le {M M' dstar e : ℕ} {α : ℝ} (hα : 0 ≤ α) {w : TwoLayerIdx M dstar e → ℝ}
    (hw : ∀ i, |w i| ≤ α) (p : TwoLayerIdx M' dstar e) : |padF w p| ≤ α := by
  cases p <;> simp only [padF] <;> (try split_ifs) <;> first | exact hw _ | simpa using hα

/-- Padding with zero coefficients does not change the network. -/
private theorem twoLayerEval_padF {σ : ℝ → ℝ} {M M' dstar e : ℕ} (hM : M ≤ M')
    (w : TwoLayerIdx M dstar e → ℝ) (y : Fin e → ℝ) :
    twoLayerEval σ (padF (M' := M') w) y = twoLayerEval σ w y := by
  unfold twoLayerEval
  have h0 : padF (M' := M') w .mu0 = w .mu0 := by simp [padF]
  rw [h0]
  congr 1
  refine (Fintype.sum_of_injective (Fin.castLE hM) (Fin.castLE_injective hM) _ _ ?_ ?_).symm
  · intro i hi
    have : ¬ (i : ℕ) < M := fun h => hi ⟨⟨i, h⟩, Fin.ext rfl⟩
    simp [padF, this]
  · intro i
    simp [padF]

/-- A network of `H^(l)` with `M` outer nodes is also a network with `M' ≥ M` outer nodes, the
extra nodes having coefficient `0`, and the coefficient bound `α` is kept. -/
theorem exists_hierNetEval_eq_of_le {σ : ℝ → ℝ} {M M' dstar d K : ℕ} (hM : M ≤ M') {α : ℝ}
    (hα : 0 ≤ α) (l : ℕ) (w : HierNetIdx M dstar d K l → ℝ) (hw : ∀ i, |w i| ≤ α) :
    ∃ w' : HierNetIdx M' dstar d K l → ℝ, (∀ i, |w' i| ≤ α) ∧
      hierNetEval σ l w' = hierNetEval σ l w := by
  induction l with
  | zero =>
    exact ⟨padF w, abs_padF_le hα hw, funext fun x => twoLayerEval_padF hM w x⟩
  | succ l ih =>
    have h : ∀ (k : Fin K) (j : Fin dstar), ∃ v : HierNetIdx M' dstar d K l → ℝ,
        (∀ i, |v i| ≤ α) ∧ hierNetEval σ l v = hierNetEval σ l (fun i => w (k, .inr (j, i))) :=
      fun k j => ih _ fun i => hw _
    choose v hv1 hv2 using h
    refine ⟨fun
      | (k, .inl i) => padF (fun i => w (k, .inl i)) i
      | (k, .inr (j, i)) => v k j i, ?_, ?_⟩
    · rintro (⟨k, i | ⟨j, i⟩⟩)
      · exact abs_padF_le hα (fun i => hw _) i
      · exact hv1 k j i
    · funext x
      simp only [hierNetEval]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← twoLayerEval_padF (σ := σ) hM (fun i => w (k, .inl i))]
      congr 1
      funext j
      exact congrFun (hv2 k j) x

/-- The sieve `Λ(H^(l))` grows with the number of outer nodes and with the bound `α`. -/
theorem nnSieve_mono {σ : ℝ → ℝ} {M M' dstar d K l : ℕ} {α α' : ℝ} (hM : M ≤ M')
    (hα0 : 0 ≤ α) (hα : α ≤ α') :
    nnSieve σ M dstar d K l α ⊆ nnSieve σ M' dstar d K l α' := by
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨w', hw', h⟩ := exists_hierNetEval_eq_of_le (σ := σ) hM hα0 l w hw
  exact ⟨w', fun i => (hw' i).trans hα, by funext x; simp only [h]⟩

end Adversarial
