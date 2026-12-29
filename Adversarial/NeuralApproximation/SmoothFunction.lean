/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/

import Adversarial.NeuralApproximation.CubeNetwork
import Adversarial.NeuralApproximation.Taylor

/-!
# Bauer and Kohler, Theorem 2

Tools for the proof:
- `exists_twoLayerEval_eq_sum`: `B` networks in `F_{M,d*,e,α}` with `μ₀ = 0` pack into one network
  in `F_{M·B,d*,e,α}` whose value is the sum and whose coefficients keep the common type bounds.
- `TwoLayerBounded.mono`: the type bounds can be weakened.
- `exists_measure_le_of_disjoint`: of `K` disjoint measurable sets, one has probability at most
  `1/K`.

The theorem, `exists_abs_twoLayerEval_sub_le_of_holderSmooth` (Supplement A pp. 19–21): the cube
`[-a, a]^{d*}` is covered by a grid of `(M+1)^{d*}` cubes of side `h = 2a/M`, shifted by
`τ ∈ [0, h]^{d*}`. Each cube carries Lemma 7's network for the Taylor polynomial of `f` at its
center (`exists_cubeBlock`), and the network is their sum. A point of `[-a, a]^{d*}` at distance at
least `δ = aη/(2d*M)` from every grid line is in `cubeInner` of one cube and in `cubeOuter` of the
others (`exists_cube`). The shift is chosen one coordinate at a time among `⌊2d*/η⌋₊` candidates by
the pigeonhole (`exists_shift`), so that the strips around the grid lines have probability at most
`η` (item 50 of `docs/Deviations.md`).
-/

open MeasureTheory
open scoped Nat

namespace Adversarial

/-- The packed coefficients: node `i` of `F_{M·B}` is node `j` of block `b`, where
`(j, b) = finProdFinEquiv.symm i`; `μ₀ = 0`. -/
private def packW {M dstar e B : ℕ} (w : Fin B → TwoLayerIdx M dstar e → ℝ) :
    TwoLayerIdx (M * B) dstar e → ℝ
  | .mu i => w (finProdFinEquiv.symm i).2 (.mu (finProdFinEquiv.symm i).1)
  | .mu0 => 0
  | .lam i j => w (finProdFinEquiv.symm i).2 (.lam (finProdFinEquiv.symm i).1 j)
  | .lam0 i => w (finProdFinEquiv.symm i).2 (.lam0 (finProdFinEquiv.symm i).1)
  | .th i j v => w (finProdFinEquiv.symm i).2 (.th (finProdFinEquiv.symm i).1 j v)
  | .th0 i j => w (finProdFinEquiv.symm i).2 (.th0 (finProdFinEquiv.symm i).1 j)

/-- `B` networks with `μ₀ = 0` pack into one network of `M * B` nodes computing their sum. -/
theorem exists_twoLayerEval_eq_sum {M dstar e B : ℕ} (σ : ℝ → ℝ)
    (w : Fin B → TwoLayerIdx M dstar e → ℝ)
    (h0 : ∀ b, w b .mu0 = 0) :
    ∃ W : TwoLayerIdx (M * B) dstar e → ℝ, (∀ x, twoLayerEval σ W x = ∑ b, twoLayerEval σ (w b) x) ∧
      ∀ bμ bl bθ : ℝ, 0 ≤ bμ → (∀ b, TwoLayerBounded (w b) bμ bl bθ) →
      TwoLayerBounded W bμ bl bθ := by
  refine ⟨packW w, fun x => ?_, fun bμ bl bθ hμ hw => ?_⟩
  · simp only [twoLayerEval, packW, h0, add_zero]
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    simp only [Equiv.symm_apply_apply]
  · refine ⟨fun i => (hw _).1 _, by simpa [packW] using hμ, fun i j => (hw _).2.2.1 _ _,
      fun i => (hw _).2.2.2.1 _, fun i j v => (hw _).2.2.2.2.1 _ _ _,
      fun i j => (hw _).2.2.2.2.2 _ _⟩

/-- Type bounds can be weakened. -/
theorem TwoLayerBounded.mono {M dstar e : ℕ} {w : TwoLayerIdx M dstar e → ℝ}
    {bμ bl bθ bμ' bl' bθ' : ℝ}
    (h : TwoLayerBounded w bμ bl bθ) (hμ : bμ ≤ bμ') (hl : bl ≤ bl') (hθ : bθ ≤ bθ') :
    TwoLayerBounded w bμ' bl' bθ' := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨fun i => (h1 i).trans hμ, h2.trans hμ, fun i j => (h3 i j).trans hl,
    fun i => (h4 i).trans hl, fun i j v => (h5 i j v).trans hθ, fun i j => (h6 i j).trans hθ⟩

/-- Of `K` pairwise disjoint measurable sets, one has probability at most `1/K`. -/
theorem exists_measure_le_of_disjoint {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] {K : ℕ} (hK : 0 < K) (S : Fin K → Set α)
    (hS : ∀ k, MeasurableSet (S k)) (hdisj : Pairwise (Function.onFun Disjoint S)) :
    ∃ k, ν (S k) ≤ ENNReal.ofReal (1 / K) := by
  by_contra hcon
  push Not at hcon
  have hsum : ∑ k, ν (S k) ≤ 1 := by
    have h := measure_iUnion (μ := ν) hdisj hS
    rw [tsum_fintype] at h
    rw [← h]
    exact prob_le_one
  have hne : (Finset.univ : Finset (Fin K)).Nonempty := ⟨⟨0, hK⟩, Finset.mem_univ _⟩
  have hlt := ENNReal.sum_lt_sum_of_nonempty hne (fun k _ => hcon k)
  have hK' : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  have hone : ∑ _k : Fin K, ENNReal.ofReal (1 / K) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      mul_one_div_cancel hK', ENNReal.ofReal_one]
  rw [hone] at hlt
  exact absurd (hlt.trans_le hsum) (lt_irrefl 1)

/-! ### The shifted grid -/

/-- The strip of width `2δ` around the grid lines `-a - h + g h + τ`, `g ≤ M + 1`, of
coordinate `v`. It is open. -/
private def strip {d : ℕ} (M : ℕ) (a h δ τ : ℝ) (v : Fin d) : Set (Fin d → ℝ) :=
  {x | ∃ g : Fin (M + 2), |x v - (-a - h + (g : ℕ) * h + τ)| < δ}

/-- The lower corner `loᵢ v = -a - h + iᵥ h + τᵥ` of cube `i` of the grid shifted by `τ`. -/
private def gridLo {d M : ℕ} (a h : ℝ) (τ : Fin d → ℝ) (i : Fin d → Fin (M + 1)) :
    Fin d → ℝ :=
  fun v => -a - h + (i v : ℕ) * h + τ v

/-- The center of cube `i`. -/
private noncomputable def gridCenter {d M : ℕ} (a h : ℝ) (τ : Fin d → ℝ) (i : Fin d → Fin (M + 1)) :
    Fin d → ℝ :=
  fun v => gridLo a h τ i v + h / 2

/-- One coordinate: a point of `[-a, a]` at distance at least `δ` from every grid line lies in
the inner part of one cell. The edges `y = ±a` and shifts `τ` up to `h` are allowed. -/
private lemma exists_gridCell {M : ℕ} {a h δ τ y : ℝ} (hh : 0 < h) (hMh : (M : ℝ) * h = 2 * a)
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ h) (hy : |y| ≤ a) (hδ : 0 < δ)
    (hg : ∀ g : Fin (M + 2), δ ≤ |y - (-a - h + (g : ℕ) * h + τ)|) :
    ∃ i : Fin (M + 1), -a - h + (i : ℕ) * h + τ + δ ≤ y ∧
      y ≤ -a - h + (i : ℕ) * h + τ + h - δ := by
  obtain ⟨hy1, hy2⟩ := abs_le.mp hy
  have hr0 : 0 ≤ (y - (-a - h + τ)) / h := div_nonneg (by linarith) hh.le
  obtain ⟨i, hi⟩ : ∃ i : ℕ, i = ⌊(y - (-a - h + τ)) / h⌋₊ := ⟨_, rfl⟩
  have hi1 : (i : ℝ) * h ≤ y - (-a - h + τ) := by
    have h1 := Nat.floor_le hr0
    rwa [← hi, le_div_iff₀ hh] at h1
  have hi2 : y - (-a - h + τ) < ((i : ℝ) + 1) * h := by
    have h1 := Nat.lt_floor_add_one ((y - (-a - h + τ)) / h)
    rwa [← hi, div_lt_iff₀ hh] at h1
  have hiM1 : i ≤ M + 1 := by
    have h1 : (i : ℝ) * h ≤ ((M : ℝ) + 1) * h := by linarith
    have h2 : (i : ℝ) ≤ M + 1 := le_of_mul_le_mul_right h1 hh
    exact_mod_cast h2
  have hlow : δ ≤ |y - (-a - h + (i : ℝ) * h + τ)| := hg ⟨i, by omega⟩
  rw [abs_of_nonneg (by linarith)] at hlow
  have hiM : i ≤ M := by
    by_contra hcon
    have h1 : (M : ℝ) + 1 ≤ i := by exact_mod_cast (by omega : M + 1 ≤ i)
    have h2 := mul_le_mul_of_nonneg_right h1 hh.le
    linarith
  have hup : δ ≤ |y - (-a - h + ((i + 1 : ℕ) : ℝ) * h + τ)| := hg ⟨i + 1, by omega⟩
  push_cast at hup
  rw [abs_of_neg (by linarith)] at hup
  refine ⟨⟨i, by omega⟩, ?_, ?_⟩
  · show -a - h + (i : ℝ) * h + τ + δ ≤ y
    linarith
  · show y ≤ -a - h + (i : ℝ) * h + τ + h - δ
    linarith

/-- A point of `[-a, a]^d` outside the strips lies in `cubeInner` of a cube `i` and in
`cubeOuter` of every other cube. Since `cubeInner` and `cubeOuter` of one cube are disjoint for
`δ > 0`, the cube `i` is unique. -/
private lemma exists_cube {d M : ℕ} {a h δ : ℝ} {τ : Fin d → ℝ} (hh : 0 < h)
    (hMh : (M : ℝ) * h = 2 * a) (hτ0 : ∀ v, 0 ≤ τ v) (hτ1 : ∀ v, τ v ≤ h) (hδ : 0 < δ)
    {x : Fin d → ℝ} (hx : ∀ v, |x v| ≤ a) (hxS : ∀ v, x ∉ strip M a h δ (τ v) v) :
    ∃ i : Fin d → Fin (M + 1), x ∈ cubeInner (gridLo a h τ i) h δ ∧
      ∀ j, j ≠ i → x ∈ cubeOuter (gridLo a h τ j) h δ := by
  have hcell : ∀ v, ∃ i : Fin (M + 1), -a - h + (i : ℕ) * h + τ v + δ ≤ x v ∧
      x v ≤ -a - h + (i : ℕ) * h + τ v + h - δ := fun v =>
    exists_gridCell hh hMh (hτ0 v) (hτ1 v) (hx v) hδ fun g => not_lt.mp fun hg => hxS v ⟨g, hg⟩
  choose i hi1 hi2 using hcell
  refine ⟨i, fun v => ⟨hi1 v, hi2 v⟩, fun j hj => ?_⟩
  obtain ⟨v, hv⟩ := Function.ne_iff.mp hj
  have hv' : (j v : ℕ) ≠ (i v : ℕ) := fun h' => hv (Fin.ext h')
  refine ⟨v, ?_⟩
  simp only [gridLo]
  rcases Nat.lt_or_gt_of_ne hv' with hlt | hgt
  · right
    have h1 : ((j v : ℕ) : ℝ) + 1 ≤ (i v : ℕ) := by exact_mod_cast hlt
    have h2 := mul_le_mul_of_nonneg_right h1 hh.le
    linarith [hi1 v]
  · left
    have h1 : ((i v : ℕ) : ℝ) + 1 ≤ (j v : ℕ) := by exact_mod_cast hgt
    have h2 := mul_le_mul_of_nonneg_right h1 hh.le
    linarith [hi2 v]

/-- The corners and centers of the grid lie in `[-3a, 3a]`. -/
private lemma gridLo_bounds {d M : ℕ} {a h : ℝ} {τ : Fin d → ℝ} (hh : 0 ≤ h)
    (hh2 : h ≤ 2 * a) (hMh : (M : ℝ) * h = 2 * a) (hτ0 : ∀ v, 0 ≤ τ v)
    (hτ1 : ∀ v, τ v ≤ h) (i : Fin d → Fin (M + 1)) (v : Fin d) :
    |gridLo a h τ i v| ≤ 3 * a ∧ |gridCenter a h τ i v| ≤ 3 * a := by
  have hi0 : (0 : ℝ) ≤ (i v : ℕ) := Nat.cast_nonneg _
  have hiM : ((i v : ℕ) : ℝ) ≤ M := by exact_mod_cast Nat.lt_succ_iff.mp (i v).2
  have h1 : 0 ≤ ((i v : ℕ) : ℝ) * h := mul_nonneg hi0 hh
  have h2 : ((i v : ℕ) : ℝ) * h ≤ M * h := mul_le_mul_of_nonneg_right hiM hh
  have h3 := hτ0 v
  have h4 := hτ1 v
  simp only [gridCenter, gridLo]
  constructor <;> rw [abs_le] <;> constructor <;> linarith

private lemma norm_gridLo_le {d M : ℕ} {a h : ℝ} {τ : Fin d → ℝ} (hh : 0 ≤ h)
    (hh2 : h ≤ 2 * a) (hMh : (M : ℝ) * h = 2 * a) (hτ0 : ∀ v, 0 ≤ τ v)
    (hτ1 : ∀ v, τ v ≤ h) (i : Fin d → Fin (M + 1)) : ‖gridLo a h τ i‖ ≤ 3 * a :=
  (pi_norm_le_iff_of_nonneg (by linarith)).mpr fun v => by
    rw [Real.norm_eq_abs]
    exact (gridLo_bounds hh hh2 hMh hτ0 hτ1 i v).1

/-- On `cubeInner lo h δ`, the distance to the center is at most `h/2`. -/
private lemma norm_sub_center_le {d : ℕ} {lo x : Fin d → ℝ} {h δ : ℝ} (hh : 0 ≤ h)
    (hδ : 0 ≤ δ) (hx : x ∈ cubeInner lo h δ) : ‖x - fun v => lo v + h / 2‖ ≤ h / 2 :=
  (pi_norm_le_iff_of_nonneg (by linarith)).mpr fun v => by
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
    have h1 := (hx v).1
    have h2 := (hx v).2
    constructor <;> linarith

/-! ### The strips and the pigeonhole -/

private lemma isOpen_strip {d : ℕ} (M : ℕ) (a h δ τ : ℝ) (v : Fin d) :
    IsOpen (strip M a h δ τ v) := by
  have e : strip M a h δ τ v = ⋃ g : Fin (M + 2),
      {x : Fin d → ℝ | |x v - (-a - h + (g : ℕ) * h + τ)| < δ} := by
    ext x
    rw [Set.mem_iUnion]
    exact Iff.rfl
  rw [e]
  exact isOpen_iUnion fun g => isOpen_lt (by fun_prop) continuous_const

/-- Strips with shifts `2kδ ≠ 2k'δ`, `k, k' < K`, `2Kδ ≤ h`, are disjoint. -/
private lemma disjoint_strip {d M K : ℕ} {a h δ : ℝ} (v : Fin d) (hδ : 0 < δ) (hh : 0 < h)
    (hKδ : 2 * K * δ ≤ h) {k k' : ℕ} (hk : k < K) (hk' : k' < K) (hne : k ≠ k') :
    Disjoint (strip M a h δ (2 * k * δ) v) (strip M a h δ (2 * k' * δ) v) := by
  rw [Set.disjoint_left]
  rintro x ⟨g, hg⟩ ⟨g', hg'⟩
  obtain ⟨hg1, hg2⟩ := abs_lt.mp hg
  obtain ⟨hg1', hg2'⟩ := abs_lt.mp hg'
  have hkK : ((k : ℝ) + 1) * δ ≤ K * δ :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hδ.le
  have hk'K : ((k' : ℝ) + 1) * δ ≤ K * δ :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hk') hδ.le
  have hk0 : 0 ≤ (k : ℝ) * δ := mul_nonneg (Nat.cast_nonneg k) hδ.le
  have hk'0 : 0 ≤ (k' : ℝ) * δ := mul_nonneg (Nat.cast_nonneg k') hδ.le
  rcases lt_trichotomy (g : ℕ) (g' : ℕ) with hlt | heq | hgt
  · have h1 : (((g : ℕ) : ℝ) + 1) * h ≤ (g' : ℕ) * h :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hlt) hh.le
    linarith
  · rw [← heq] at hg1' hg2'
    rcases Nat.lt_or_gt_of_ne hne with hlt' | hgt'
    · have h1 : ((k : ℝ) + 1) * δ ≤ k' * δ :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hlt') hδ.le
      linarith
    · have h1 : ((k' : ℝ) + 1) * δ ≤ k * δ :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hgt') hδ.le
      linarith
  · have h1 : (((g' : ℕ) : ℝ) + 1) * h ≤ (g : ℕ) * h :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hgt) hh.le
    linarith

/-- The count of shifted grids, `K = ⌊2d/η⌋₊`, is at least `2`, and `1/K ≤ η/d`. -/
private lemma inv_floor_le {d : ℕ} {η : ℝ} (hd : 1 ≤ d) (hη : 0 < η) (hη1 : η ≤ 1) :
    2 ≤ ⌊2 * (d : ℝ) / η⌋₊ ∧ 1 / (⌊2 * (d : ℝ) / η⌋₊ : ℝ) ≤ η / d := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hx : 2 * (d : ℝ) ≤ 2 * d / η := le_div_self (by positivity) hη hη1
  have hK2 : 2 ≤ ⌊2 * (d : ℝ) / η⌋₊ := Nat.le_floor (by push_cast; linarith)
  refine ⟨hK2, ?_⟩
  have hK0 : (0 : ℝ) < ⌊2 * (d : ℝ) / η⌋₊ := by
    have h1 : (2 : ℝ) ≤ ⌊2 * (d : ℝ) / η⌋₊ := by exact_mod_cast hK2
    linarith
  have hlt := Nat.lt_floor_add_one (2 * (d : ℝ) / η)
  have h1 : 2 * (d : ℝ) < η * (⌊2 * (d : ℝ) / η⌋₊ + 1) := by
    calc 2 * (d : ℝ) = η * (2 * d / η) := (mul_div_cancel₀ _ hη.ne').symm
      _ < η * (⌊2 * (d : ℝ) / η⌋₊ + 1) := mul_lt_mul_of_pos_left hlt hη
  rw [div_le_div_iff₀ hK0 (by linarith)]
  linarith

/-- `2Kδ ≤ h` for `K = ⌊2d/η⌋₊`, `δ = aη/(2dM)`, and `h = 2a/M`. -/
private lemma two_floor_mul_le {d M : ℕ} {a η : ℝ} (hd : 1 ≤ d) (hM : 0 < (M : ℝ))
    (ha : 0 < a) (hη : 0 < η) :
    2 * (⌊2 * (d : ℝ) / η⌋₊ : ℝ) * (a * η / (2 * d * M)) ≤ 2 * a / M := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hK := Nat.floor_le (by positivity : 0 ≤ 2 * (d : ℝ) / η)
  have hKη : (⌊2 * (d : ℝ) / η⌋₊ : ℝ) * η ≤ 2 * d := by rwa [le_div_iff₀ hη] at hK
  have e1 : 2 * (⌊2 * (d : ℝ) / η⌋₊ : ℝ) * (a * η / (2 * d * M)) =
      (⌊2 * (d : ℝ) / η⌋₊ * η) * (a / (d * M)) := by
    field_simp
  have e2 : 2 * a / M = (2 * d) * (a / (d * M)) := by
    field_simp
  rw [e1, e2]
  exact mul_le_mul_of_nonneg_right hKη (by positivity)

/-- The pigeonhole over the shifts, one coordinate at a time (item 50 of `docs/Deviations.md`):
shifts `τᵥ ∈ [0, h]` whose strips have total probability at most `η`. -/
private lemma exists_shift {d : ℕ} (ν : Measure (Fin d → ℝ)) [IsProbabilityMeasure ν] (M : ℕ)
    {a h δ η : ℝ} {K : ℕ} (hK : 0 < K) (hδ : 0 < δ) (hh : 0 < h) (hKδ : 2 * K * δ ≤ h)
    (hKη : (d : ℝ) * (1 / K) ≤ η) :
    ∃ τ : Fin d → ℝ, (∀ v, 0 ≤ τ v) ∧ (∀ v, τ v ≤ h) ∧
      ν (⋃ v, strip M a h δ (τ v) v) ≤ ENNReal.ofReal η := by
  have hv : ∀ v : Fin d, ∃ k : Fin K,
      ν (strip M a h δ (2 * (k : ℕ) * δ) v) ≤ ENNReal.ofReal (1 / K) := fun v =>
    exists_measure_le_of_disjoint ν hK (fun k : Fin K => strip M a h δ (2 * (k : ℕ) * δ) v)
      (fun k => (isOpen_strip M a h δ _ v).measurableSet)
      (fun k k' hne => disjoint_strip v hδ hh hKδ k.2 k'.2 (Fin.val_injective.ne hne))
  choose k hk using hv
  refine ⟨fun v => 2 * (k v : ℕ) * δ, fun v => ?_, fun v => ?_, ?_⟩
  · exact mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) hδ.le
  · have h1 : ((k v : ℕ) : ℝ) ≤ K := by exact_mod_cast (k v).2.le
    have h2 := mul_le_mul_of_nonneg_right h1 hδ.le
    show 2 * ((k v : ℕ) : ℝ) * δ ≤ h
    linarith
  · refine (measure_iUnion_fintype_le ν _).trans ?_
    calc ∑ v, ν (strip M a h δ (2 * (k v : ℕ) * δ) v)
        ≤ ∑ _v : Fin d, ENNReal.ofReal (1 / K) := Finset.sum_le_sum fun v _ => hk v
      _ = ENNReal.ofReal (d * (1 / K)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ ≤ ENNReal.ofReal η := ENNReal.ofReal_le_ofReal hKη

/-! ### The weight bounds -/

/-- `M^e ≤ M^{e'}/η` for `e ≤ e'`, `M ≥ 1`, and `0 < η ≤ 1`. -/
private lemma rpow_le_rpow_div {Mr η e e' : ℝ} (hM : 1 ≤ Mr) (hη : 0 < η) (hη1 : η ≤ 1)
    (he : e ≤ e') : Mr ^ e ≤ Mr ^ e' / η :=
  (Real.rpow_le_rpow_of_exponent_le hM he).trans
    (le_div_self (Real.rpow_nonneg (by linarith) _) hη hη1)

/-- The `μ` bound: `c₂₀ S M^{Np} ≤ c₂₀ c κ^q M^{d+p(2N+3)+1}/η`, from `S ≤ c a^q`,
`a ≤ κM`, and `q ≤ p`. -/
private lemma mu_le {d N q : ℕ} {p c₂₀ κ S cT a Mr η : ℝ} (hp : 0 < p) (hqp : (q : ℝ) ≤ p)
    (hκ : 1 ≤ κ) (hcT : 0 ≤ cT) (hS0 : 0 ≤ S) (hS : S ≤ cT * a ^ q) (ha : 1 ≤ a)
    (haM : a ≤ κ * Mr) (hM : 1 ≤ Mr) (hη : 0 < η) (hη1 : η ≤ 1) :
    c₂₀ * S * Mr ^ ((N : ℝ) * p) ≤
      max c₂₀ 0 * cT * κ ^ q * (Mr ^ ((d : ℝ) + p * (2 * N + 3) + 1) / η) := by
  have hM0 : 0 < Mr := by linarith
  have hκ0 : 0 ≤ κ := by linarith
  have hc : 0 ≤ max c₂₀ 0 := le_max_right _ _
  have hY : 0 ≤ Mr ^ ((N : ℝ) * p) := Real.rpow_nonneg hM0.le _
  have h1 : a ^ q ≤ κ ^ q * Mr ^ q := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by linarith) haM q
  have h2 : Mr ^ q ≤ Mr ^ p := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hM hqp
  have h3 : S ≤ cT * κ ^ q * Mr ^ p := by
    have h4 : a ^ q ≤ κ ^ q * Mr ^ p :=
      h1.trans (mul_le_mul_of_nonneg_left h2 (pow_nonneg hκ0 q))
    calc S ≤ cT * a ^ q := hS
      _ ≤ cT * (κ ^ q * Mr ^ p) := mul_le_mul_of_nonneg_left h4 hcT
      _ = cT * κ ^ q * Mr ^ p := by ring
  have h5 : Mr ^ p * Mr ^ ((N : ℝ) * p) ≤ Mr ^ ((d : ℝ) + p * (2 * N + 3) + 1) / η := by
    rw [← Real.rpow_add hM0]
    refine rpow_le_rpow_div hM hη hη1 ?_
    have h6 : 0 ≤ p * N := mul_nonneg hp.le (Nat.cast_nonneg N)
    have h7 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith
  have hk : 0 ≤ max c₂₀ 0 * cT * κ ^ q := mul_nonneg (mul_nonneg hc hcT) (pow_nonneg hκ0 q)
  calc c₂₀ * S * Mr ^ ((N : ℝ) * p) ≤ max c₂₀ 0 * S * Mr ^ ((N : ℝ) * p) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hS0) hY
    _ ≤ max c₂₀ 0 * (cT * κ ^ q * Mr ^ p) * Mr ^ ((N : ℝ) * p) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hc) hY
    _ = max c₂₀ 0 * cT * κ ^ q * (Mr ^ p * Mr ^ ((N : ℝ) * p)) := by ring
    _ ≤ max c₂₀ 0 * cT * κ ^ q * (Mr ^ ((d : ℝ) + p * (2 * N + 3) + 1) / η) :=
        mul_le_mul_of_nonneg_left h5 hk

/-- The `λ` bound: `c₂₅ M^{d+p(N+2)} ≤ c₂₅ M^{d+p(2N+3)+1}/η`. -/
private lemma lam_le {d N : ℕ} {p c₂₅ Mr η : ℝ} (hp : 0 < p) (hM : 1 ≤ Mr) (hη : 0 < η)
    (hη1 : η ≤ 1) :
    c₂₅ * Mr ^ ((d : ℝ) + p * (N + 2)) ≤
      max c₂₅ 0 * (Mr ^ ((d : ℝ) + p * (2 * N + 3) + 1) / η) := by
  have hX : 0 ≤ Mr ^ ((d : ℝ) + p * (N + 2)) := Real.rpow_nonneg (by linarith) _
  have h1 : Mr ^ ((d : ℝ) + p * (N + 2)) ≤ Mr ^ ((d : ℝ) + p * (2 * N + 3) + 1) / η := by
    refine rpow_le_rpow_div hM hη hη1 ?_
    have h2 : 0 ≤ p * N := mul_nonneg hp.le (Nat.cast_nonneg N)
    linarith
  exact (mul_le_mul_of_nonneg_right (le_max_left _ _) hX).trans
    (mul_le_mul_of_nonneg_left h1 (le_max_right _ _))

/-- The `θ` bound: `(1 + ‖lo‖ + |h|)(1 + 1/δ) ≤ 6(κ + 2d) M/η` for `‖lo‖ ≤ 3a`, `|h| ≤ 2a`,
`δ = aη/(2dM)`, and `a ≤ κM`; the `a` cancels. -/
private lemma th_le {d N : ℕ} {p c₂₅ κ a Mr η δ h : ℝ} {lo : Fin d → ℝ} (hd : 1 ≤ d)
    (hκ : 1 ≤ κ) (ha : 1 ≤ a) (haM : a ≤ κ * Mr) (hM : 1 ≤ Mr) (hη : 0 < η) (hη1 : η ≤ 1)
    (hlo : ‖lo‖ ≤ 3 * a) (hh : |h| ≤ 2 * a) (hδ : δ = a * η / (2 * d * Mr)) :
    c₂₅ * (1 + ‖lo‖ + |h|) * (1 + 1 / δ) * Mr ^ ((d : ℝ) + p * (2 * N + 3)) ≤
      6 * (κ + 2 * d) * max c₂₅ 0 * (Mr ^ ((d : ℝ) + p * (2 * N + 3) + 1) / η) := by
  have hM0 : 0 < Mr := by linarith
  have ha0 : 0 < a := by linarith
  have hκ0 : 0 < κ := by linarith
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hX : 0 ≤ Mr ^ ((d : ℝ) + p * (2 * N + 3)) := Real.rpow_nonneg hM0.le _
  have hXM : Mr ^ ((d : ℝ) + p * (2 * N + 3) + 1) = Mr ^ ((d : ℝ) + p * (2 * N + 3)) * Mr :=
    Real.rpow_add_one hM0.ne' _
  have hF0 : 0 ≤ (1 + ‖lo‖ + |h|) * (1 + 1 / δ) := by positivity
  have h1 : 1 + ‖lo‖ + |h| ≤ 6 * a := by linarith
  have h2 : 6 * a * (1 + 1 / δ) = 6 * a + 12 * d * Mr / η := by
    rw [hδ]
    field_simp
    ring
  have h3 : a ≤ κ * Mr / η := haM.trans (le_div_self (by positivity) hη hη1)
  have h4 : (1 + ‖lo‖ + |h|) * (1 + 1 / δ) ≤ 6 * (κ + 2 * d) * Mr / η := by
    have h5 : (1 + ‖lo‖ + |h|) * (1 + 1 / δ) ≤ 6 * a * (1 + 1 / δ) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    have h6 : 6 * (κ + 2 * d) * Mr / η = 6 * (κ * Mr / η) + 12 * d * Mr / η := by ring
    linarith
  calc c₂₅ * (1 + ‖lo‖ + |h|) * (1 + 1 / δ) * Mr ^ ((d : ℝ) + p * (2 * N + 3))
      = c₂₅ * ((1 + ‖lo‖ + |h|) * (1 + 1 / δ) * Mr ^ ((d : ℝ) + p * (2 * N + 3))) := by ring
    _ ≤ max c₂₅ 0 * ((1 + ‖lo‖ + |h|) * (1 + 1 / δ) * Mr ^ ((d : ℝ) + p * (2 * N + 3))) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg hF0 hX)
    _ ≤ max c₂₅ 0 * (6 * (κ + 2 * d) * Mr / η * Mr ^ ((d : ℝ) + p * (2 * N + 3))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4 hX) (le_max_right _ _)
    _ = 6 * (κ + 2 * d) * max c₂₅ 0 * (Mr ^ ((d : ℝ) + p * (2 * N + 3) + 1) / η) := by
        rw [hXM]
        ring

/-- Each block's bounds by type, weakened to the common bound `c₁₄ M^{d+p(2N+3)+1}/η`. -/
private lemma twoLayerBounded_uniform {K d N q : ℕ} {w : TwoLayerIdx K d d → ℝ}
    {p c₂₀ c₂₅ c₁₄ κ S cT a Mr η δ h : ℝ} {lo : Fin d → ℝ}
    (hd : 1 ≤ d) (hp : 0 < p) (hqp : (q : ℝ) ≤ p) (hκ : 1 ≤ κ) (hcT : 0 ≤ cT)
    (hS0 : 0 ≤ S) (hS : S ≤ cT * a ^ q) (ha : 1 ≤ a) (haM : a ≤ κ * Mr) (hM : 1 ≤ Mr)
    (hη : 0 < η) (hη1 : η ≤ 1) (hlo : ‖lo‖ ≤ 3 * a) (hh : |h| ≤ 2 * a)
    (hδ : δ = a * η / (2 * d * Mr))
    (hc₁₄ : c₁₄ = max c₂₀ 0 * cT * κ ^ q + max c₂₅ 0 + 6 * (κ + 2 * d) * max c₂₅ 0)
    (hw : TwoLayerBounded w (c₂₀ * S * Mr ^ ((N : ℝ) * p)) (c₂₅ * Mr ^ ((d : ℝ) + p * (N + 2)))
      (c₂₅ * (1 + ‖lo‖ + |h|) * (1 + 1 / δ) * Mr ^ ((d : ℝ) + p * (2 * N + 3)))) :
    TwoLayerBounded w (c₁₄ * (Mr ^ ((d : ℝ) + p * (2 * N + 3) + 1) / η))
      (c₁₄ * (Mr ^ ((d : ℝ) + p * (2 * N + 3) + 1) / η))
      (c₁₄ * (Mr ^ ((d : ℝ) + p * (2 * N + 3) + 1) / η)) := by
  have hZ : 0 ≤ Mr ^ ((d : ℝ) + p * (2 * N + 3) + 1) / η :=
    div_nonneg (Real.rpow_nonneg (by linarith) _) hη.le
  have hκ0 : 0 ≤ κ := by linarith
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have t1 : 0 ≤ max c₂₀ 0 * cT * κ ^ q * (Mr ^ ((d : ℝ) + p * (2 * N + 3) + 1) / η) :=
    mul_nonneg (mul_nonneg (mul_nonneg (le_max_right _ _) hcT) (pow_nonneg hκ0 q)) hZ
  have t2 : 0 ≤ max c₂₅ 0 * (Mr ^ ((d : ℝ) + p * (2 * N + 3) + 1) / η) :=
    mul_nonneg (le_max_right _ _) hZ
  have t3 : 0 ≤ 6 * (κ + 2 * d) * max c₂₅ 0 * (Mr ^ ((d : ℝ) + p * (2 * N + 3) + 1) / η) :=
    mul_nonneg (mul_nonneg (by linarith) (le_max_right _ _)) hZ
  have hsum : c₁₄ * (Mr ^ ((d : ℝ) + p * (2 * N + 3) + 1) / η) =
      max c₂₀ 0 * cT * κ ^ q * (Mr ^ ((d : ℝ) + p * (2 * N + 3) + 1) / η) +
        max c₂₅ 0 * (Mr ^ ((d : ℝ) + p * (2 * N + 3) + 1) / η) +
        6 * (κ + 2 * d) * max c₂₅ 0 * (Mr ^ ((d : ℝ) + p * (2 * N + 3) + 1) / η) := by
    rw [hc₁₄]
    ring
  refine hw.mono ?_ ?_ ?_
  · have h1 := mu_le (d := d) (N := N) (c₂₀ := c₂₀) hp hqp hκ hcT hS0 hS ha haM hM hη hη1
    linarith
  · have h1 := lam_le (d := d) (N := N) (c₂₅ := c₂₅) hp hM hη hη1
    linarith
  · have h1 := th_le (p := p) (N := N) (c₂₅ := c₂₅) hd hκ ha haM hM hη hη1 hlo hh hδ
    linarith

/-! ### The error bound -/

/-- (39) at a center in `[-3a, 3a]^d`: `absCoeffSum ≤ c a^q`. -/
private lemma absCoeffSum_center_le {d q : ℕ} {B a cT : ℝ} {f : (Fin d → ℝ) → ℝ}
    (hfb : DerivBounded q B f) (ha : 1 ≤ a)
    (hcT : cT = ((q : ℝ) + 1) * (2 * ((d : ℝ) + 1)) ^ q * max B 0 * 3 ^ q)
    {c : Fin d → ℝ} (hc : ∀ v, |c v| ≤ 3 * a) :
    absCoeffSum (taylorPoly q f c) ≤ cT * a ^ q := by
  have h := absCoeffSum_taylorPoly_le hfb (by linarith : 1 ≤ 3 * a) hc
  have h0 : 0 ≤ ((q : ℝ) + 1) * (2 * ((d : ℝ) + 1)) ^ q := by positivity
  have h3 : 0 ≤ (3 * a) ^ q := pow_nonneg (by linarith) _
  calc absCoeffSum (taylorPoly q f c)
      ≤ ((q : ℝ) + 1) * (2 * ((d : ℝ) + 1)) ^ q * B * (3 * a) ^ q := h
    _ ≤ ((q : ℝ) + 1) * (2 * ((d : ℝ) + 1)) ^ q * max B 0 * (3 * a) ^ q :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left _ _) h0) h3
    _ = cT * a ^ q := by
        rw [hcT, mul_pow]
        ring

/-- Lemma 7's interior term at cube `i`: `c₂₂ S a^{N+3} M^{-p} ≤ c₂₂ c a^{N+q+3} M^{-p}`. -/
private lemma inner_err_le {N q : ℕ} {c₂₂ S cT a Y : ℝ} (hS0 : 0 ≤ S) (hS : S ≤ cT * a ^ q)
    (ha : 1 ≤ a) (hY : 0 ≤ Y) :
    c₂₂ * S * a ^ (N + 3) * Y ≤ max c₂₂ 0 * cT * (a ^ (N + q + 3) * Y) := by
  have hc : 0 ≤ max c₂₂ 0 := le_max_right _ _
  have hA : 0 ≤ a ^ (N + 3) * Y := mul_nonneg (pow_nonneg (by linarith) _) hY
  have e : a ^ (N + q + 3) = a ^ q * a ^ (N + 3) := by
    rw [← pow_add]
    congr 1
    omega
  calc c₂₂ * S * a ^ (N + 3) * Y = c₂₂ * S * (a ^ (N + 3) * Y) := by ring
    _ ≤ max c₂₂ 0 * S * (a ^ (N + 3) * Y) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hS0) hA
    _ ≤ max c₂₂ 0 * (cT * a ^ q) * (a ^ (N + 3) * Y) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hS hc) hA
    _ = max c₂₂ 0 * cT * (a ^ (N + q + 3) * Y) := by
        rw [e]
        ring

/-- Lemma 7's exterior term at one cube: `c₂₃ S Y ≤ c₂₃ c a^q Y`. -/
private lemma outer_each_le {q : ℕ} {c₂₃ S cT a Y : ℝ} (hS0 : 0 ≤ S) (hS : S ≤ cT * a ^ q)
    (hY : 0 ≤ Y) : c₂₃ * S * Y ≤ max c₂₃ 0 * cT * a ^ q * Y := by
  calc c₂₃ * S * Y ≤ max c₂₃ 0 * S * Y :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hS0) hY
    _ ≤ max c₂₃ 0 * (cT * a ^ q) * Y :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hS (le_max_right _ _)) hY
    _ = max c₂₃ 0 * cT * a ^ q * Y := by ring

/-- The other cubes together: `(M+1)^d c₂₃ c a^q M^{-d-2p} ≤ 2^d c₂₃ c a^{N+q+3} M^{-p}`. -/
private lemma outer_err_le {d N q : ℕ} {p c₂₃ cT a Mr : ℝ} (hp : 0 < p) (hcT : 0 ≤ cT)
    (ha : 1 ≤ a) (hM : 1 ≤ Mr) :
    (Mr + 1) ^ d * (max c₂₃ 0 * cT * a ^ q * Mr ^ (-((d : ℝ) + 2 * p))) ≤
      2 ^ d * max c₂₃ 0 * cT * (a ^ (N + q + 3) * Mr ^ (-p)) := by
  have hM0 : 0 < Mr := by linarith
  have ha0 : 0 ≤ a := by linarith
  have hk : 0 ≤ max c₂₃ 0 * cT := mul_nonneg (le_max_right _ _) hcT
  have h1 : (Mr + 1) ^ d ≤ 2 ^ d * Mr ^ d := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by linarith) (by linarith) d
  have h2 : Mr ^ d * Mr ^ (-((d : ℝ) + 2 * p)) = Mr ^ (-(2 * p)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hM0]
    congr 1
    ring
  have h3 : Mr ^ (-(2 * p)) ≤ Mr ^ (-p) := Real.rpow_le_rpow_of_exponent_le hM (by linarith)
  have h4 : a ^ q ≤ a ^ (N + q + 3) := pow_le_pow_right₀ ha (by omega)
  have hY : 0 ≤ Mr ^ (-((d : ℝ) + 2 * p)) := Real.rpow_nonneg hM0.le _
  have hkq : 0 ≤ max c₂₃ 0 * cT * a ^ q := mul_nonneg hk (pow_nonneg ha0 _)
  calc (Mr + 1) ^ d * (max c₂₃ 0 * cT * a ^ q * Mr ^ (-((d : ℝ) + 2 * p)))
      = max c₂₃ 0 * cT * a ^ q * ((Mr + 1) ^ d * Mr ^ (-((d : ℝ) + 2 * p))) := by ring
    _ ≤ max c₂₃ 0 * cT * a ^ q * ((2 ^ d * Mr ^ d) * Mr ^ (-((d : ℝ) + 2 * p))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 hY) hkq
    _ = 2 ^ d * (max c₂₃ 0 * cT) * (a ^ q * (Mr ^ d * Mr ^ (-((d : ℝ) + 2 * p)))) := by ring
    _ = 2 ^ d * (max c₂₃ 0 * cT) * (a ^ q * Mr ^ (-(2 * p))) := by rw [h2]
    _ ≤ 2 ^ d * (max c₂₃ 0 * cT) * (a ^ (N + q + 3) * Mr ^ (-p)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul h4 h3 (Real.rpow_nonneg hM0.le _) (pow_nonneg ha0 _))
          (mul_nonneg (pow_nonneg zero_le_two _) hk)
    _ = 2 ^ d * max c₂₃ 0 * cT * (a ^ (N + q + 3) * Mr ^ (-p)) := by ring

/-- Lemma 8 at the center: `(C/q!) ‖x − c‖^p ≤ (C/q!) a^{N+q+3} M^{-p}` for
`‖x − c‖ ≤ a/M`, using `p ≤ q + 1` (that is, `s ≤ 1`) and `a ≥ 1`. -/
private lemma taylor_err_le {N q : ℕ} {p C r a Mr : ℝ} (hp : 0 < p) (hpq : p ≤ q + 1)
    (hr0 : 0 ≤ r) (hr : r ≤ a / Mr) (ha : 1 ≤ a) (hM : 0 < Mr) :
    C / (q ! : ℝ) * r ^ p ≤ max C 0 / (q ! : ℝ) * (a ^ (N + q + 3) * Mr ^ (-p)) := by
  have ha0 : 0 ≤ a := by linarith
  have hq : (0 : ℝ) < q ! := by exact_mod_cast Nat.factorial_pos q
  have hc : 0 ≤ max C 0 / (q ! : ℝ) := div_nonneg (le_max_right _ _) hq.le
  have h1 : r ^ p ≤ (a / Mr) ^ p := Real.rpow_le_rpow hr0 hr hp.le
  have h2 : (a / Mr) ^ p = a ^ p * Mr ^ (-p) := by
    rw [Real.div_rpow ha0 hM.le, Real.rpow_neg hM.le, div_eq_mul_inv]
  have h3 : a ^ p ≤ a ^ (N + q + 3) := by
    rw [← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le ha ?_
    have h4 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    push_cast
    linarith
  have h5 : r ^ p ≤ a ^ (N + q + 3) * Mr ^ (-p) :=
    (h1.trans h2.le).trans (mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hM.le _))
  calc C / (q ! : ℝ) * r ^ p ≤ max C 0 / (q ! : ℝ) * r ^ p :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_max_left _ _) hq.le)
          (Real.rpow_nonneg hr0 _)
    _ ≤ max C 0 / (q ! : ℝ) * (a ^ (N + q + 3) * Mr ^ (-p)) :=
        mul_le_mul_of_nonneg_left h5 hc

/-- The error at a point of cube `i`: the block of `i` against `P`, `P` against `f`, and the
other blocks. -/
private lemma abs_sum_sub_le {ι : Type*} [Fintype ι] [DecidableEq ι] (F : ι → ℝ) (i : ι)
    {P y e₁ e₂ e₃ : ℝ} (h₁ : |F i - P| ≤ e₁) (h₂ : |P - y| ≤ e₂)
    (h₃ : ∀ j, j ≠ i → |F j| ≤ e₃) (he₃ : 0 ≤ e₃) :
    |∑ j, F j - y| ≤ e₁ + e₂ + Fintype.card ι * e₃ := by
  have hrest : |∑ j ∈ Finset.univ.erase i, F j| ≤ Fintype.card ι * e₃ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun j hj => h₃ j (Finset.ne_of_mem_erase hj)).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ _) he₃
  have e : ∑ j, F j - y = (F i - P) + (P - y) + ∑ j ∈ Finset.univ.erase i, F j := by
    rw [← Finset.add_sum_erase Finset.univ F (Finset.mem_univ i)]
    ring
  rw [e]
  have t1 := abs_add_le ((F i - P) + (P - y)) (∑ j ∈ Finset.univ.erase i, F j)
  have t2 := abs_add_le (F i - P) (P - y)
  linarith

/-! ### One block per cube -/

/-- The block of cube `i` (Supplement A p. 19): Lemma 7 for the Taylor polynomial of `f` at the
center of the cube, with the common weight bound `c₁₄ Z` and the error terms in the form that
`exists_abs_twoLayerEval_sub_le_of_holderSmooth` sums. `hL7` is Lemma 7 at fixed `M` and `a`, with
`p = q + s`. -/
private lemma exists_cubeBlock {dstar N q M : ℕ} {s B κ c₂₀ c₂₂ c₂₃ c₂₅ cT c₁₄ Z a η h δ : ℝ}
    {σ : ℝ → ℝ} {f : (Fin dstar → ℝ) → ℝ} {τ : Fin dstar → ℝ}
    (hL7 : ∀ P : MvPolynomial (Fin dstar) ℝ, P.totalDegree ≤ N →
      ∀ (lo : Fin dstar → ℝ) (h δ : ℝ), 0 < δ →
      ∃ w : TwoLayerIdx ((dstar + N).choose dstar * (N + 1)) dstar dstar → ℝ, w .mu0 = 0 ∧
        TwoLayerBounded w (c₂₀ * absCoeffSum P * (M : ℝ) ^ ((N : ℝ) * ((q : ℝ) + s)))
          (c₂₅ * (M : ℝ) ^ ((dstar : ℝ) + ((q : ℝ) + s) * (N + 2)))
          (c₂₅ * (1 + ‖lo‖ + |h|) * (1 + 1 / δ) *
            (M : ℝ) ^ ((dstar : ℝ) + ((q : ℝ) + s) * (2 * N + 3))) ∧
        (∀ x ∈ cubeInner lo h δ, (∀ v, |x v| ≤ a) →
          |twoLayerEval σ w x - MvPolynomial.eval x P| ≤
            c₂₂ * absCoeffSum P * a ^ (N + 3) * (M : ℝ) ^ (-((q : ℝ) + s))) ∧
        ∀ x ∈ cubeOuter lo h δ, |twoLayerEval σ w x| ≤
          c₂₃ * absCoeffSum P * (M : ℝ) ^ (-((dstar : ℝ) + 2 * ((q : ℝ) + s))))
    (hd : 1 ≤ dstar) (hqN : q ≤ N) (hs : 0 < s) (hκ : 1 ≤ κ)
    (hfb : DerivBounded q B f)
    (hcT : cT = ((q : ℝ) + 1) * (2 * ((dstar : ℝ) + 1)) ^ q * max B 0 * 3 ^ q)
    (hc₁₄ : c₁₄ = max c₂₀ 0 * cT * κ ^ q + max c₂₅ 0 + 6 * (κ + 2 * dstar) * max c₂₅ 0)
    (hZ : Z = (M : ℝ) ^ ((dstar : ℝ) + ((q : ℝ) + s) * (2 * N + 3) + 1) / η)
    (ha : 1 ≤ a) (haM : a ≤ κ * M) (hM : (1 : ℝ) ≤ M) (hη : 0 < η) (hη1 : η ≤ 1)
    (hh : 0 < h) (hh2 : h ≤ 2 * a) (hMh : (M : ℝ) * h = 2 * a) (hδ : 0 < δ)
    (hδ_def : δ = a * η / (2 * dstar * M)) (hτ0 : ∀ v, 0 ≤ τ v) (hτ1 : ∀ v, τ v ≤ h)
    (i : Fin dstar → Fin (M + 1)) :
    ∃ w : TwoLayerIdx ((dstar + N).choose dstar * (N + 1)) dstar dstar → ℝ, w .mu0 = 0 ∧
      TwoLayerBounded w (c₁₄ * Z) (c₁₄ * Z) (c₁₄ * Z) ∧
      (∀ x ∈ cubeInner (gridLo a h τ i) h δ, (∀ v, |x v| ≤ a) →
        |twoLayerEval σ w x - MvPolynomial.eval x (taylorPoly q f (gridCenter a h τ i))| ≤
          max c₂₂ 0 * cT * (a ^ (N + q + 3) * (M : ℝ) ^ (-((q : ℝ) + s)))) ∧
      ∀ x ∈ cubeOuter (gridLo a h τ i) h δ, |twoLayerEval σ w x| ≤
        max c₂₃ 0 * cT * a ^ q * (M : ℝ) ^ (-((dstar : ℝ) + 2 * ((q : ℝ) + s))) := by
  have hp : 0 < (q : ℝ) + s := by positivity
  have hqp : (q : ℝ) ≤ (q : ℝ) + s := by linarith
  have hM0 : (0 : ℝ) < M := by linarith
  have hcT0 : 0 ≤ cT := by
    rw [hcT]
    have := le_max_right B 0
    positivity
  have hS := absCoeffSum_center_le hfb ha hcT fun v =>
    (gridLo_bounds hh.le hh2 hMh hτ0 hτ1 i v).2
  have hS0 := absCoeffSum_nonneg (taylorPoly q f (gridCenter a h τ i))
  have hlo := norm_gridLo_le hh.le hh2 hMh hτ0 hτ1 i
  obtain ⟨w, hw0, hwB, hwin, hwout⟩ := hL7 (taylorPoly q f (gridCenter a h τ i))
    ((totalDegree_taylorPoly_le q f _).trans hqN) (gridLo a h τ i) h δ hδ
  refine ⟨w, hw0, ?_, fun x hx hxa => (hwin x hx hxa).trans ?_,
    fun x hx => (hwout x hx).trans ?_⟩
  · rw [hZ]
    exact twoLayerBounded_uniform hd hp hqp hκ hcT0 hS0 hS ha haM hM hη hη1 hlo
      (by rw [abs_of_pos hh]; exact hh2) hδ_def hc₁₄ hwB
  · exact inner_err_le hS0 hS ha (Real.rpow_nonneg hM0.le _)
  · exact outer_each_le hS0 hS (Real.rpow_nonneg hM0.le _)

/-- **B&K Theorem 2** (article p. 2281; proof in Supplement A pp. 19–21). Departures from the
printed statement:
- (a) `a ≤ κM` in place of `a ≤ M`; `κ = 1` gives the printed form (item 49 of
  `docs/Deviations.md`).
- (b) `η ∈ (0, 1]` in place of `(0, 1)`.
- (c) One bound `c₁₄ M^(d*+p(2N+3)+1)/η` for all coefficients, in place of per-type bounds
  (item 49 of `docs/Deviations.md`).
- (d) `DerivBounded` is global, where B&K bound the derivatives only on `[-2a, 2a]^{d*}`.
- (e) `HolderSmooth` uses sup norms.
- (f) `E` is not stated to be measurable, so `ν E` is read as an outer measure.

The hypothesis `hs1 : s ≤ 1` is B&K's assumption. -/
theorem exists_abs_twoLayerEval_sub_le_of_holderSmooth {dstar N q : ℕ} {s C B κ : ℝ} {σ : ℝ → ℝ}
    (hd : 1 ≤ dstar)
    (hqN : q ≤ N) (hs : 0 < s) (hs1 : s ≤ 1) (hσ : AdmissibleActivation N σ)
    (hκ : 1 ≤ κ) :
    ∃ c₁₃ c₁₄ : ℝ, ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → ∀ a : ℝ, 1 ≤ a → a ≤ κ * M →
      ∀ η : ℝ, 0 < η → η ≤ 1 → ∀ ν : Measure (Fin dstar → ℝ), IsProbabilityMeasure ν →
      ∀ f : (Fin dstar → ℝ) → ℝ, HolderSmooth q s C f → DerivBounded q B f →
      ∃ w : TwoLayerIdx ((dstar + N).choose dstar * (N + 1) * (M + 1) ^ dstar) dstar dstar → ℝ,
        (∀ i, |w i| ≤ c₁₄ * (M : ℝ) ^ ((dstar : ℝ) + ((q : ℝ) + s) * (2 * N + 3) + 1) / η) ∧
        ∃ E : Set (Fin dstar → ℝ), ν E ≤ ENNReal.ofReal η ∧
          ∀ x, (∀ v, |x v| ≤ a) → x ∉ E →
            |twoLayerEval σ w x - f x| ≤ c₁₃ * a ^ (N + q + 3) * (M : ℝ) ^ (-((q : ℝ) + s)) := by
  obtain ⟨t, ht⟩ := hσ.2.2.2.2.2.1
  have hp : 0 < (q : ℝ) + s := by positivity
  obtain ⟨c₂₀, c₂₂, c₂₃, c₂₅, M₁, hL7⟩ := exists_localPolyNet (d := dstar) hσ ht hp
  -- the constants: `cT a^q` bounds `absCoeffSum` of the Taylor polynomials ((39))
  obtain ⟨cT, hcT⟩ : ∃ cT : ℝ,
      cT = ((q : ℝ) + 1) * (2 * ((dstar : ℝ) + 1)) ^ q * max B 0 * 3 ^ q := ⟨_, rfl⟩
  have hcT0 : 0 ≤ cT := by
    rw [hcT]
    have := le_max_right B 0
    positivity
  obtain ⟨c₁₄, hc₁₄⟩ : ∃ c : ℝ,
      c = max c₂₀ 0 * cT * κ ^ q + max c₂₅ 0 + 6 * (κ + 2 * dstar) * max c₂₅ 0 := ⟨_, rfl⟩
  refine ⟨max c₂₂ 0 * cT + max C 0 / (q ! : ℝ) + 2 ^ dstar * max c₂₃ 0 * cT, c₁₄, max M₁ 1,
    fun M hM a ha haM η hη hη1 ν hν f hf hfb => ?_⟩
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (le_max_right M₁ 1).trans hM
  have hM0 : (0 : ℝ) < M := by linarith
  -- the grid: side `h = 2a/M`, strips of half-width `δ = aη/(2d*M)`
  obtain ⟨h, hh_def⟩ : ∃ h : ℝ, h = 2 * a / M := ⟨_, rfl⟩
  obtain ⟨δ, hδ_def⟩ : ∃ δ : ℝ, δ = a * η / (2 * dstar * M) := ⟨_, rfl⟩
  have hh : 0 < h := by
    rw [hh_def]
    positivity
  have hδ : 0 < δ := by
    rw [hδ_def]
    positivity
  have hMh : (M : ℝ) * h = 2 * a := by
    rw [hh_def]
    field_simp
  have hh2 : h ≤ 2 * a := by
    rw [hh_def]
    exact div_le_self (by linarith) hM1
  have hhalf : h / 2 = a / M := by
    rw [hh_def]
    ring
  -- the shift
  obtain ⟨hK2, hKinv⟩ := inv_floor_le hd hη hη1
  have hKδ : 2 * (⌊2 * (dstar : ℝ) / η⌋₊ : ℝ) * δ ≤ h := by
    rw [hδ_def, hh_def]
    exact two_floor_mul_le hd hM0 (by linarith) hη
  have hKη : (dstar : ℝ) * (1 / ⌊2 * (dstar : ℝ) / η⌋₊) ≤ η := by
    have hd0 : (0 : ℝ) < dstar := by exact_mod_cast hd
    calc (dstar : ℝ) * (1 / ⌊2 * (dstar : ℝ) / η⌋₊) ≤ dstar * (η / dstar) :=
          mul_le_mul_of_nonneg_left hKinv hd0.le
      _ = η := by field_simp
  obtain ⟨τ, hτ0, hτ1, hE⟩ := exists_shift ν M (a := a) (by omega) hδ hh hKδ hKη
  -- one block per cube
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ,
      Z = (M : ℝ) ^ ((dstar : ℝ) + ((q : ℝ) + s) * (2 * N + 3) + 1) / η := ⟨_, rfl⟩
  choose w hw0 hwB hwin hwout using fun i =>
    exists_cubeBlock (hL7 M ((le_max_left _ _).trans hM) a ha) hd hqN hs hκ hfb hcT hc₁₄ hZ ha
      haM hM1 hη hη1 hh hh2 hMh hδ hδ_def hτ0 hτ1 i
  -- pack the blocks: `Fin ((M + 1) ^ d*) ≃ (Fin d* → Fin (M + 1))`
  obtain ⟨W, hWeval, hWB⟩ :=
    exists_twoLayerEval_eq_sum σ (fun b => w (finFunctionFinEquiv.symm b)) fun b => hw0 _
  have hZ0 : 0 ≤ c₁₄ * Z := by
    have h1 : 0 ≤ Z := by
      rw [hZ]
      exact div_nonneg (Real.rpow_nonneg hM0.le _) hη.le
    have h2 : 0 ≤ c₁₄ := by
      rw [hc₁₄]
      have h3 : 0 ≤ max c₂₀ 0 * cT * κ ^ q :=
        mul_nonneg (mul_nonneg (le_max_right _ _) hcT0) (pow_nonneg (by linarith) q)
      have h4 : 0 ≤ 6 * (κ + 2 * dstar) * max c₂₅ 0 :=
        mul_nonneg (by positivity) (le_max_right _ _)
      have h5 := le_max_right c₂₅ 0
      linarith
    exact mul_nonneg h2 h1
  refine ⟨W, fun j => ?_, ⋃ v, strip M a h δ (τ v) v, hE, fun x hxa hxE => ?_⟩
  · have hj := TwoLayerBounded.abs_le (hWB _ _ _ hZ0 fun b => hwB _) j
    rw [max_self, max_self, hZ, ← mul_div_assoc] at hj
    exact hj
  · have hsum : ∑ b, twoLayerEval σ (w (finFunctionFinEquiv.symm b)) x =
        ∑ i, twoLayerEval σ (w i) x :=
      Equiv.sum_comp finFunctionFinEquiv.symm (fun i => twoLayerEval σ (w i) x)
    rw [hWeval, hsum]
    have hxS : ∀ v, x ∉ strip M a h δ (τ v) v := fun v hv =>
      hxE (Set.mem_iUnion.mpr ⟨v, hv⟩)
    obtain ⟨i, hin, hout⟩ := exists_cube hh hMh hτ0 hτ1 hδ hxa hxS
    have hr : ‖x - gridCenter a h τ i‖ ≤ a / M := by
      rw [← hhalf]
      exact norm_sub_center_le hh.le hδ.le hin
    have hT := abs_sub_eval_taylorPoly_le hs.le hf (gridCenter a h τ i) x
    rw [abs_sub_comm] at hT
    have h2 := taylor_err_le (N := N) (q := q) (C := C) hp (by linarith) (norm_nonneg _) hr ha hM0
    have h3 := outer_err_le (d := dstar) (N := N) (q := q) (c₂₃ := c₂₃) hp hcT0 ha hM1
    have he₃ : 0 ≤ max c₂₃ 0 * cT * a ^ q * (M : ℝ) ^ (-((dstar : ℝ) + 2 * ((q : ℝ) + s))) :=
      mul_nonneg (mul_nonneg (mul_nonneg (le_max_right _ _) hcT0) (pow_nonneg (by linarith) _))
        (Real.rpow_nonneg hM0.le _)
    have hcomb := abs_sum_sub_le (fun i => twoLayerEval σ (w i) x) i (hwin i x hin hxa)
      hT (fun j hj => hwout j x (hout j hj)) he₃
    have hcard : (Fintype.card (Fin dstar → Fin (M + 1)) : ℝ) = ((M : ℝ) + 1) ^ dstar := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
      push_cast
      ring
    rw [hcard] at hcomb
    calc |∑ i, twoLayerEval σ (w i) x - f x|
        ≤ _ := hcomb
      _ ≤ max c₂₂ 0 * cT * (a ^ (N + q + 3) * (M : ℝ) ^ (-((q : ℝ) + s))) +
          max C 0 / (q ! : ℝ) * (a ^ (N + q + 3) * (M : ℝ) ^ (-((q : ℝ) + s))) +
          2 ^ dstar * max c₂₃ 0 * cT * (a ^ (N + q + 3) * (M : ℝ) ^ (-((q : ℝ) + s))) :=
        add_le_add (add_le_add le_rfl h2) h3
      _ = _ := by ring

end Adversarial
