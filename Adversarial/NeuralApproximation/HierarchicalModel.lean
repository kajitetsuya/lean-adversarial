/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/

import Adversarial.NeuralApproximation.SmoothFunction
import Adversarial.NeuralApproximation.Discriminator

/-!
# Bauer and Kohler, Theorem 3

Tools for the induction (Supplement A pp. 21–24):
- `exists_twoLayerEval_eq_comp_linear`: a network on `ℝ^{d*}` composed with a linear map
  `x ↦ (∑ᵥ A_{iv} xᵥ)ᵢ` is a network on `ℝ^d`; `A` is folded into the inner weights `θ`.
- `exists_hierNetEval_succ_eq_sum`: networks `g_k` and `H^(l)` networks `F_{k,j}` assemble into one
  `H^(l+1)` network (the definition of `HierNetIdx`).
- `HierModel.abs_le`: a model is bounded by `(K + 1)B`.

The induction, `exists_abs_hierNetEval_sub_le_of_tendsto` (B&K Theorem 3 when `Mₙ → ∞`), by
induction on `HierModel`:
- Level `0` (`approxConclusion_zero`): Theorem 2 for `f` against `ν.map S`, `S x = (∑ᵥ A_{iv} xᵥ)ᵢ`,
  on the cube `[-κaₙ, κaₙ]^{d*}`, `κ = max 1 (d · ∑|A_{iv}|)`; the exceptional set is `S⁻¹ Ẽ`.
- Level `l + 1` (`approxConclusion_succ`): the induction hypothesis for every `F_{k,j}` with
  `c' = c/((K + 1)(d* + 1))`, and Theorem 2 for every `g_k` on the fixed cube
  `[-b, b]^{d*}`, `b = max 1 (B + c₃₂)`, against the pushforward of `ν` by the inner
  approximation. The error adds the Lipschitz term of `g_k` and Theorem 2's error.

The results for L1:
- `hierModelApproximation` (L1): by cases on whether `Mₙ` is bounded. If bounded,
  `exists_abs_hierNetEval_sub_le_of_bounded` gives the zero network with `E = ∅`. If unbounded,
  monotonicity gives `Mₙ → ∞`, `exists_abs_hierNetEval_sub_le_of_tendsto` applies, and `n₀` is
  enlarged so that `c₁₄ ≤ log n`.
- `Setting.exists_mem_nnSieve_discDistSq_oracle_le`: Proposition S.3.b without `hL1`.
-/

namespace Adversarial

open MeasureTheory

/-- The coefficients of `w` with the linear map `A` folded into the inner weights:
`θ'ᵢⱼᵥ = ∑ₖ θᵢⱼₖ A_{kv}`, every other coefficient copied. -/
private def linW {M dstar d : ℕ} (w : TwoLayerIdx M dstar dstar → ℝ) (A : Fin dstar → Fin d → ℝ) :
    TwoLayerIdx M dstar d → ℝ
  | .mu i => w (.mu i)
  | .mu0 => w .mu0
  | .lam i j => w (.lam i j)
  | .lam0 i => w (.lam0 i)
  | .th i j v => ∑ k, w (.th i j k) * A k v
  | .th0 i j => w (.th0 i j)

/-- A network on `ℝ^{d*}` composed with a linear map `ℝ^d → ℝ^{d*}` is a network on `ℝ^d`. -/
theorem exists_twoLayerEval_eq_comp_linear {M dstar d : ℕ} (σ : ℝ → ℝ)
    {w : TwoLayerIdx M dstar dstar → ℝ}
    {β : ℝ} (hw : ∀ i, |w i| ≤ β) {A : Fin dstar → Fin d → ℝ} {Amax : ℝ} (hAmax : 0 ≤ Amax)
    (hA : ∀ i v, |A i v| ≤ Amax) :
    ∃ w' : TwoLayerIdx M dstar d → ℝ,
      (∀ x, twoLayerEval σ w' x = twoLayerEval σ w fun i => ∑ v, A i v * x v) ∧
      ∀ i, |w' i| ≤ (dstar * Amax + 1) * β := by
  have hβ : 0 ≤ β := (abs_nonneg _).trans (hw .mu0)
  have hdA : 0 ≤ (dstar : ℝ) * Amax := mul_nonneg (Nat.cast_nonneg _) hAmax
  refine ⟨linW w A, fun x => ?_, fun i => ?_⟩
  · have key : ∀ i j, ∑ v, linW w A (.th i j v) * x v =
        ∑ k, w (.th i j k) * ∑ v, A k v * x v := fun i j => by
      simp only [linW, Finset.sum_mul, Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    simp only [twoLayerEval, key]
    rfl
  · have h1 : β ≤ (dstar * Amax + 1) * β := by
      rw [add_mul, one_mul]
      linarith [mul_nonneg hdA hβ]
    cases i with
    | th i j v =>
      calc |linW w A (.th i j v)| ≤ ∑ k : Fin dstar, |w (.th i j k) * A k v| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k : Fin dstar, β * Amax := Finset.sum_le_sum fun k _ => by
            rw [abs_mul]
            exact mul_le_mul (hw _) (hA _ _) (abs_nonneg _) hβ
        _ = dstar * Amax * β := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
        _ ≤ (dstar * Amax + 1) * β := by
            rw [add_mul, one_mul]
            linarith
    | mu i => exact (hw _).trans h1
    | mu0 => exact (hw _).trans h1
    | lam i j => exact (hw _).trans h1
    | lam0 i => exact (hw _).trans h1
    | th0 i j => exact (hw _).trans h1

/-- Networks `g_k` and `H^(l)` networks `F_{k,j}` assemble into one `H^(l+1)` network. -/
theorem exists_hierNetEval_succ_eq_sum {M dstar d K l : ℕ} (σ : ℝ → ℝ)
    (g : Fin K → TwoLayerIdx M dstar dstar → ℝ)
    (F : Fin K → Fin dstar → HierNetIdx M dstar d K l → ℝ) :
    ∃ w : HierNetIdx M dstar d K (l + 1) → ℝ,
      (∀ x, hierNetEval σ (l + 1) w x = ∑ k, twoLayerEval σ (g k) fun j =>
        hierNetEval σ l (F k j) x) ∧
      ∀ β : ℝ, (∀ k i, |g k i| ≤ β) → (∀ k j i, |F k j i| ≤ β) → ∀ i, |w i| ≤ β := by
  let w : Fin K × (TwoLayerIdx M dstar dstar ⊕ Fin dstar × HierNetIdx M dstar d K l) → ℝ := fun p =>
    match p.2 with
    | .inl i => g p.1 i
    | .inr ji => F p.1 ji.1 ji.2
  refine ⟨w, fun x => ?_, fun β hg hF => ?_⟩
  · simp only [hierNetEval]
    rfl
  · show ∀ p : Fin K × (TwoLayerIdx M dstar dstar ⊕ Fin dstar × HierNetIdx M dstar d K l), |w p| ≤ β
    rintro ⟨k, i | ⟨j, i⟩⟩
    · exact hg k i
    · exact hF k j i

/-- A hierarchical model is bounded by `(K + 1)B`. -/
theorem HierModel.abs_le {d dstar K q l : ℕ} {s C B : ℝ} {L : NNReal}
    {m : (Fin d → ℝ) → ℝ} (hK : 1 ≤ K) (hm : HierModel dstar K q s C B L l m)
    (x : Fin d → ℝ) : |m x| ≤ (K + 1) * B := by
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  cases hm with
  | zero m a f hf hfb hm =>
    have h := hfb 0 (Nat.zero_le _) (fun i => ∑ v, a i v * x v)
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
    have hB : 0 ≤ B := (abs_nonneg _).trans h
    rw [hm, add_mul, one_mul]
    linarith [mul_nonneg hK0 hB]
  | succ l m g F hg hgb hgL hF hFs hFb hm =>
    have hgx : ∀ k (y : Fin dstar → ℝ), |g k y| ≤ B := fun k y => by
      have h := hgb k 0 (Nat.zero_le _) y
      rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
    have hB : 0 ≤ B := (abs_nonneg _).trans (hgx ⟨0, hK⟩ 0)
    rw [hm]
    calc |∑ k, g k fun j => F k j x| ≤ ∑ k, |g k fun j => F k j x| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin K, B := Finset.sum_le_sum fun k _ => hgx k _
      _ = K * B := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ (K + 1) * B := by
          rw [add_mul, one_mul]
          linarith

/-! ### The induction (Supplement A pp. 21–24) -/

/-- The conclusion of `exists_abs_hierNetEval_sub_le_of_tendsto` for the model `m` of level `l`. -/
private def ApproxConclusion {d : ℕ} (dstar K N q l : ℕ) (s : ℝ) (σ : ℝ → ℝ)
    (ν : Measure (Fin d → ℝ))
    (a : ℕ → ℝ) (M : ℕ → ℕ) (η : ℕ → ℝ) (m : (Fin d → ℝ) → ℝ) : Prop :=
  ∀ c : ℝ, 0 < c → ∃ c₂₉ c₁₄ : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∃ w : HierNetIdx ((dstar + N).choose dstar * (N + 1) * (M n + 1) ^ dstar) dstar d K l → ℝ,
      (∀ i, |w i| ≤
        c₁₄ * (M n : ℝ) ^ ((dstar : ℝ) + ((q : ℝ) + s) * (2 * N + 3) + 1) / η n) ∧
      ∃ E : Set (Fin d → ℝ), ν E ≤ ENNReal.ofReal (c * η n) ∧
        ∀ x, (∀ v, |x v| ≤ a n) → x ∉ E →
          |hierNetEval σ l w x - m x| ≤ c₂₉ * a n ^ (N + q + 3) * (M n : ℝ) ^ (-((q : ℝ) + s))

/-- A union of finitely many sets of measure at most `e` has measure at most `card ι · e`. -/
private lemma measure_iUnion_le_card {ι α : Type*} [Fintype ι] [MeasurableSpace α]
    (μ : Measure α) (S : ι → Set α) {e : ℝ} (h : ∀ i, μ (S i) ≤ ENNReal.ofReal e) :
    μ (⋃ i, S i) ≤ ENNReal.ofReal (Fintype.card ι * e) := by
  refine (measure_iUnion_fintype_le μ S).trans ?_
  calc ∑ i, μ (S i) ≤ ∑ _i : ι, ENNReal.ofReal e := Finset.sum_le_sum fun i _ => h i
    _ = ENNReal.ofReal (Fintype.card ι * e) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]

/-- The weight bound for `η' = min 1 (cη)`: `c₁₄ Z/η' ≤ max c₁₄ 0 (1 + 1/c) Z/η`. -/
private lemma mul_div_min_le {c η Z c₁₄ : ℝ} (hc : 0 < c) (hη : 0 < η) (hη1 : η ≤ 1)
    (hZ : 0 ≤ Z) : c₁₄ * Z / min 1 (c * η) ≤ max c₁₄ 0 * (1 + 1 / c) * Z / η := by
  have hcη : 0 < c * η := mul_pos hc hη
  have hmin : 0 < min 1 (c * η) := lt_min one_pos hcη
  have hc1 : 0 < 1 / c := one_div_pos.mpr hc
  have h1 : 1 / min 1 (c * η) ≤ (1 + 1 / c) / η := by
    rcases min_cases 1 (c * η) with ⟨h, -⟩ | ⟨h, -⟩
    · rw [h, div_one, le_div_iff₀ hη]
      linarith
    · rw [h, div_le_div_iff₀ hcη hη]
      have e : (1 + 1 / c) * (c * η) = c * η + η := by
        field_simp
      linarith
  calc c₁₄ * Z / min 1 (c * η) ≤ max c₁₄ 0 * Z / min 1 (c * η) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hZ) hmin.le
    _ = max c₁₄ 0 * Z * (1 / min 1 (c * η)) := by ring
    _ ≤ max c₁₄ 0 * Z * ((1 + 1 / c) / η) :=
        mul_le_mul_of_nonneg_left h1 (mul_nonneg (le_max_right _ _) hZ)
    _ = max c₁₄ 0 * (1 + 1 / c) * Z / η := by ring

/-! #### Level `0` -/

/-- `|∑ᵥ A_v xᵥ| ≤ max 1 (d Amax) a` on `[-a, a]^d`. -/
private lemma abs_linear_le {d : ℕ} {A x : Fin d → ℝ} {Amax a : ℝ} (hA : ∀ v, |A v| ≤ Amax)
    (ha : 0 ≤ a) (hx : ∀ v, |x v| ≤ a) : |∑ v, A v * x v| ≤ max 1 (d * Amax) * a := by
  calc |∑ v, A v * x v| ≤ ∑ v, |A v * x v| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _v : Fin d, Amax * a := Finset.sum_le_sum fun v _ => by
        rw [abs_mul]
        exact mul_le_mul (hA v) (hx v) (abs_nonneg _) ((abs_nonneg _).trans (hA v))
    _ = d * Amax * a := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
    _ ≤ max 1 (d * Amax) * a := mul_le_mul_of_nonneg_right (le_max_right _ _) ha

/-- Level `0`'s error: `c₁₃ (κa)^k R ≤ max c₁₃ 0 κ^k a^k R`. -/
private lemma err_zero_le {k : ℕ} {c₁₃ κ a R : ℝ} (hκ : 0 ≤ κ) (ha : 0 ≤ a) (hR : 0 ≤ R) :
    c₁₃ * (κ * a) ^ k * R ≤ max c₁₃ 0 * κ ^ k * a ^ k * R := by
  have h : 0 ≤ (κ * a) ^ k * R := mul_nonneg (pow_nonneg (mul_nonneg hκ ha) k) hR
  calc c₁₃ * (κ * a) ^ k * R = c₁₃ * ((κ * a) ^ k * R) := by ring
    _ ≤ max c₁₃ 0 * ((κ * a) ^ k * R) := mul_le_mul_of_nonneg_right (le_max_left _ _) h
    _ = max c₁₃ 0 * κ ^ k * a ^ k * R := by
        rw [mul_pow]
        ring

/-- Level `0`: `m = f ∘ S` with `S x = (∑ᵥ A_{iv} xᵥ)ᵢ`. Theorem 2 for `f`, the pushforward
`ν.map S`, the cube `[-κaₙ, κaₙ]^{d*}` with `κ = max 1 (d · Amax)`, and `η' = min 1 (cηₙ)`; the
exceptional set is `S⁻¹ Ẽ`, and `S` is folded into the inner weights. -/
private lemma approxConclusion_zero {d dstar K q N : ℕ} {s C B : ℝ} {σ : ℝ → ℝ}
    {ν : Measure (Fin d → ℝ)} [IsProbabilityMeasure ν] {m : (Fin d → ℝ) → ℝ}
    {a : ℕ → ℝ} {M : ℕ → ℕ} {η : ℕ → ℝ} (hd1 : 1 ≤ dstar) (hs : 0 < s) (hs1 : s ≤ 1)
    (hqN : q ≤ N) (hσ : AdmissibleActivation N σ) (A : Fin dstar → Fin d → ℝ)
    (f : (Fin dstar → ℝ) → ℝ) (hf : HolderSmooth q s C f)
    (hfb : DerivBounded q B f) (hm : ∀ x, m x = f fun i => ∑ v, A i v * x v)
    (hM : Filter.Tendsto M Filter.atTop Filter.atTop) {n₁ : ℕ}
    (hseq : ∀ n ≥ n₁, 1 ≤ a n ∧ a n ≤ M n ∧ a n ^ (N + q + 3) ≤ (M n : ℝ) ^ ((q : ℝ) + s) ∧
      0 < η n ∧ η n ≤ 1) :
    ApproxConclusion dstar K N q 0 s σ ν a M η m := by
  intro c hc
  obtain ⟨Amax, hAmax⟩ : ∃ x : ℝ, x = ∑ p : Fin dstar × Fin d, |A p.1 p.2| := ⟨_, rfl⟩
  have hAmax0 : 0 ≤ Amax := by
    rw [hAmax]
    exact Finset.sum_nonneg fun p _ => abs_nonneg _
  have hA : ∀ i v, |A i v| ≤ Amax := fun i v => by
    rw [hAmax]
    exact Finset.single_le_sum (f := fun p : Fin dstar × Fin d => |A p.1 p.2|)
      (fun p _ => abs_nonneg _) (Finset.mem_univ (i, v))
  have hκ1 : 1 ≤ max 1 (d * Amax) := le_max_left _ _
  obtain ⟨c₁₃, c₁₄, M₀, hT2⟩ :=
    exists_abs_twoLayerEval_sub_le_of_holderSmooth (C := C) (B := B) hd1 hqN hs hs1 hσ hκ1
  obtain ⟨N₀, hN₀⟩ := Filter.tendsto_atTop_atTop.mp hM M₀
  refine ⟨max c₁₃ 0 * max 1 (d * Amax) ^ (N + q + 3),
    (dstar * Amax + 1) * (max c₁₄ 0 * (1 + 1 / c)), max n₁ N₀, fun n hn => ?_⟩
  obtain ⟨ha1, haM, -, hη, hη1⟩ := hseq n (le_of_max_le_left hn)
  have hMM₀ : M₀ ≤ M n := hN₀ n (le_of_max_le_right hn)
  have hM0 : (0 : ℝ) < M n := by linarith
  have hS : Continuous fun (x : Fin d → ℝ) (i : Fin dstar) => ∑ v, A i v * x v := by
    fun_prop
  have hη' : 0 < min 1 (c * η n) := lt_min one_pos (mul_pos hc hη)
  obtain ⟨w, hw, E', hE', herr⟩ := hT2 (M n) hMM₀ (max 1 (d * Amax) * a n)
    (one_le_mul_of_one_le_of_one_le hκ1 ha1) (mul_le_mul_of_nonneg_left haM (by linarith))
    (min 1 (c * η n)) hη' (min_le_left _ _)
    (ν.map fun x i => ∑ v, A i v * x v) inferInstance f hf hfb
  obtain ⟨w', hw'eval, hw'⟩ := exists_twoLayerEval_eq_comp_linear σ hw hAmax0 hA
  refine ⟨w', fun i => ?_, (fun x i => ∑ v, A i v * x v) ⁻¹' E', ?_, fun x hx hxE => ?_⟩
  · have hZ : 0 ≤ (M n : ℝ) ^ ((dstar : ℝ) + ((q : ℝ) + s) * (2 * N + 3) + 1) :=
      Real.rpow_nonneg hM0.le _
    have hD : 0 ≤ (dstar : ℝ) * Amax + 1 := by positivity
    calc |w' i| ≤ (dstar * Amax + 1) * (c₁₄ *
          (M n : ℝ) ^ ((dstar : ℝ) + ((q : ℝ) + s) * (2 * N + 3) + 1) / min 1 (c * η n)) :=
          hw' i
      _ ≤ (dstar * Amax + 1) * (max c₁₄ 0 * (1 + 1 / c) *
          (M n : ℝ) ^ ((dstar : ℝ) + ((q : ℝ) + s) * (2 * N + 3) + 1) / η n) :=
          mul_le_mul_of_nonneg_left (mul_div_min_le hc hη hη1 hZ) hD
      _ = _ := by ring
  · calc ν ((fun x i => ∑ v, A i v * x v) ⁻¹' E')
        ≤ ν.map (fun x i => ∑ v, A i v * x v) E' := Measure.le_map_apply hS.aemeasurable E'
      _ ≤ ENNReal.ofReal (min 1 (c * η n)) := hE'
      _ ≤ ENNReal.ofReal (c * η n) := ENNReal.ofReal_le_ofReal (min_le_right _ _)
  · have hxS : ∀ i, |∑ v, A i v * x v| ≤ max 1 (d * Amax) * a n := fun i =>
      abs_linear_le (hA i) (by linarith) hx
    have h := herr _ hxS hxE
    show |twoLayerEval σ w' x - m x| ≤ _
    rw [hw'eval, hm]
    exact h.trans (err_zero_le (by linarith) (by linarith) (Real.rpow_nonneg hM0.le _))

/-! #### Level `l + 1` -/

/-- `aₙ^{N+q+3} Mₙ^{-p} ≤ 1` when `aₙ^{N+q+3} ≤ Mₙ^p`. -/
private lemma pow_mul_rpow_neg_le_one {k : ℕ} {a Mr p : ℝ} (hM : 0 < Mr) (h : a ^ k ≤ Mr ^ p) :
    a ^ k * Mr ^ (-p) ≤ 1 := by
  have h1 : 0 < Mr ^ p := Real.rpow_pos_of_pos hM p
  rw [Real.rpow_neg hM.le, ← div_eq_mul_inv, div_le_one h1]
  exact h

/-- The inner error `c₂₉ Y` is bounded by `c₃₂ Y` once `max c₂₉ 0 ≤ c₃₂`. -/
private lemma le_mul_of_max_le {u c₂₉ c₃₂ X R : ℝ} (hu : u ≤ c₂₉ * X * R)
    (hc : max c₂₉ 0 ≤ c₃₂) (hXR : 0 ≤ X * R) : u ≤ c₃₂ * (X * R) := by
  calc u ≤ c₂₉ * X * R := hu
    _ = c₂₉ * (X * R) := by ring
    _ ≤ c₃₂ * (X * R) := mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hc) hXR

/-- The inner approximations stay in the cube: `|ŷ| ≤ |z| + |ŷ - z| ≤ B + c₃₂ Y ≤ b`. -/
private lemma abs_inner_le {y z B c₃₂ Y : ℝ} (hz : |z| ≤ B) (hyz : |y - z| ≤ c₃₂ * Y)
    (hc : 0 ≤ c₃₂) (hY : Y ≤ 1) : |y| ≤ max 1 (B + c₃₂) := by
  have h1 : |y| ≤ |z| + |y - z| := by
    have h := abs_add_le z (y - z)
    rwa [add_sub_cancel] at h
  have h2 : c₃₂ * Y ≤ c₃₂ := mul_le_of_le_one_right hc hY
  have h3 := le_max_right 1 (B + c₃₂)
  linarith

/-- The outer error, one `k`: `c₁₃ b^k R ≤ max c₁₃ 0 b^k (a^k R)` for `a ≥ 1`. -/
private lemma err_outer_le {k : ℕ} {c₁₃ b a R : ℝ} (hb : 0 ≤ b) (ha : 1 ≤ a) (hR : 0 ≤ R) :
    c₁₃ * b ^ k * R ≤ max c₁₃ 0 * b ^ k * (a ^ k * R) := by
  have hbk : 0 ≤ b ^ k := pow_nonneg hb k
  have h1 : R ≤ a ^ k * R := le_mul_of_one_le_left hR (one_le_pow₀ ha)
  calc c₁₃ * b ^ k * R ≤ max c₁₃ 0 * b ^ k * R :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hbk) hR
    _ ≤ max c₁₃ 0 * b ^ k * (a ^ k * R) :=
        mul_le_mul_of_nonneg_left h1 (mul_nonneg (le_max_right _ _) hbk)

/-- One outer function: `|ĝ(y) − g(z)| ≤ e + L r` if `|ĝ(y) − g(y)| ≤ e`, `g` is
`L`-Lipschitz in the sup norm, and `|yⱼ − zⱼ| ≤ r`. -/
private lemma abs_outer_sub_le {dstar : ℕ} {L : NNReal} {g gh : (Fin dstar → ℝ) → ℝ}
    {y z : Fin dstar → ℝ} {e r : ℝ} (hgL : LipschitzWith L g) (hgh : |gh y - g y| ≤ e)
    (hyz : ∀ j, |y j - z j| ≤ r) (hr : 0 ≤ r) : |gh y - g z| ≤ e + L * r := by
  have h1 : dist y z ≤ r := (dist_pi_le_iff hr).mpr fun j => by
    rw [Real.dist_eq]
    exact hyz j
  have h2 : |g y - g z| ≤ L * r := by
    rw [← Real.dist_eq]
    exact (hgL.dist_le_mul y z).trans (mul_le_mul_of_nonneg_left h1 L.coe_nonneg)
  calc |gh y - g z| = |(gh y - g y) + (g y - g z)| := by rw [sub_add_sub_cancel]
    _ ≤ |gh y - g y| + |g y - g z| := abs_add_le _ _
    _ ≤ e + L * r := add_le_add hgh h2

/-- Level `l + 1`'s error at a point: `|∑ₖ ĝₖ(yₖ) − ∑ₖ gₖ(zₖ)| ≤ K (e + L r)`. -/
private lemma abs_sum_outer_sub_le {K dstar : ℕ} {L : NNReal}
    {g gh : Fin K → (Fin dstar → ℝ) → ℝ} {y z : Fin K → Fin dstar → ℝ} {e r : ℝ}
    (hgL : ∀ k, LipschitzWith L (g k)) (hgh : ∀ k, |gh k (y k) - g k (y k)| ≤ e)
    (hyz : ∀ k j, |y k j - z k j| ≤ r) (hr : 0 ≤ r) :
    |∑ k, gh k (y k) - ∑ k, g k (z k)| ≤ K * (e + L * r) := by
  rw [← Finset.sum_sub_distrib]
  calc |∑ k, (gh k (y k) - g k (z k))| ≤ ∑ k, |gh k (y k) - g k (z k)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin K, (e + L * r) :=
        Finset.sum_le_sum fun k _ => abs_outer_sub_le (hgL k) (hgh k) (hyz k) hr
    _ = K * (e + L * r) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Level `l + 1`'s exceptional mass: `K d*` inner sets and `K` preimages, each of mass at most
`c'η`, have mass at most `cη` for `c' = c/((K + 1)(d* + 1))`. -/
private lemma measure_succ_le {d dstar K : ℕ} {ν : Measure (Fin d → ℝ)}
    {E : Fin K → Fin dstar → Set (Fin d → ℝ)} {Φ : Fin K → (Fin d → ℝ) → Fin dstar → ℝ}
    {E' : Fin K → Set (Fin dstar → ℝ)} {c c' η : ℝ}
    (hc' : c' = c / ((K + 1) * (dstar + 1))) (hc : 0 < c) (hη : 0 ≤ η)
    (hΦ : ∀ k, AEMeasurable (Φ k) ν) (hE : ∀ k j, ν (E k j) ≤ ENNReal.ofReal (c' * η))
    (hE' : ∀ k, ν.map (Φ k) (E' k) ≤ ENNReal.ofReal (c' * η)) :
    ν ((⋃ p : Fin K × Fin dstar, E p.1 p.2) ∪ ⋃ k, Φ k ⁻¹' E' k) ≤
      ENNReal.ofReal (c * η) := by
  have hKd : (0 : ℝ) < (K + 1) * (dstar + 1) := by positivity
  have hc'η : 0 ≤ c' * η := by
    rw [hc']
    exact mul_nonneg (div_nonneg hc.le hKd.le) hη
  have h1 : ν (⋃ p : Fin K × Fin dstar, E p.1 p.2) ≤
      ENNReal.ofReal ((K * dstar : ℝ) * (c' * η)) := by
    have h := measure_iUnion_le_card ν (fun p : Fin K × Fin dstar => E p.1 p.2)
      fun p => hE p.1 p.2
    rwa [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul] at h
  have h2 : ν (⋃ k, Φ k ⁻¹' E' k) ≤ ENNReal.ofReal (K * (c' * η)) := by
    have h := measure_iUnion_le_card ν (fun k => Φ k ⁻¹' E' k)
      fun k => (Measure.le_map_apply (hΦ k) (E' k)).trans (hE' k)
    rwa [Fintype.card_fin] at h
  have h3 : (K * dstar : ℝ) * (c' * η) + K * (c' * η) ≤ c * η := by
    have e1 : ((K : ℝ) + 1) * (dstar + 1) * c' = c := by
      rw [hc']
      field_simp
    have e2 : ((K : ℝ) + 1) * (dstar + 1) = K * dstar + K + (dstar + 1) := by ring
    have h4 : (K * dstar + K : ℝ) ≤ (K + 1) * (dstar + 1) := by
      have : (0 : ℝ) ≤ dstar := Nat.cast_nonneg _
      linarith
    calc (K * dstar : ℝ) * (c' * η) + K * (c' * η) = (K * dstar + K) * (c' * η) := by ring
      _ ≤ (K + 1) * (dstar + 1) * (c' * η) := mul_le_mul_of_nonneg_right h4 hc'η
      _ = c * η := by
          rw [← e1]
          ring
  calc ν ((⋃ p : Fin K × Fin dstar, E p.1 p.2) ∪ ⋃ k, Φ k ⁻¹' E' k)
      ≤ ν (⋃ p : Fin K × Fin dstar, E p.1 p.2) + ν (⋃ k, Φ k ⁻¹' E' k) := measure_union_le _ _
    _ ≤ ENNReal.ofReal ((K * dstar : ℝ) * (c' * η)) + ENNReal.ofReal (K * (c' * η)) :=
        add_le_add h1 h2
    _ = ENNReal.ofReal ((K * dstar : ℝ) * (c' * η) + K * (c' * η)) :=
        (ENNReal.ofReal_add (by positivity) (by positivity)).symm
    _ ≤ ENNReal.ofReal (c * η) := ENNReal.ofReal_le_ofReal h3

/-- Level `l + 1`: `m = ∑ₖ gₖ(F_{k,1}, …, F_{k,d*})`. The induction hypothesis for every
`F_{k,j}` with `c' = c/((K + 1)(d* + 1))`; the inner approximations lie in the fixed cube
`[-b, b]^{d*}`, `b = max 1 (B + c₃₂)`; Theorem 2 for each `gₖ` on that cube (`κ = b`) against
the pushforward of `ν` by the inner approximation, with `η' = min 1 (c'ηₙ)`. -/
private lemma approxConclusion_succ {d dstar K q N l : ℕ} {s C B : ℝ} {L : NNReal} {σ : ℝ → ℝ}
    {ν : Measure (Fin d → ℝ)} [IsProbabilityMeasure ν] {m : (Fin d → ℝ) → ℝ}
    {a : ℕ → ℝ} {M : ℕ → ℕ} {η : ℕ → ℝ} (hd1 : 1 ≤ dstar) (hs : 0 < s) (hs1 : s ≤ 1)
    (hqN : q ≤ N) (hσ : AdmissibleActivation N σ) (g : Fin K → (Fin dstar → ℝ) → ℝ)
    (F : Fin K → Fin dstar → (Fin d → ℝ) → ℝ) (hg : ∀ k, HolderSmooth q s C (g k))
    (hgb : ∀ k, DerivBounded q B (g k)) (hgL : ∀ k, LipschitzWith L (g k))
    (hFb : ∀ k j, DerivBounded q B (F k j))
    (hm : ∀ x, m x = ∑ k, g k fun j => F k j x)
    (hM : Filter.Tendsto M Filter.atTop Filter.atTop) {n₁ : ℕ}
    (hseq : ∀ n ≥ n₁, 1 ≤ a n ∧ a n ≤ M n ∧ a n ^ (N + q + 3) ≤ (M n : ℝ) ^ ((q : ℝ) + s) ∧
      0 < η n ∧ η n ≤ 1)
    (ih : ∀ k j, ApproxConclusion dstar K N q l s σ ν a M η (F k j)) :
    ApproxConclusion dstar K N q (l + 1) s σ ν a M η m := by
  intro c hc
  obtain ⟨c', hc'⟩ : ∃ x : ℝ, x = c / ((K + 1) * (dstar + 1)) := ⟨_, rfl⟩
  have hc'0 : 0 < c' := by
    rw [hc']
    positivity
  choose c₂₉ c₁₄ n₀ hih using fun k j => ih k j c' hc'0
  -- the inner constants
  obtain ⟨c₃₂, hc₃₂⟩ : ∃ x : ℝ, x = ∑ p : Fin K × Fin dstar, max (c₂₉ p.1 p.2) 0 := ⟨_, rfl⟩
  obtain ⟨c₁₄i, hc₁₄i⟩ : ∃ x : ℝ, x = ∑ p : Fin K × Fin dstar, max (c₁₄ p.1 p.2) 0 :=
    ⟨_, rfl⟩
  obtain ⟨n₀i, hn₀i⟩ : ∃ x : ℕ, x = ∑ p : Fin K × Fin dstar, n₀ p.1 p.2 := ⟨_, rfl⟩
  have hc₃₂k : ∀ k j, max (c₂₉ k j) 0 ≤ c₃₂ := fun k j => by
    rw [hc₃₂]
    exact Finset.single_le_sum (f := fun p : Fin K × Fin dstar => max (c₂₉ p.1 p.2) 0)
      (fun p _ => le_max_right _ _) (Finset.mem_univ (k, j))
  have hc₃₂0 : 0 ≤ c₃₂ := by
    rw [hc₃₂]
    exact Finset.sum_nonneg fun p _ => le_max_right _ _
  have hc₁₄k : ∀ k j, max (c₁₄ k j) 0 ≤ c₁₄i := fun k j => by
    rw [hc₁₄i]
    exact Finset.single_le_sum (f := fun p : Fin K × Fin dstar => max (c₁₄ p.1 p.2) 0)
      (fun p _ => le_max_right _ _) (Finset.mem_univ (k, j))
  have hc₁₄i0 : 0 ≤ c₁₄i := by
    rw [hc₁₄i]
    exact Finset.sum_nonneg fun p _ => le_max_right _ _
  have hn₀k : ∀ k j, n₀ k j ≤ n₀i := fun k j => by
    rw [hn₀i]
    exact Finset.single_le_sum (f := fun p : Fin K × Fin dstar => n₀ p.1 p.2)
      (fun p _ => Nat.zero_le _) (Finset.mem_univ (k, j))
  -- Theorem 2 on the fixed cube `[-b, b]^{d*}`
  have hb1 : 1 ≤ max 1 (B + c₃₂) := le_max_left _ _
  obtain ⟨c₁₃, c₁₄o, M₀, hT2⟩ :=
    exists_abs_twoLayerEval_sub_le_of_holderSmooth (C := C) (B := B) hd1 hqN hs hs1 hσ hb1
  obtain ⟨N₀, hN₀⟩ := Filter.tendsto_atTop_atTop.mp hM M₀
  refine ⟨K * (max c₁₃ 0 * max 1 (B + c₃₂) ^ (N + q + 3) + L * c₃₂),
    max c₁₄o 0 * (1 + 1 / c') + c₁₄i, max (max n₁ N₀) n₀i, fun n hn => ?_⟩
  have hn1 : n₁ ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hnN : N₀ ≤ n := (le_max_right _ _).trans ((le_max_left _ _).trans hn)
  have hni : n₀i ≤ n := (le_max_right _ _).trans hn
  obtain ⟨ha1, haM, hapM, hη, hη1⟩ := hseq n hn1
  have hMM₀ : M₀ ≤ M n := hN₀ n hnN
  have hM1 : (1 : ℝ) ≤ M n := ha1.trans haM
  have hM0 : (0 : ℝ) < M n := by linarith
  obtain ⟨Y, hY⟩ : ∃ x : ℝ, x = a n ^ (N + q + 3) * (M n : ℝ) ^ (-((q : ℝ) + s)) := ⟨_, rfl⟩
  have hX0 : 0 ≤ a n ^ (N + q + 3) * (M n : ℝ) ^ (-((q : ℝ) + s)) :=
    mul_nonneg (pow_nonneg (by linarith) _) (Real.rpow_nonneg hM0.le _)
  have hY0 : 0 ≤ Y := by
    rw [hY]
    exact hX0
  have hY1 : Y ≤ 1 := by
    rw [hY]
    exact pow_mul_rpow_neg_le_one hM0 hapM
  -- the inner approximations at `n`
  choose w hw E hE herr using fun k j => hih k j n ((hn₀k k j).trans hni)
  have hσc : Continuous σ := hσ.2.2.2.1.continuous
  have hΦ : ∀ k, Continuous fun x (j : Fin dstar) => hierNetEval σ l (w k j) x := fun k =>
    continuous_pi fun j => continuous_hierNetEval hσc l (w k j)
  -- the outer approximations at `n`
  have hη' : 0 < min 1 (c' * η n) := lt_min one_pos (mul_pos hc'0 hη)
  choose wo hwo E' hE' herr' using fun k => hT2 (M n) hMM₀ (max 1 (B + c₃₂)) hb1
    (le_mul_of_one_le_right (by linarith) hM1) (min 1 (c' * η n)) hη' (min_le_left _ _)
    (ν.map fun x j => hierNetEval σ l (w k j) x) inferInstance (g k) (hg k) (hgb k)
  obtain ⟨W, hWeval, hWB⟩ := exists_hierNetEval_succ_eq_sum σ wo w
  have hZ : 0 ≤ (M n : ℝ) ^ ((dstar : ℝ) + ((q : ℝ) + s) * (2 * N + 3) + 1) :=
    Real.rpow_nonneg hM0.le _
  refine ⟨W, hWB _ (fun k i => ?_) (fun k j i => ?_),
    (⋃ p : Fin K × Fin dstar, E p.1 p.2) ∪ ⋃ k, (fun x j => hierNetEval σ l (w k j) x) ⁻¹' E' k,
    ?_, fun x hx hxE => ?_⟩
  · -- the outer weights
    have h1 := (hwo k i).trans (mul_div_min_le (c₁₄ := c₁₄o) hc'0 hη hη1 hZ)
    have h2 : 0 ≤ c₁₄i *
        (M n : ℝ) ^ ((dstar : ℝ) + ((q : ℝ) + s) * (2 * N + 3) + 1) / η n :=
      div_nonneg (mul_nonneg hc₁₄i0 hZ) hη.le
    have e : (max c₁₄o 0 * (1 + 1 / c') + c₁₄i) *
        (M n : ℝ) ^ ((dstar : ℝ) + ((q : ℝ) + s) * (2 * N + 3) + 1) / η n =
        max c₁₄o 0 * (1 + 1 / c') *
          (M n : ℝ) ^ ((dstar : ℝ) + ((q : ℝ) + s) * (2 * N + 3) + 1) / η n +
        c₁₄i * (M n : ℝ) ^ ((dstar : ℝ) + ((q : ℝ) + s) * (2 * N + 3) + 1) / η n := by
      ring
    rw [e]
    linarith
  · -- the inner weights
    have h1 : |w k j i| ≤
        c₁₄i * (M n : ℝ) ^ ((dstar : ℝ) + ((q : ℝ) + s) * (2 * N + 3) + 1) / η n :=
      (hw k j i).trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (hc₁₄k k j)) hZ) hη.le)
    have h2 : 0 ≤ max c₁₄o 0 * (1 + 1 / c') *
        (M n : ℝ) ^ ((dstar : ℝ) + ((q : ℝ) + s) * (2 * N + 3) + 1) / η n := by
      have h3 : 0 ≤ 1 + 1 / c' := by positivity
      exact div_nonneg (mul_nonneg (mul_nonneg (le_max_right _ _) h3) hZ) hη.le
    have e : (max c₁₄o 0 * (1 + 1 / c') + c₁₄i) *
        (M n : ℝ) ^ ((dstar : ℝ) + ((q : ℝ) + s) * (2 * N + 3) + 1) / η n =
        max c₁₄o 0 * (1 + 1 / c') *
          (M n : ℝ) ^ ((dstar : ℝ) + ((q : ℝ) + s) * (2 * N + 3) + 1) / η n +
        c₁₄i * (M n : ℝ) ^ ((dstar : ℝ) + ((q : ℝ) + s) * (2 * N + 3) + 1) / η n := by
      ring
    rw [e]
    linarith
  · -- the exceptional mass
    exact measure_succ_le (Φ := fun k x j => hierNetEval σ l (w k j) x) hc' hc hη.le
      (fun k => (hΦ k).aemeasurable) (fun k j => hE k j)
      fun k => (hE' k).trans (ENNReal.ofReal_le_ofReal (min_le_right _ _))
  · -- the error
    have hxE1 : ∀ k j, x ∉ E k j := fun k j h =>
      hxE (Or.inl (Set.mem_iUnion.mpr ⟨(k, j), h⟩))
    have hxE2 : ∀ k, (fun j => hierNetEval σ l (w k j) x) ∉ E' k := fun k h =>
      hxE (Or.inr (Set.mem_iUnion.mpr ⟨k, h⟩))
    have hin : ∀ k j, |hierNetEval σ l (w k j) x - F k j x| ≤ c₃₂ * Y := fun k j => by
      rw [hY]
      exact le_mul_of_max_le (herr k j x hx (hxE1 k j)) (hc₃₂k k j) hX0
    have hFB : ∀ k j, |F k j x| ≤ B := fun k j => by
      have h := hFb k j 0 (Nat.zero_le _) x
      rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
    have hcube : ∀ k j, |hierNetEval σ l (w k j) x| ≤ max 1 (B + c₃₂) := fun k j =>
      abs_inner_le (hFB k j) (hin k j) hc₃₂0 hY1
    have hout : ∀ k, |twoLayerEval σ (wo k) (fun j => hierNetEval σ l (w k j) x) -
        g k (fun j => hierNetEval σ l (w k j) x)| ≤ max c₁₃ 0 * max 1 (B + c₃₂) ^ (N + q + 3) * Y :=
      fun k => by
        rw [hY]
        exact (herr' k _ (hcube k) (hxE2 k)).trans
          (err_outer_le (by linarith) ha1 (Real.rpow_nonneg hM0.le _))
    rw [hWeval x, hm x]
    calc _ ≤ K * (max c₁₃ 0 * max 1 (B + c₃₂) ^ (N + q + 3) * Y + L * (c₃₂ * Y)) :=
          abs_sum_outer_sub_le (g := g) (gh := fun k => twoLayerEval σ (wo k))
            (y := fun k j => hierNetEval σ l (w k j) x) (z := fun k j => F k j x) hgL hout hin
            (mul_nonneg hc₃₂0 hY0)
      _ = _ := by
          rw [hY]
          ring

/-- **B&K Theorem 3 for `Mₙ → ∞`** (proof in Supplement A pp. 21–24), by induction on the level
of the model. -/
theorem exists_abs_hierNetEval_sub_le_of_tendsto {d dstar K l q N : ℕ} {s C B : ℝ} {L : NNReal}
    {σ : ℝ → ℝ}
    {ν : Measure (Fin d → ℝ)} [IsProbabilityMeasure ν] {m : (Fin d → ℝ) → ℝ}
    {a : ℕ → ℝ} {M : ℕ → ℕ} {η : ℕ → ℝ} (hd1 : 1 ≤ dstar) (hs : 0 < s) (hs1 : s ≤ 1)
    (hqN : q ≤ N) (hσ : AdmissibleActivation N σ)
    (hm : HierModel dstar K q s C B L l m)
    (hM : Filter.Tendsto M Filter.atTop Filter.atTop) {n₁ : ℕ}
    (hseq : ∀ n ≥ n₁, 1 ≤ a n ∧ a n ≤ M n ∧ a n ^ (N + q + 3) ≤ (M n : ℝ) ^ ((q : ℝ) + s) ∧
      0 < η n ∧ η n ≤ 1) :
    ∀ c : ℝ, 0 < c → ∃ c₂₉ c₁₄ : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ∃ w : HierNetIdx ((dstar + N).choose dstar * (N + 1) * (M n + 1) ^ dstar) dstar d K l → ℝ,
        (∀ i, |w i| ≤
          c₁₄ * (M n : ℝ) ^ ((dstar : ℝ) + ((q : ℝ) + s) * (2 * N + 3) + 1) / η n) ∧
        ∃ E : Set (Fin d → ℝ), ν E ≤ ENNReal.ofReal (c * η n) ∧
          ∀ x, (∀ v, |x v| ≤ a n) → x ∉ E →
            |hierNetEval σ l w x - m x| ≤ c₂₉ * a n ^ (N + q + 3) *
            (M n : ℝ) ^ (-((q : ℝ) + s)) := by
  induction hm with
  | zero m A f hf hfb hm => exact approxConclusion_zero hd1 hs hs1 hqN hσ A f hf hfb hm hM hseq
  | succ l m g F hg hgb hgL _ _ hFb hm ih =>
    exact approxConclusion_succ hd1 hs hs1 hqN hσ g F hg hgb hgL hFb hm hM hseq ih

/-! ### L1 -/

/-- The network with all coefficients `0` is the zero function. -/
private lemma hierNetEval_zero {M dstar d K : ℕ} (σ : ℝ → ℝ) (l : ℕ) (x : Fin d → ℝ) :
    hierNetEval (M := M) (dstar := dstar) (K := K) σ l (fun _ => 0) x = 0 := by
  cases l <;> simp [hierNetEval, twoLayerEval]

/-- L1 when `Mₙ ≤ M̄` from `n₁` on: the zero network, `E = ∅`, `c₂₉ = (K + 1)B M̄^p`, and
`n₀ = max n₁ 2`. The model is bounded by `(K + 1)B`, and `aₙ^{N+q+3} M̄^p Mₙ^{−p} ≥ 1`. -/
private lemma exists_abs_hierNetEval_sub_le_of_bounded {d dstar K l q N : ℕ} {s C B : ℝ}
    {L : NNReal}
    {σ : ℝ → ℝ} {ν : Measure (Fin d → ℝ)} {m : (Fin d → ℝ) → ℝ}
    {a : ℕ → ℝ} {M : ℕ → ℕ} {η : ℕ → ℝ} (hK : 1 ≤ K) (hs : 0 < s)
    (hm : HierModel dstar K q s C B L l m) {n₁ Mb : ℕ} (hMb : ∀ n ≥ n₁, M n ≤ Mb)
    (hseq : ∀ n ≥ n₁, 1 ≤ a n ∧ a n ≤ M n ∧ a n ^ (N + q + 3) ≤ (M n : ℝ) ^ ((q : ℝ) + s) ∧
      0 < η n ∧ η n ≤ 1) (c : ℝ) :
    ∃ c₂₉ : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀,
      ∃ w : HierNetIdx ((dstar + N).choose dstar * (N + 1) * (M n + 1) ^ dstar) dstar d K l → ℝ,
        (∀ i, |w i| ≤
          Real.log n * (M n : ℝ) ^ ((dstar : ℝ) + ((q : ℝ) + s) * (2 * N + 3) + 1) / η n) ∧
        ∃ E : Set (Fin d → ℝ), ν E ≤ ENNReal.ofReal (c * η n) ∧
          ∀ x, (∀ v, |x v| ≤ a n) → x ∉ E →
            |hierNetEval σ l w x - m x| ≤ c₂₉ * a n ^ (N + q + 3) *
            (M n : ℝ) ^ (-((q : ℝ) + s)) := by
  have hp : (0 : ℝ) ≤ (q : ℝ) + s := add_nonneg (Nat.cast_nonneg q) hs.le
  refine ⟨(K + 1) * B * (Mb : ℝ) ^ ((q : ℝ) + s), max n₁ 2, fun n hn => ?_⟩
  have hn1 : n₁ ≤ n := le_of_max_le_left hn
  have hn2 : 2 ≤ n := le_of_max_le_right hn
  obtain ⟨ha1, haM, -, hη, -⟩ := hseq n hn1
  have hMb' : (M n : ℝ) ≤ Mb := by exact_mod_cast hMb n hn1
  have hM1 : (1 : ℝ) ≤ M n := ha1.trans haM
  have hM0 : (0 : ℝ) < M n := by linarith
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  refine ⟨fun _ => 0, fun i => ?_, ∅, by simp, fun x _ _ => ?_⟩
  · rw [abs_zero]
    exact div_nonneg (mul_nonneg hlog (Real.rpow_nonneg hM0.le _)) hη.le
  · rw [hierNetEval_zero, zero_sub, abs_neg]
    have hmx := HierModel.abs_le hK hm x
    have hKB : 0 ≤ ((K : ℝ) + 1) * B := (abs_nonneg _).trans hmx
    have hpos : 0 < (M n : ℝ) ^ ((q : ℝ) + s) := Real.rpow_pos_of_pos hM0 _
    have hR : 1 ≤ (Mb : ℝ) ^ ((q : ℝ) + s) * (M n : ℝ) ^ (-((q : ℝ) + s)) := by
      rw [Real.rpow_neg hM0.le, ← div_eq_mul_inv, one_le_div hpos]
      exact Real.rpow_le_rpow hM0.le hMb' hp
    have hak : 1 ≤ a n ^ (N + q + 3) := one_le_pow₀ ha1
    calc |m x| ≤ (K + 1) * B := hmx
      _ ≤ (K + 1) * B * (a n ^ (N + q + 3) *
          ((Mb : ℝ) ^ ((q : ℝ) + s) * (M n : ℝ) ^ (-((q : ℝ) + s)))) :=
          le_mul_of_one_le_right hKB (one_le_mul_of_one_le_of_one_le hak hR)
      _ = _ := by ring

/-- **L1: Bauer and Kohler (2019), Theorem 3.** If `Mₙ` is bounded from `n₁` on, the zero
network works (`exists_abs_hierNetEval_sub_le_of_bounded`); otherwise `Mₙ → ∞` by monotonicity, and
`exists_abs_hierNetEval_sub_le_of_tendsto` applies, with `n₀` enlarged so that `c₁₄ ≤ log n`. -/
theorem hierModelApproximation : HierModelApproximation := by
  intro d dstar K l q N s C B L σ ν m a M η hd1 _ hK hs hs1 _ _ hqN _ hσ hm hseq c hc
  obtain ⟨n₁, -, hMmono, hseq⟩ := hseq
  by_cases hb : ∃ Mb : ℕ, ∀ n ≥ n₁, M n ≤ Mb
  · obtain ⟨Mb, hMb⟩ := hb
    exact exists_abs_hierNetEval_sub_le_of_bounded hK hs hm hMb hseq c
  · push Not at hb
    have hM : Filter.Tendsto M Filter.atTop Filter.atTop := by
      refine Filter.tendsto_atTop_atTop.mpr fun b => ?_
      obtain ⟨n, hn, hbn⟩ := hb b
      exact ⟨n, fun k hk => hbn.le.trans
        (hMmono (Set.mem_Ici.mpr hn) (Set.mem_Ici.mpr (hn.trans hk)) hk)⟩
    obtain ⟨c₂₉, c₁₄, n₀, h⟩ :=
      exists_abs_hierNetEval_sub_le_of_tendsto (ν := ν) hd1 hs hs1 hqN hσ hm hM hseq c hc
    obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
      ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop c₁₄)
    refine ⟨c₂₉, max (max n₀ n₁) N₁, fun n hn => ?_⟩
    obtain ⟨w, hw, hE⟩ := h n ((le_max_left _ _).trans ((le_max_left _ _).trans hn))
    obtain ⟨-, -, -, hη, -⟩ := hseq n ((le_max_right _ _).trans ((le_max_left _ _).trans hn))
    have hlog : c₁₄ ≤ Real.log n := hN₁ n ((le_max_right _ _).trans hn)
    refine ⟨w, fun i => (hw i).trans ?_, hE⟩
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hlog (Real.rpow_nonneg (Nat.cast_nonneg _) _)) hη.le

universe u

namespace Setting

variable {Ω : Type u} {𝒵 Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒵] {d : ℕ}

open Filter

/-- **Proposition S.3.b without L1**:
`Setting.exists_mem_nnSieve_discDistSq_oracle_le_of_hierModelApproximation` with
`hierModelApproximation`. -/
theorem exists_mem_nnSieve_discDistSq_oracle_le
    (S : Setting Ω (Fin d → ℝ) 𝒵 Θ) (θ : Θ) (htail : SubexpTails (S.P₀ + S.model θ))
    {σ : ℝ → ℝ} {q dstar K l : ℕ} {s C B : ℝ} {L : NNReal}
    (hd1 : 1 ≤ dstar) (hd : dstar ≤ d) (hK : 1 ≤ K) (hs0 : 0 < s) (hs1 : s ≤ 1) (hC : 0 < C)
    (hL : 0 < L) (hσ : AdmissibleActivation q σ) {m : (Fin d → ℝ) → ℝ}
    (hm : HierModel dstar K q s C B L l m)
    (hDm : S.oracle θ =ᵐ[S.P₀ + S.model θ] fun x => Real.sigmoid (m x)) :
    ∃ c : ℝ, ∀ᶠ n in atTop, ∃ D ∈ nnSieve σ (nnWidth (q + s) q dstar n) dstar d K l
        (nnWeightBound (q + s) q dstar n),
      discDistSq (S.P₀ + S.model θ) D (S.oracle θ) ≤
        ENNReal.ofReal ((c * nnRate (q + s) q dstar n) ^ 2) :=
  exists_mem_nnSieve_discDistSq_oracle_le_of_hierModelApproximation hierModelApproximation S θ htail
    hd1 hd hK hs0 hs1 hC hL hσ hm hDm

end Setting

end Adversarial
