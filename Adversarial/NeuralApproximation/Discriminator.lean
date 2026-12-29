/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/

import Adversarial.Distance
import Adversarial.NeuralApproximation.Defs
import Adversarial.NeuralRate
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Proposition S.3.b: the sieve approximates the oracle

Online Appendix, Assumption S.4 and Proposition S.3 with its proof (PDF pp. 57–59 of
arXiv:2007.06169v2). The printed neural network sieve `Λ(H^(l)_{M*,d*,d,α})` contains, for
all large `n`, a discriminator within `c δ_n` of the oracle `D_θ` in `d_θ`. The oracle is the
logistic function `Λ(m)` of the log density ratio `m`, and the approximant is `Λ(t)` for a network
`t` given by Bauer and Kohler's Theorem 3 (hypothesis L1, `HierModelApproximation`).

The paper bounds `d_θ(Λ ∘ t, Λ ∘ m)²` through the Lipschitz continuity of `√Λ`; it uses the
constant `1 / (3√3)` there. This file uses the constant `1 / 2`, which is easier to prove and
enough for the rate (item 5 of `docs/Deviations.md`: explicit constants are chosen here).

* `lipschitzWith_sqrt_sigmoid`: `u ↦ √Λ(u)` is `1/2`-Lipschitz.
* `discDistSq_sigmoid_le`: if `|t − m| ≤ ε` on a measurable good set `G`, then
  `d(Λ ∘ t, D₀)² ≤ 2 Q(Gᶜ) + (ε² / 2) Q(univ)` for any `D₀` equal almost everywhere to `Λ ∘ m`.
  Neither `t` nor `m` needs to be measurable.
* `SubexpTails`: the subexponential tails of Assumption S.4.
* `exists_mem_nnSieve_discDistSq_le_of_hierModelApproximation`: the approximation bound for
  `P₀ + P`. L1 is applied with `ν = (P₀ + P) / 2`, `a_n = (log δ_n)²`, `M_n = nnMesh`, and
  `η_n = δ_n²`; the good set is the closed cube `[-a_n, a_n]^d` minus a measurable hull of B&K's
  exceptional set, and the tails bound the mass outside the cube by `δ_n²`.
* `Setting.exists_mem_nnSieve_discDistSq_oracle_le_of_hierModelApproximation`: Proposition S.3.b.
-/

universe u

namespace Adversarial

open MeasureTheory Filter
open scoped ENNReal NNReal

/-- The derivative of `u ↦ √Λ(u)` is `√Λ (1 − Λ) / 2`. -/
private theorem hasDerivAt_sqrt_sigmoid (u : ℝ) :
    HasDerivAt (fun u => Real.sqrt (Real.sigmoid u))
      (Real.sigmoid u * (1 - Real.sigmoid u) / (2 * Real.sqrt (Real.sigmoid u))) u :=
  HasDerivAt.sqrt (Real.hasDerivAt_sigmoid u) (Real.sigmoid_pos u).ne'

/-- `u ↦ √Λ(u)` is `1/2`-Lipschitz: its derivative is `√Λ (1 − Λ) / 2 ∈ [0, 1/2]`. -/
theorem lipschitzWith_sqrt_sigmoid : LipschitzWith (1 / 2) fun u => Real.sqrt (Real.sigmoid u) := by
  refine lipschitzWith_of_nnNorm_deriv_le (fun u => (hasDerivAt_sqrt_sigmoid u).differentiableAt)
    fun u => ?_
  rw [(hasDerivAt_sqrt_sigmoid u).deriv, ← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs]
  have hp := Real.sigmoid_pos u
  have h1 := Real.sigmoid_le_one u
  set s := Real.sqrt (Real.sigmoid u) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 hp
  have hs1 : s ≤ 1 := Real.sqrt_le_one.2 h1
  have hss : s * s = Real.sigmoid u := Real.mul_self_sqrt hp.le
  rw [← hss]
  have : s * s * (1 - s * s) / (2 * s) = s * (1 - s * s) / 2 := by field_simp
  rw [this, abs_of_nonneg (by have : s * s ≤ 1 := by nlinarith
                              positivity)]
  push_cast
  nlinarith [mul_pos hs0 hs0]

/-- One half of `discDistSq_sigmoid_le`: the Hellinger part for `Λ ∘ t` against `D` with `D = Λ ∘ m`
almost everywhere. -/
private theorem discHellSq_sigmoid_le {𝒳 : Type*} [MeasurableSpace 𝒳] (Q : Measure 𝒳)
    (t m D : 𝒳 → ℝ) (hD : D =ᵐ[Q] fun x => Real.sigmoid (m x)) {G : Set 𝒳}
    (hG : MeasurableSet G) {ε : ℝ} (hε : ∀ x ∈ G, |t x - m x| ≤ ε) :
    discHellSq Q (fun x => Real.sigmoid (t x)) D ≤
      Q Gᶜ + ENNReal.ofReal (ε ^ 2 / 4) * Q Set.univ := by
  have hpt : ∀ᵐ x ∂Q, ENNReal.ofReal ((Real.sqrt (Real.sigmoid (t x)) - Real.sqrt (D x)) ^ 2) ≤
      Gᶜ.indicator 1 x + ENNReal.ofReal (ε ^ 2 / 4) := by
    filter_upwards [hD] with x hx
    rw [hx]
    by_cases hxG : x ∈ G
    · have h1 : ENNReal.ofReal ((Real.sqrt (Real.sigmoid (t x)) -
          Real.sqrt (Real.sigmoid (m x))) ^ 2) ≤ ENNReal.ofReal (ε ^ 2 / 4) := by
        apply ENNReal.ofReal_le_ofReal
        have hL := lipschitzWith_sqrt_sigmoid.dist_le_mul (t x) (m x)
        rw [Real.dist_eq, Real.dist_eq] at hL
        have hab := abs_nonneg (Real.sqrt (Real.sigmoid (t x)) - Real.sqrt (Real.sigmoid (m x)))
        have hle : |Real.sqrt (Real.sigmoid (t x)) - Real.sqrt (Real.sigmoid (m x))| ≤
            ε / 2 := by
          refine hL.trans ?_
          have := hε x hxG
          push_cast
          linarith
        have h2 : (Real.sqrt (Real.sigmoid (t x)) - Real.sqrt (Real.sigmoid (m x))) ^ 2 ≤
            (ε / 2) ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ hab hle 2
        calc _ ≤ (ε / 2) ^ 2 := h2
          _ = ε ^ 2 / 4 := by ring
      exact h1.trans le_add_self
    · have hx1 : (Real.sqrt (Real.sigmoid (t x)) - Real.sqrt (Real.sigmoid (m x))) ^ 2 ≤ 1 := by
        have a0 := Real.sqrt_nonneg (Real.sigmoid (t x))
        have b0 := Real.sqrt_nonneg (Real.sigmoid (m x))
        have a1 : Real.sqrt (Real.sigmoid (t x)) ≤ 1 := Real.sqrt_le_one.2 (Real.sigmoid_le_one _)
        have b1 : Real.sqrt (Real.sigmoid (m x)) ≤ 1 := Real.sqrt_le_one.2 (Real.sigmoid_le_one _)
        nlinarith
      have : Gᶜ.indicator (1 : 𝒳 → ℝ≥0∞) x = 1 := by simp [hxG]
      rw [this]
      exact (ENNReal.ofReal_le_one.2 hx1).trans le_self_add
  calc discHellSq Q (fun x => Real.sigmoid (t x)) D
      ≤ ∫⁻ x, (Gᶜ.indicator 1 x + ENNReal.ofReal (ε ^ 2 / 4)) ∂Q := lintegral_mono_ae hpt
    _ = Q Gᶜ + ENNReal.ofReal (ε ^ 2 / 4) * Q Set.univ := by
      rw [lintegral_add_right _ measurable_const, lintegral_indicator_one hG.compl,
        lintegral_const]

/-- The discriminator distance from a logistic network `Λ ∘ t` to a discriminator `D₀` that
is almost everywhere `Λ ∘ m`: it is at most `2 Q(Gᶜ) + (ε² / 2) Q(univ)` when `|t − m| ≤ ε`
on a measurable set `G`. -/
theorem discDistSq_sigmoid_le {𝒳 : Type*} [MeasurableSpace 𝒳] (Q : Measure 𝒳)
    (t m D₀ : 𝒳 → ℝ) (hD₀ : D₀ =ᵐ[Q] fun x => Real.sigmoid (m x)) {G : Set 𝒳}
    (hG : MeasurableSet G) {ε : ℝ} (hε : ∀ x ∈ G, |t x - m x| ≤ ε) :
    discDistSq Q (fun x => Real.sigmoid (t x)) D₀ ≤
      2 * Q Gᶜ + ENNReal.ofReal (ε ^ 2 / 2) * Q Set.univ := by
  have h1 := discHellSq_sigmoid_le Q t m D₀ hD₀ hG hε
  have h2 := discHellSq_sigmoid_le Q (fun x => -t x) (fun x => -m x) (fun x => 1 - D₀ x)
    (by filter_upwards [hD₀] with x hx
        simp only [hx, Real.sigmoid_neg]) hG
    (fun x hx => by
      have := hε x hx
      rwa [show -t x - -m x = -(t x - m x) by ring, abs_neg])
  have e : (fun x => 1 - Real.sigmoid (t x)) = fun x => Real.sigmoid (-t x) := by
    funext x; rw [Real.sigmoid_neg]
  have hsplit : ENNReal.ofReal (ε ^ 2 / 2) =
      ENNReal.ofReal (ε ^ 2 / 4) + ENNReal.ofReal (ε ^ 2 / 4) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
  unfold discDistSq
  rw [e]
  calc _ ≤ (Q Gᶜ + ENNReal.ofReal (ε ^ 2 / 4) * Q Set.univ) +
        (Q Gᶜ + ENNReal.ofReal (ε ^ 2 / 4) * Q Set.univ) := add_le_add h1 h2
    _ = 2 * Q Gᶜ + ENNReal.ofReal (ε ^ 2 / 2) * Q Set.univ := by
      rw [hsplit, add_mul, two_mul]; abel

/-- Subexponential tails (PDF p. 57, footnote 7): `log Q(‖X‖∞ > a) ≲ −a` for large `a`. -/
def SubexpTails {d : ℕ} (Q : Measure (Fin d → ℝ)) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ a in atTop, Q {x | a < ‖x‖} ≤ ENNReal.ofReal (Real.exp (-(c * a)))

/-- The approximation bound of Proposition S.3.b for `P₀ + P`: the sieve contains, for all
large `n`, a discriminator within `c δ_n` in `d` of any `D₀` that is `Λ ∘ m` almost everywhere,
for a hierarchical interaction model `m`. -/
theorem exists_mem_nnSieve_discDistSq_le_of_hierModelApproximation
    (hL1 : HierModelApproximation) {d : ℕ}
    (P₀ P : Measure (Fin d → ℝ)) [IsProbabilityMeasure P₀] [IsProbabilityMeasure P]
    (htail : SubexpTails (P₀ + P)) {σ : ℝ → ℝ} {q dstar K l : ℕ} {s C B : ℝ} {L : NNReal}
    (hd1 : 1 ≤ dstar) (hd : dstar ≤ d) (hK : 1 ≤ K) (hs0 : 0 < s) (hs1 : s ≤ 1) (hC : 0 < C)
    (hL : 0 < L) (hσ : AdmissibleActivation q σ) {m : (Fin d → ℝ) → ℝ}
    (hm : HierModel dstar K q s C B L l m) {D₀ : (Fin d → ℝ) → ℝ}
    (hD₀ : D₀ =ᵐ[P₀ + P] fun x => Real.sigmoid (m x)) :
    ∃ c : ℝ, ∀ᶠ n in atTop, ∃ D ∈ nnSieve σ (nnWidth (q + s) q dstar n) dstar d K l
        (nnWeightBound (q + s) q dstar n),
      discDistSq (P₀ + P) D D₀ ≤ ENNReal.ofReal ((c * nnRate (q + s) q dstar n) ^ 2) := by
  have hp : 0 < (q : ℝ) + s := by positivity
  -- `ν = (P₀ + P) / 2` is a probability measure, and `P₀ + P = 2ν` has mass `2`.
  set ν : Measure (Fin d → ℝ) := (2 : ℝ≥0∞)⁻¹ • (P₀ + P) with hνdef
  have hQ : ∀ A, (P₀ + P) A = 2 * ν A := fun A => by
    rw [hνdef, smul_apply, smul_eq_mul, ← mul_assoc,
      ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
  have hQuniv : (P₀ + P) Set.univ = 2 := by
    rw [add_apply, measure_univ, measure_univ, one_add_one_eq_two]
  have hν : IsProbabilityMeasure ν := ⟨by
    rw [hνdef, smul_apply, hQuniv, smul_eq_mul,
      ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]⟩
  -- L1 with `N = q`, `c = 1`, `a_n = (log δ_n)²`, `M_n = nnMesh`, and `η_n = δ_n²`.
  obtain ⟨n₁, hma, hmM, hseq⟩ := nnMesh_calibration (q := q) hs0 hs1 dstar
  obtain ⟨c₂₉, n₀, hBK⟩ := hL1 d dstar K l q q s C B L σ ν m (nnCube (q + s) q dstar)
    (nnMesh (q + s) q dstar) (fun n => nnRate (q + s) q dstar n ^ 2) hd1 hd hK hs0 hs1 hC hL
    le_rfl hν hσ hm ⟨n₁, hma, hmM, hseq⟩ 1 one_pos
  obtain ⟨ct, hct, htl⟩ := htail
  set κ : ℝ := |c₂₉| * 2 ^ ((q : ℝ) + s) with hκ
  refine ⟨Real.sqrt (6 + κ ^ 2), ?_⟩
  filter_upwards [eventually_ge_atTop n₀, eventually_nnMesh_bounds (q := q) hs0 dstar,
    (tendsto_nnCube hp q dstar).eventually htl, eventually_exp_neg_nnCube_le hp q dstar hct]
    with n hn₀ hmesh htn hexp
  obtain ⟨hwidth, hweight, herr⟩ := hmesh
  obtain ⟨w, hw, E, hE, happ⟩ := hBK n hn₀
  set δ := nnRate (q + s) q dstar n with hδ
  set a := nnCube (q + s) q dstar n with ha
  -- The discriminator `Λ ∘ t` lies in the printed sieve.
  have hα0 : 0 ≤ Real.log n * (nnMesh (q + s) q dstar n : ℝ) ^
      ((dstar : ℝ) + ((q : ℝ) + s) * (2 * q + 3) + 1) / δ ^ 2 := by
    have := Real.log_natCast_nonneg n
    positivity
  refine ⟨fun x => Real.sigmoid (hierNetEval σ l w x), nnSieve_mono hwidth hα0 hweight ⟨w, hw, rfl⟩,
    ?_⟩
  -- The good set: the closed cube `[-a_n, a_n]^d` minus a measurable hull of `E`.
  set T := toMeasurable ν E with hT
  set G := {x : Fin d → ℝ | ∀ v, |x v| ≤ a} ∩ Tᶜ with hGdef
  have hG : MeasurableSet G := by
    refine MeasurableSet.inter ?_ (measurableSet_toMeasurable ν E).compl
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun v => measurableSet_le (by fun_prop) measurable_const
  have ha0 : 0 ≤ a := sq_nonneg _
  have hε : ∀ x ∈ G, |hierNetEval σ l w x - m x| ≤ κ * δ := by
    rintro x ⟨hx1, hx2⟩
    have hxE : x ∉ E := fun h => hx2 (subset_toMeasurable ν E h)
    have h0 : 0 ≤ a ^ (q + q + 3) * (nnMesh (q + s) q dstar n : ℝ) ^ (-((q : ℝ) + s)) :=
      mul_nonneg (pow_nonneg ha0 _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    calc |hierNetEval σ l w x - m x| ≤
        c₂₉ * a ^ (q + q + 3) * (nnMesh (q + s) q dstar n : ℝ) ^ (-((q : ℝ) + s)) :=
          happ x hx1 hxE
      _ ≤ |c₂₉| * (a ^ (q + q + 3) * (nnMesh (q + s) q dstar n : ℝ) ^ (-((q : ℝ) + s))) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_right (le_abs_self _) h0
      _ ≤ |c₂₉| * (2 ^ ((q : ℝ) + s) * δ) := mul_le_mul_of_nonneg_left herr (abs_nonneg _)
      _ = κ * δ := by rw [hκ]; ring
  -- Outside `G`: either outside the cube, so `‖x‖ > a_n`, or in the hull of `E`.
  have hGc : Gᶜ ⊆ {x | a < ‖x‖} ∪ T := by
    intro x hx
    rw [hGdef, Set.compl_inter, compl_compl] at hx
    rcases hx with hx | hx
    · left
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le] at hx
      obtain ⟨v, hv⟩ := hx
      exact hv.trans_le (by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm x v)
    · exact Or.inr hx
  have hmass : (P₀ + P) Gᶜ ≤ ENNReal.ofReal (3 * δ ^ 2) := by
    have hT2 : (P₀ + P) T ≤ 2 * ENNReal.ofReal (δ ^ 2) := by
      rw [hQ, hT, measure_toMeasurable]
      gcongr
      simpa using hE
    calc (P₀ + P) Gᶜ ≤ (P₀ + P) {x | a < ‖x‖} + (P₀ + P) T :=
          (measure_mono hGc).trans (measure_union_le _ _)
      _ ≤ ENNReal.ofReal (δ ^ 2) + 2 * ENNReal.ofReal (δ ^ 2) :=
          add_le_add (htn.trans (ENNReal.ofReal_le_ofReal hexp)) hT2
      _ = ENNReal.ofReal (3 * δ ^ 2) := by
          rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
          ring
  -- `d² ≤ 2 · 3δ_n² + (κ δ_n)²`.
  have hmain := discDistSq_sigmoid_le (P₀ + P) (hierNetEval σ l w) m D₀ hD₀ hG hε
  rw [hQuniv] at hmain
  refine hmain.trans ?_
  have hsq : (Real.sqrt (6 + κ ^ 2) * δ) ^ 2 = 6 * δ ^ 2 + (κ * δ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    ring
  rw [hsq, ENNReal.ofReal_add (by positivity) (by positivity)]
  refine add_le_add ?_ (le_of_eq ?_)
  · calc 2 * (P₀ + P) Gᶜ ≤ 2 * ENNReal.ofReal (3 * δ ^ 2) := by gcongr
      _ = ENNReal.ofReal (6 * δ ^ 2) := by
          rw [show (6 : ℝ) * δ ^ 2 = 2 * (3 * δ ^ 2) by ring,
            ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
  · rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring

namespace Setting

variable {Ω : Type u} {𝒵 Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒵] {d : ℕ}

/-- **Proposition S.3.b** (PDF p. 59; items 10, 20–21 of `docs/Deviations.md`).

What is assumed (item 21 of `docs/Deviations.md`):
- The log density ratio `log(p₀/p_θ)` is a function `m`, encoded as `D_θ = Λ ∘ m` almost
  everywhere under `P₀ + P_θ` (`hDm`). No logarithm of a density is written.
- `m` is a smooth generalized hierarchical interaction model (`hm`) that also satisfies B&K's
  derivative bound (16), with Lipschitz outer functions `g_k`. The printed Assumption S.4 omits
  these, but B&K's Theorem 3 needs them. For the level-`0` function `f` the need comes through
  B&K's Theorem 2, whose condition (14) (p. 2281) asks bounded derivatives. Consequently `m` is
  bounded, and `D_θ` is bounded away from `0` and `1` `(P₀ + P_θ)`-almost everywhere.
- The subexponential tails of Assumption S.4 (`htail`) are assumed again; S.3.a dropped them.
- `σ` is `q`-admissible (B&K Definition 3 with `N = q`), not necessarily the 1-Lipschitz
  activation of S.3.a.
- `1 ≤ d* ≤ d`, `1 ≤ K`, and `p = q + s` with `s ∈ (0, 1]`.

The conclusion `inf_{D ∈ 𝒟_n} d_θ(D, D_θ) ≲ δ_n` is stated as the existence, for all large `n`, of
a `D` in the printed sieve with `d_θ(D, D_θ) ≤ c δ_n`. In particular the sieve contains a
discriminator within a constant multiple of `δ_n` of `D_θ`, so the set `𝒟_{θ,cδ_n}` of
Assumption S.2 is nonempty for some `c`, as the paper's `inf_{D ∈ 𝒟_n} d_θ(D, D_θ) ≲ δ_n` says.

Constants: the Lipschitz constant of `√Λ` is `1/2` here (the paper has `1/(3√3)`;
item 5 of `docs/Deviations.md`). B&K's integer `M_n` is `⌊R_n^{1/p}⌋` (`nnMesh`), and
`nnSieve_mono` pads its sieve into the printed one. -/
theorem exists_mem_nnSieve_discDistSq_oracle_le_of_hierModelApproximation
    (hL1 : HierModelApproximation)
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
  exists_mem_nnSieve_discDistSq_le_of_hierModelApproximation hL1 S.P₀ (S.model θ) htail hd1 hd hK
    hs0 hs1 hC hL hσ hm hDm

end Setting

end Adversarial
