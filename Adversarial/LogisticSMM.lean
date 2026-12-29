/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/

import Adversarial.Normality

/-!
# Proposition S.4: the logistic discriminator and optimal SMM

With the logistic discriminator on the features `X = (1, X̃)`, the adversarial estimator has the
same asymptotic variance as optimally weighted SMM on the moments `X̃`. This file proves the matrix
side of that equivalence.

* `augment`, `augJac`: the features `X = (1, X̃)` and the Jacobian `E[∂X_θ/∂θ] = (0; G̃)`.
* `augJac_inv_secondMoment_eq_inv_covMatrix`: `J' E[XX']⁻¹ J = G̃' Cov(X̃)⁻¹ G̃`.
* `augJac_sandwich_eq`: `J' E[XX']⁻¹ Cov(X) E[XX']⁻¹ J = J' E[XX']⁻¹ J`.
* `Setting.logistic_normality`: the limit law `√n(θ̂ − θ₀) ⇝ N(0, (1 + κ)(J' E[XX']⁻¹ J)⁻¹)`,
  given the limit law of `√n λ̂ₙ` and the asymptotic linearity of `√n(θ̂ − θ₀)` in `√n λ̂ₙ`. It
  uses the library's `map_multivariateGaussian_mulVec` (`A·N(0, V) = N(0, AVA')` for a
  rectangular `A`).

Neither identity assumes invertibility: when `Cov(X̃)` is singular, so is `E[XX']`, and both sides
vanish because Lean's matrix inverse is `0` there.
-/

universe u v

namespace Adversarial

open MeasureTheory ProbabilityTheory Filter Matrix
open EmpiricalProcess (DistTendstoOuterProb WeakConv covMatrix posSemidef_covMatrix
    map_multivariateGaussian_mulVec)

/-- `X = (1, X̃)`: the logistic regressors with a constant. -/
noncomputable def augment {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin (d + 1)) :=
  WithLp.toLp 2 (Fin.cons 1 v.ofLp)

/-- `E[∂X_θ/∂θ] = (0; G̃)`: the constant feature does not move with `θ`. -/
def augJac {d k : ℕ} (G : Matrix (Fin d) (Fin k) ℝ) : Matrix (Fin (d + 1)) (Fin k) ℝ :=
  Matrix.of (Fin.cons 0 G)

private theorem augJac_zero {d k : ℕ} (G : Matrix (Fin d) (Fin k) ℝ) (j : Fin k) :
    augJac G 0 j = 0 :=
  rfl

private theorem augJac_succ {d k : ℕ} (G : Matrix (Fin d) (Fin k) ℝ) (i : Fin d) (j : Fin k) :
    augJac G i.succ j = G i j :=
  rfl

/-- The block matrix `[a b'; c D]` on `Fin (d + 1) = {0} ∪ Fin d`. -/
private def blk {d : ℕ} (a : ℝ) (b c : Fin d → ℝ) (D : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  Matrix.of (Fin.cons (Fin.cons a b : Fin (d + 1) → ℝ)
    (fun i => (Fin.cons (c i) (D i) : Fin (d + 1) → ℝ)))

private theorem blk_mul {d : ℕ} (a a' : ℝ) (b c b' c' : Fin d → ℝ)
    (D D' : Matrix (Fin d) (Fin d) ℝ) :
    blk a b c D * blk a' b' c' D' =
      blk (a * a' + b ⬝ᵥ c') (a • b' + b ᵥ* D') (a' • c + D *ᵥ c') (vecMulVec c b' + D * D') := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
    simp [blk, Matrix.mul_apply, Fin.sum_univ_succ, dotProduct, vecMul, mulVec, vecMulVec_apply,
      mul_comm]

private theorem blk_mulVec {d : ℕ} (a : ℝ) (b c : Fin d → ℝ) (D : Matrix (Fin d) (Fin d) ℝ)
    (x : ℝ) (v : Fin d → ℝ) :
    blk a b c D *ᵥ (Fin.cons x v : Fin (d + 1) → ℝ) =
      Fin.cons (a * x + b ⬝ᵥ v) (x • c + D *ᵥ v) := by
  ext i
  refine Fin.cases ?_ (fun i => ?_) i <;>
    simp [blk, mulVec, dotProduct, Fin.sum_univ_succ, mul_comm]

private theorem one_eq_blk {d : ℕ} : (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) = blk 1 0 0 1 := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
    simp [blk, Matrix.one_apply, eq_comm (a := (0 : Fin (d + 1)))]

/-- Only the lower-right block of the middle factor survives the Jacobian sandwich. -/
private theorem augJac_sandwich {d k : ℕ} (G : Matrix (Fin d) (Fin k) ℝ) (a : ℝ)
    (b c : Fin d → ℝ) (D : Matrix (Fin d) (Fin d) ℝ) :
    (augJac G)ᵀ * blk a b c D * augJac G = Gᵀ * D * G := by
  ext i j
  simp [augJac_zero, augJac_succ, blk, Matrix.mul_apply, Fin.sum_univ_succ]

/-- The Schur-complement inverse of `[1 μ'; μ S + μμ']` when `S` is invertible. -/
private theorem inv_blk_of_isUnit {d : ℕ} (μ : Fin d → ℝ) {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : IsUnit S.det) :
    (blk 1 μ μ (S + vecMulVec μ μ))⁻¹ =
      blk (1 + μ ⬝ᵥ S⁻¹ *ᵥ μ) (-(μ ᵥ* S⁻¹)) (-(S⁻¹ *ᵥ μ)) S⁻¹ := by
  refine inv_eq_right_inv ?_
  rw [blk_mul, one_eq_blk]
  congr 1
  · simp [dotProduct_neg]
  · simp
  · rw [mulVec_neg, add_mulVec, mulVec_mulVec, mul_nonsing_inv _ hS, one_mulVec,
      vecMulVec_mulVec, op_smul_eq_smul, add_smul, one_smul]
    abel
  · rw [add_mul, mul_nonsing_inv _ hS, vecMulVec_mul, vecMulVec_neg]
    abel

/-- `[1 μ'; μ S + μμ']` is singular when `S` is. -/
private theorem inv_blk_of_not_isUnit {d : ℕ} (μ : Fin d → ℝ) {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : ¬IsUnit S.det) : (blk 1 μ μ (S + vecMulVec μ μ))⁻¹ = 0 := by
  refine nonsing_inv_apply_not_isUnit _ ?_
  rw [isUnit_iff_ne_zero, not_not, ← exists_mulVec_eq_zero_iff] at hS ⊢
  obtain ⟨v, hv, hSv⟩ := hS
  refine ⟨Fin.cons (-(μ ⬝ᵥ v)) v, fun h => hv ?_, ?_⟩
  · ext i
    simpa using congr_fun h i.succ
  · rw [blk_mulVec, add_mulVec, hSv, vecMulVec_mulVec]
    ext i
    refine Fin.cases ?_ (fun i => ?_) i <;> simp

section Moments

variable {α : Type*} [MeasurableSpace α] (P : Measure α) [IsProbabilityMeasure P] {d : ℕ}
  {Xt : α → EuclideanSpace ℝ (Fin d)}

/-- `E[XX'] = [1 μ'; μ Cov(X̃) + μμ']` with `μ = E X̃`. -/
private theorem secondMoment_augment (hX : MemLp Xt 2 P) :
    secondMoment P (augment ∘ Xt) =
      blk 1 (fun i => ∫ x, (Xt x).ofLp i ∂P) (fun i => ∫ x, (Xt x).ofLp i ∂P)
        (covMatrix P Xt + vecMulVec (fun i => ∫ x, (Xt x).ofLp i ∂P)
          (fun i => ∫ x, (Xt x).ofLp i ∂P)) := by
  have hc : ∀ i, MemLp (fun x => (Xt x).ofLp i) 2 P := fun i => memLp_ofLp hX i
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · simp [secondMoment, blk, augment]
  · simp [secondMoment, blk, augment]
  · simp [secondMoment, blk, augment]
  · have h := covariance_eq_sub (hc i) (hc j)
    simp only [Pi.mul_apply] at h
    simp [secondMoment, blk, augment, covMatrix, vecMulVec_apply, h]

/-- `Cov(X) = [0 0; 0 Cov(X̃)]`: the constant feature has no variance. -/
private theorem covMat_augment :
    covMatrix P (augment ∘ Xt) = blk 0 0 0 (covMatrix P Xt) := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
    simp [covMatrix, blk, augment, covariance_const_left, covariance_const_right]

end Moments

/-- The precision identity `J' E[XX']⁻¹ J = G̃' Cov(X̃)⁻¹ G̃`. So `V = (J' E[XX']⁻¹ J)⁻¹` equals
`(G̃' Cov(X̃)⁻¹ G̃)⁻¹`; `1 + κ` times it is the optimal-SMM limit variance (Gouriéroux et al. 1993,
cited). -/
theorem augJac_inv_secondMoment_eq_inv_covMatrix {α : Type*} [MeasurableSpace α] (P : Measure α)
    [IsProbabilityMeasure P]
    {d k : ℕ} {Xt : α → EuclideanSpace ℝ (Fin d)} (hX : MemLp Xt 2 P)
    (G : Matrix (Fin d) (Fin k) ℝ) :
    (augJac G)ᵀ * (secondMoment P (augment ∘ Xt))⁻¹ * augJac G = Gᵀ * (covMatrix P Xt)⁻¹ * G := by
  rw [secondMoment_augment P hX]
  by_cases hS : IsUnit (covMatrix P Xt).det
  · rw [inv_blk_of_isUnit _ hS, augJac_sandwich]
  · rw [inv_blk_of_not_isUnit _ hS, nonsing_inv_apply_not_isUnit _ hS]
    simp

/-- The logistic sandwich collapses: `J' E[XX']⁻¹ Cov(X) E[XX']⁻¹ J = J' E[XX']⁻¹ J`. -/
theorem augJac_sandwich_eq {α : Type*} [MeasurableSpace α] (P : Measure α) [IsProbabilityMeasure P]
    {d k : ℕ} {Xt : α → EuclideanSpace ℝ (Fin d)} (hX : MemLp Xt 2 P)
    (G : Matrix (Fin d) (Fin k) ℝ) :
    (augJac G)ᵀ * (secondMoment P (augment ∘ Xt))⁻¹ * covMatrix P (augment ∘ Xt) *
        (secondMoment P (augment ∘ Xt))⁻¹ * augJac G =
      (augJac G)ᵀ * (secondMoment P (augment ∘ Xt))⁻¹ * augJac G := by
  rw [secondMoment_augment P hX, covMat_augment]
  by_cases hS : IsUnit (covMatrix P Xt).det
  · rw [inv_blk_of_isUnit _ hS, Matrix.mul_assoc (augJac G)ᵀ,
      Matrix.mul_assoc (augJac G)ᵀ, blk_mul, blk_mul, augJac_sandwich, augJac_sandwich]
    simp [nonsing_inv_mul _ hS]
  · rw [inv_blk_of_not_isUnit _ hS]
    simp

/-- `P[ff']` is symmetric. -/
private theorem transpose_secondMoment {α : Type*} [MeasurableSpace α] (P : Measure α) {p : ℕ}
    (f : α → EuclideanSpace ℝ (Fin p)) : (secondMoment P f)ᵀ = secondMoment P f := by
  ext i j
  simp [secondMoment, mul_comm]

/-- `X = (1, X̃)` is in `L²` when `X̃` is. -/
private theorem memLp_augment {α : Type*} [MeasurableSpace α] {P : Measure α}
    [IsFiniteMeasure P] {d : ℕ} {Xt : α → EuclideanSpace ℝ (Fin d)} (hX : MemLp Xt 2 P) :
    MemLp (augment ∘ Xt) 2 P := by
  refine MemLp.of_eval_piLp fun i => ?_
  refine Fin.cases ?_ (fun i => ?_) i
  · simpa [augment] using memLp_const (1 : ℝ)
  · simpa [augment] using memLp_ofLp hX i

/-- `A⁻¹AA⁻¹ = A⁻¹`, also when `A` is singular and `A⁻¹ = 0`. -/
private theorem inv_mul_self_mul_inv {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) :
    A⁻¹ * A * A⁻¹ = A⁻¹ := by
  by_cases h : IsUnit A.det
  · rw [nonsing_inv_mul _ h, Matrix.one_mul]
  · simp [nonsing_inv_apply_not_isUnit _ h]

namespace Setting

variable {k : ℕ} {Ω : Type u} {𝒳 𝒵 : Type v} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
  [MeasurableSpace 𝒵] (S : Setting Ω 𝒳 𝒵 (EuclideanSpace ℝ (Fin k)))

local notation "E" => EuclideanSpace ℝ (Fin k)

/-- **Proposition S.4, first part** (PDF p. 68; condition 3 on PDF p. 67), conditional: if
`√n λ̂ₙ ⇝ N(0, (1 + κ) M⁻¹ Cov(X) M⁻¹)` with `M = E[XX']`, and
`√n(θ̂ − θ₀) = (J'M⁻¹J)⁻¹ J' √n λ̂ₙ + o*_P(1)`, then
`√n(θ̂ − θ₀) ⇝ N(0, (1 + κ)(J'M⁻¹J)⁻¹)`. No invertibility is assumed: when `J'M⁻¹J` is
singular, Lean's inverse gives `V = (J'M⁻¹J)⁻¹ = 0` and so `B = V J' = 0`; then `hlin` says that
`√n(θ̂ − θ₀) → 0` in outer probability, and the conclusion `⇝ N(0, 0)` is consistent with it. -/
theorem logistic_normality {d : ℕ}
    {Xt : 𝒳 → EuclideanSpace ℝ (Fin d)} (hX : MemLp Xt 2 S.P₀) (G : Matrix (Fin d) (Fin k) ℝ)
    {κ : ℝ} (hκ : 0 ≤ κ) (θ₀ : E) {lamhat : ℕ → Ω → EuclideanSpace ℝ (Fin (d + 1))}
    (hlamm : ∀ n, Measurable (lamhat n))
    (hlam : WeakConv (fun _ => S.μ) (fun (n : ℕ) ω => Real.sqrt n • lamhat n ω) atTop
      (multivariateGaussian 0 ((1 + κ) • ((secondMoment S.P₀ (augment ∘ Xt))⁻¹ *
        covMatrix S.P₀ (augment ∘ Xt) * (secondMoment S.P₀ (augment ∘ Xt))⁻¹))))
    {θhat : ℕ → Ω → E}
    (hlin : DistTendstoOuterProb (fun _ => S.μ)
      (fun (n : ℕ) ω => Real.sqrt n • (θhat n ω - θ₀))
      (fun n ω => WithLp.toLp 2 ((((augJac G)ᵀ * (secondMoment S.P₀ (augment ∘ Xt))⁻¹ *
        augJac G)⁻¹ * (augJac G)ᵀ) *ᵥ (Real.sqrt n • lamhat n ω).ofLp)) atTop) :
    WeakConv (fun _ => S.μ) (fun (n : ℕ) ω => Real.sqrt n • (θhat n ω - θ₀)) atTop
      (multivariateGaussian 0 ((1 + κ) • ((augJac G)ᵀ *
        (secondMoment S.P₀ (augment ∘ Xt))⁻¹ * augJac G)⁻¹)) := by
  have hsand := augJac_sandwich_eq S.P₀ hX G
  have hMT := transpose_secondMoment S.P₀ (augment ∘ Xt)
  have hC := posSemidef_covMatrix (memLp_augment hX)
  set M := secondMoment S.P₀ (augment ∘ Xt)
  set C := covMatrix S.P₀ (augment ∘ Xt)
  set J := augJac G
  set V := (Jᵀ * M⁻¹ * J)⁻¹ with hV
  set L := (1 + κ) • (M⁻¹ * C * M⁻¹) with hLdef
  -- Symmetry of `M⁻¹` and `V`.
  have hMiT : (M⁻¹)ᵀ = M⁻¹ := by rw [transpose_nonsing_inv, hMT]
  have hVT : Vᵀ = V := by
    rw [hV, transpose_nonsing_inv, transpose_mul, transpose_mul, transpose_transpose, hMiT,
      Matrix.mul_assoc]
  -- `(1 + κ) M⁻¹ Cov(X) M⁻¹` is positive semidefinite.
  have hL : L.PosSemidef := by
    have h := hC.mul_mul_conjTranspose_same M⁻¹
    rw [conjTranspose_eq_transpose_of_trivial, hMiT] at h
    exact h.smul (by linarith)
  -- `B((1 + κ) M⁻¹ Cov(X) M⁻¹)B' = (1 + κ) V` with `B = V J'`.
  have hcov : V * Jᵀ * L * (V * Jᵀ)ᵀ = (1 + κ) • V := by
    rw [transpose_mul, transpose_transpose, hVT, hLdef]
    simp only [Matrix.smul_mul, Matrix.mul_smul]
    congr 1
    have h : V * Jᵀ * (M⁻¹ * C * M⁻¹) * (J * V) = V * (Jᵀ * M⁻¹ * C * M⁻¹ * J) * V := by
      simp only [Matrix.mul_assoc]
    rw [h, hsand, hV, inv_mul_self_mul_inv]
  -- E9 (→): `√n λ̂ₙ` converges in distribution.
  have hlm : ∀ n : ℕ, Measurable (fun ω => Real.sqrt n • lamhat n ω) :=
    fun n => (hlamm n).const_smul (Real.sqrt n)
  have hT : TendstoInDistribution (fun (n : ℕ) ω => Real.sqrt n • lamhat n ω) atTop id
      (fun _ => S.μ) (multivariateGaussian 0 L) :=
    (EmpiricalProcess.weakConv_iff_tendstoInDistribution hlm measurable_id).1
      (by rwa [Measure.map_id])
  -- Continuous mapping and E9 (←).
  have hgc : Continuous
      (fun x : EuclideanSpace ℝ (Fin (d + 1)) => WithLp.toLp 2 ((V * Jᵀ) *ᵥ x.ofLp)) := by
    fun_prop
  have hW := (EmpiricalProcess.weakConv_iff_tendstoInDistribution
    (fun n => hgc.measurable.comp (hlm n)) hgc.measurable).2
    (hT.continuous_comp hgc)
  rw [map_multivariateGaussian_mulVec hL, hcov] at hW
  -- E8 with `d(B√n λ̂ₙ, √n(θ̂ₙ − θ₀)) → 0` in outer probability.
  refine EmpiricalProcess.WeakConv.of_distTendstoOuterProb hW
    fun ε hε => (hlin ε hε).congr fun n => ?_
  congr 1
  ext ω
  simp only [Set.mem_ofPred_eq]
  exact ⟨fun h => lt_of_lt_of_eq h (dist_comm _ _), fun h => lt_of_lt_of_eq h (dist_comm _ _)⟩

end Setting

end Adversarial
