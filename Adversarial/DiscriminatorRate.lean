/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/

import Adversarial.DiscBracketing
import EmpiricalProcess.Statistics.SievedMEstimators

/-!
# Theorem S.1: rate of convergence of the discriminator

Online Appendix, Assumptions S.1, S.2, and Theorem S.1 with its proof (PDF p. 51).

* `Setting.sieveBall`: `𝒟_{θ,δ}` at stage `n`, the sieve discriminators within `d_θ`-distance
  `δ` of `D_θ`.
* `Setting.SieveEntropy`: Assumption S.1, with a majorant `J̄_n` of the bracketing integral.
* `Setting.discriminator_rate`: Theorem S.1, `d_θ(D̂_θ, D_θ) = O*_P(δ_n)`, by E3 (VdVW
  Theorem 3.4.1) applied to the pseudo-criterion with `d = d_θ/4`. Curvature is Lemma S.5 (first
  part), the modulus is Lemma S.5 (second part) at radius `4δ'`, and the near-maximization is
  Assumption S.2 through `(𝕄_θ(D) − 𝕄_θ(D_θ))/2 ≤ 𝕄̃_θ(D)`.
-/

universe u v

namespace Adversarial

open MeasureTheory Set Filter
open scoped ENNReal NNReal
open EmpiricalProcess (outerLIntegral outerLIntegral_mono)
open EmpiricalProcess.MEstimators (BoundedOuterProb)
open EmpiricalProcess.SievedMEstimators (penLocSup le_rpow_mul_of_antitone)
open EmpiricalProcess (bracketingIntegral_le_of_bracketingNumber_le bracketingNumber_mono_adm)

/-- The modulus bound `φ_n(δ') = 160 J̄_n(4δ') (1 + √(n/m) + (1 + n/m) J̄_n(4δ') / (2 (4δ')² √n))`
fed to E3. -/
private noncomputable def ratePhi (J : ℕ → ℝ → ℝ) (m : ℕ → ℕ) (n : ℕ) (δ : ℝ) : ℝ :=
  160 * J n (4 * δ) * (1 + Real.sqrt ((n : ℝ) / m n) +
    (1 + (n : ℝ) / m n) * J n (4 * δ) / (2 * (4 * δ) ^ 2 * Real.sqrt n))

/-- The extended-real bound of Lemma S.5 is at most `φ_n` once `J ≤ J̄`. -/
private theorem le_ofReal_ratePhi_aux {J : ℝ≥0∞} {j a b den : ℝ} (hj : 0 ≤ j)
    (hJ : J ≤ ENNReal.ofReal j) (ha : 0 ≤ a) (hb : 0 ≤ b) (hden : 0 < den) :
    160 * J * (1 + ENNReal.ofReal a + (1 + ENNReal.ofReal b) * J / ENNReal.ofReal den) ≤
      ENNReal.ofReal (160 * j * (1 + a + (1 + b) * j / den)) := by
  calc 160 * J * (1 + ENNReal.ofReal a + (1 + ENNReal.ofReal b) * J / ENNReal.ofReal den)
      ≤ 160 * ENNReal.ofReal j *
          (1 + ENNReal.ofReal a + (1 + ENNReal.ofReal b) * ENNReal.ofReal j /
            ENNReal.ofReal den) := by gcongr
    _ = ENNReal.ofReal (160 * j * (1 + a + (1 + b) * j / den)) := by
        simp (disch := positivity) only [ENNReal.ofReal_add, ENNReal.ofReal_mul,
          ENNReal.ofReal_div_of_pos, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]

/-- `J(δ')/δ'^α` decreasing gives `J(t δ) ≤ t^α J(δ)` for `t ≥ 1`. -/
theorem le_rpow_mul_of_ratio {J : ℝ → ℝ} {α : ℝ}
    (hratio : ∀ δ δ', 0 < δ → δ ≤ δ' → J δ' / δ' ^ α ≤ J δ / δ ^ α) {t δ : ℝ} (ht : 1 ≤ t)
    (hδ : 0 < δ) : J (t * δ) ≤ t ^ α * J δ :=
  le_rpow_mul_of_antitone hδ (fun δ₁ δ₂ h₁ h₂ => hratio δ₁ δ₂ (hδ.trans_le h₁) h₂) ht

/-- `φ_n(t δ) ≤ t^α φ_n(δ)` for `t > 1`. -/
private theorem ratePhi_mul_le {J : ℕ → ℝ → ℝ} {m : ℕ → ℕ} {n : ℕ} {α : ℝ} (hα : α ≤ 2)
    (hJ0 : ∀ δ, 0 < δ → 0 ≤ J n δ)
    (hratio : ∀ δ δ', 0 < δ → δ ≤ δ' → J n δ' / δ' ^ α ≤ J n δ / δ ^ α) {t δ : ℝ} (ht : 1 < t)
    (hδ : 0 < δ) : ratePhi J m n (t * δ) ≤ t ^ α * ratePhi J m n δ := by
  have ht0 : 0 < t := one_pos.trans ht
  have h4 : 0 < 4 * δ := by positivity
  have hJ1 := hJ0 _ h4
  have hJt : J n (4 * (t * δ)) ≤ t ^ α * J n (4 * δ) := by
    rw [show 4 * (t * δ) = t * (4 * δ) by ring]
    exact le_rpow_mul_of_ratio hratio ht.le h4
  have hJt0 : 0 ≤ J n (4 * (t * δ)) := hJ0 _ (by positivity)
  have htα : t ^ α ≤ t ^ 2 := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le ht.le hα
  have htα0 : 0 ≤ t ^ α := (Real.rpow_pos_of_pos ht0 α).le
  have hJt2 : J n (4 * (t * δ)) / t ^ 2 ≤ J n (4 * δ) := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  set a := Real.sqrt ((n : ℝ) / m n)
  set b := 1 + (n : ℝ) / m n
  set den := 2 * (4 * δ) ^ 2 * Real.sqrt n
  have hb : 0 ≤ b := by positivity
  have hden : 0 ≤ den := by positivity
  have hX : b * J n (4 * (t * δ)) / (2 * (4 * (t * δ)) ^ 2 * Real.sqrt n) ≤
      b * J n (4 * δ) / den := by
    rw [show b * J n (4 * (t * δ)) / (2 * (4 * (t * δ)) ^ 2 * Real.sqrt n) =
      b * (J n (4 * (t * δ)) / t ^ 2) / den by ring]
    gcongr
  unfold ratePhi
  calc 160 * J n (4 * (t * δ)) * (1 + a + b * J n (4 * (t * δ)) /
        (2 * (4 * (t * δ)) ^ 2 * Real.sqrt n))
      ≤ 160 * (t ^ α * J n (4 * δ)) * (1 + a + b * J n (4 * δ) / den) := by
        apply mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    _ = t ^ α * (160 * J n (4 * δ) * (1 + a + b * J n (4 * δ) / den)) := by ring

/-- `φ_n(δ_n) ≤ C' √n δ_n²` under Assumption S.1 and `n/m ≤ κ + 1`. -/
private theorem ratePhi_le {J : ℕ → ℝ → ℝ} {m : ℕ → ℕ} {n : ℕ} {α C κ δ : ℝ} (hn : 0 < n)
    (hκ : 0 ≤ κ) (hnm : (n : ℝ) / m n ≤ κ + 1) (hJ0 : ∀ δ, 0 < δ → 0 ≤ J n δ)
    (hratio : ∀ δ δ', 0 < δ → δ ≤ δ' → J n δ' / δ' ^ α ≤ J n δ / δ ^ α) (hδ : 0 < δ)
    (hJδ : J n δ ≤ C * δ ^ 2 * Real.sqrt n) :
    ratePhi J m n δ ≤ 160 * (4 ^ α * max C 0) * (1 + Real.sqrt (κ + 1) +
      (1 + (κ + 1)) * (4 ^ α * max C 0) / 32) * Real.sqrt n * δ ^ 2 := by
  set K := 4 ^ α * max C 0 with hK
  have hK0 : 0 ≤ K := mul_nonneg (Real.rpow_nonneg (by norm_num) _) (le_max_right _ _)
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.2 (Nat.cast_pos.2 hn)
  set w := δ ^ 2 * Real.sqrt n with hw
  have hw0 : 0 < w := by positivity
  have h4 : J n (4 * δ) ≤ K * w := by
    calc J n (4 * δ) ≤ 4 ^ α * J n δ := le_rpow_mul_of_ratio hratio (by norm_num) hδ
      _ ≤ 4 ^ α * (max C 0 * w) := by
          gcongr
          calc J n δ ≤ C * δ ^ 2 * Real.sqrt n := hJδ
            _ ≤ max C 0 * w := by
                rw [hw, ← mul_assoc]
                gcongr
                exact le_max_left _ _
      _ = K * w := by ring
  have hJ4 := hJ0 _ (by positivity : (0 : ℝ) < 4 * δ)
  have hnm0 : 0 ≤ (n : ℝ) / m n := by positivity
  have ha : Real.sqrt ((n : ℝ) / m n) ≤ Real.sqrt (κ + 1) := Real.sqrt_le_sqrt hnm
  have hden : 2 * (4 * δ) ^ 2 * Real.sqrt n = 32 * w := by rw [hw]; ring
  have hinner : 1 + Real.sqrt ((n : ℝ) / m n) +
      (1 + (n : ℝ) / m n) * J n (4 * δ) / (2 * (4 * δ) ^ 2 * Real.sqrt n) ≤
      1 + Real.sqrt (κ + 1) + (1 + (κ + 1)) * (K * w) / (32 * w) := by
    rw [hden]
    gcongr
  have hinner0 : 0 ≤ 1 + Real.sqrt ((n : ℝ) / m n) +
      (1 + (n : ℝ) / m n) * J n (4 * δ) / (2 * (4 * δ) ^ 2 * Real.sqrt n) := by positivity
  unfold ratePhi
  calc 160 * J n (4 * δ) * (1 + Real.sqrt ((n : ℝ) / m n) +
        (1 + (n : ℝ) / m n) * J n (4 * δ) / (2 * (4 * δ) ^ 2 * Real.sqrt n))
      ≤ 160 * (K * w) * (1 + Real.sqrt (κ + 1) + (1 + (κ + 1)) * (K * w) / (32 * w)) :=
        mul_le_mul (by linarith) hinner hinner0 (by positivity)
    _ = 160 * K * (1 + Real.sqrt (κ + 1) + (1 + (κ + 1)) * K / 32) * Real.sqrt n * δ ^ 2 := by
        rw [hw]
        field_simp

/-- The `O*_P(1)` hypothesis of E3 from Assumption S.2: `max 0 (−𝕄̃/δ²) ≤ max 0 (y/δ²)` when
`−𝕄̃ ≤ y/2`. -/
private theorem max_zero_div_le {p y c : ℝ} (h : -p ≤ y / 2) (hc : 0 ≤ c) :
    max 0 ((0 - p) / c) ≤ max 0 (y / c) := by
  refine max_le (le_max_left _ _) ?_
  rw [zero_sub]
  rcases le_total 0 y with hy | hy
  · exact (div_le_div_of_nonneg_right (by linarith) hc).trans (le_max_right _ _)
  · exact (div_nonpos_of_nonpos_of_nonneg (by linarith) hc).trans (le_max_left _ _)

namespace Setting

variable {Ω : Type u} {𝒳 : Type v} {𝒵 Θ : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
  [MeasurableSpace 𝒵] (S : Setting Ω 𝒳 𝒵 Θ)

/-- `𝒟_{θ,δ}` at stage `n` (PDF p. 51). -/
def sieveBall (𝒟 : ℕ → Set (𝒳 → ℝ)) (θ : Θ) (n : ℕ) (δ : ℝ) : Set (𝒳 → ℝ) :=
  {D | D ∈ 𝒟 n ∧ discDistSq (S.P₀ + S.model θ) D (S.oracle θ) ≤ ENNReal.ofReal (δ ^ 2)}

/-- **Assumption S.1** with admissible brackets `adm`: `J_[](δ, 𝒟_{θ,δ}, d_θ) ≤ J̄_n(δ)` for a
majorant `J̄_n ≥ 0` with `J̄_n(δ)/δ^α` decreasing for some `α < 2`, and
`J̄_n(δ_n) ≲ δ_n² √n`. All three conditions are required only for all large `n`, so the sieve
may be unrestricted at finitely many stages. -/
def SieveEntropy (adm : (𝒳 → ℝ) → (𝒳 → ℝ) → Prop) (𝒟 : ℕ → Set (𝒳 → ℝ)) (θ : Θ)
    (δn : ℕ → ℝ) : Prop :=
  ∃ α : ℝ, α < 2 ∧ ∃ Jbar : ℕ → ℝ → ℝ, ∃ C : ℝ,
    (∀ᶠ n in atTop, ∀ δ, 0 < δ → 0 ≤ Jbar n δ ∧
      discBracketingIntegral (S.P₀ + S.model θ) adm δ (S.sieveBall 𝒟 θ n δ)
        ≤ ENNReal.ofReal (Jbar n δ)) ∧
    (∀ᶠ n in atTop, ∀ δ δ', 0 < δ → δ ≤ δ' → Jbar n δ' / δ' ^ α ≤ Jbar n δ / δ ^ α) ∧
    ∀ᶠ n in atTop, Jbar n (δn n) ≤ C * δn n ^ 2 * Real.sqrt n

/-- Assumption S.1 is weaker for a larger family of admissible brackets. -/
theorem SieveEntropy.mono {adm adm' : (𝒳 → ℝ) → (𝒳 → ℝ) → Prop}
    (hadm : ∀ ℓ u, adm' ℓ u → adm ℓ u) {𝒟 : ℕ → Set (𝒳 → ℝ)} {θ : Θ} {δn : ℕ → ℝ}
    (h : S.SieveEntropy adm' 𝒟 θ δn) : S.SieveEntropy adm 𝒟 θ δn := by
  obtain ⟨α, hα, Jbar, C, h1, h2, h3⟩ := h
  refine ⟨α, hα, Jbar, C, h1.mono fun n h1n δ hδ => ⟨(h1n δ hδ).1, le_trans ?_ (h1n δ hδ).2⟩,
    h2, h3⟩
  have key := bracketingIntegral_le_of_bracketingNumber_le (adm := adm) (adm₂ := adm')
    (size := discBracketSize (S.P₀ + S.model θ)) (size₂ := discBracketSize (S.P₀ + S.model θ))
    (F₁ := S.sieveBall 𝒟 θ n δ) (F₂ := S.sieveBall 𝒟 θ n δ) (t := δ) one_pos fun ε _ => by
      rw [one_mul]
      exact bracketingNumber_mono_adm hadm _ _ _
  rwa [one_mul, ENNReal.ofReal_one, one_mul] at key

/-- **Theorem S.1** (rate of convergence of the discriminator).

`Dθ` is a version of the oracle: measurable, `[0, 1]`-valued, and equal to `S.oracle θ` almost
everywhere under `P₀ + P_θ`; the sample criterion in `hS2` evaluates it at data points, while the
conclusion measures `d_θ(D̂, ·)` against `S.oracle θ`. `hm` is Assumption 2. `hS1` is
Assumption S.1 (`SieveEntropy` bounds the decreasing majorant of `J/δ^α` at `δ_n`, which implies
the printed bound), with brackets `0 ≤ ℓ`, `u ≤ 1`. `hS2` is Assumption S.2,
`𝕄_θ(D̂) ≥ 𝕄_θ(Dθ) − O_P(δ_n²)`. `hδn` asks `δ_n > 0` eventually; the paper allows `δ_n ≥ 0`. -/
theorem discriminator_rate {κ : ℝ} (hm : GrowingSynthetic S.m κ) (θ : Θ)
    {Dθ : 𝒳 → ℝ} (hDθm : Measurable Dθ) (hDθ : ∀ x, Dθ x ∈ Set.Icc 0 1)
    (hDθae : Dθ =ᵐ[S.P₀ + S.model θ] S.oracle θ)
    {𝒟 : ℕ → Set (𝒳 → ℝ)} (h𝒟 : ∀ n, ∀ D ∈ 𝒟 n, IsDisc D)
    {Dhat : ℕ → Ω → 𝒳 → ℝ} (hDhat : ∀ n ω, Dhat n ω ∈ 𝒟 n)
    {δn : ℕ → ℝ} (hδn : ∀ᶠ n in atTop, 0 < δn n)
    (hS1 : S.SieveEntropy DiscBracketAdm 𝒟 θ δn)
    (hS2 : BoundedOuterProb (fun _ => S.μ) fun n ω =>
      max 0 ((S.sampleCrit n θ Dθ ω - S.sampleCrit n θ (Dhat n ω) ω) / δn n ^ 2)) :
    BoundedOuterProb (fun _ => S.μ) fun n ω =>
      Real.sqrt (discDistSq (S.P₀ + S.model θ) (Dhat n ω) (S.oracle θ)).toReal / δn n := by
  obtain ⟨α, hα, Jbar, C, hJ, hJratio, hJδ⟩ := hS1
  obtain ⟨hκ, hmpos, hmlim⟩ := hm
  have hnm : ∀ᶠ n : ℕ in atTop, (n : ℝ) / S.m n ≤ κ + 1 :=
    (hmlim.eventually_lt_const (lt_add_one κ)).mono fun _ h => h.le
  -- Curvature (Lemma S.5, first part), with `d = d_θ / 4`.
  have hcurv : ∀ D, IsDisc D →
      pseudoPopCrit S.P₀ (S.model θ) Dθ D - pseudoPopCrit S.P₀ (S.model θ) Dθ Dθ ≤
        -(Real.sqrt (discDistSq (S.P₀ + S.model θ) D Dθ).toReal / 4) ^ 2 := by
    intro D hD
    rw [pseudoPopCrit_self, sub_zero, div_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
    have := pseudoPopCrit_le_neg_discDistSq hDθm hDθ hDθae hD
    linarith
  -- The modulus at `δ'` is dominated by the supremum of Lemma S.5 over `𝒟_{θ,4δ'}`.
  have hpt : ∀ (n : ℕ) (δ' : ℝ), 0 < δ' → ∀ ω, ENNReal.ofReal (Real.sqrt n) *
      penLocSup (insert Dθ (𝒟 n))
        (fun D => Real.sqrt (discDistSq (S.P₀ + S.model θ) D Dθ).toReal / 4) (fun _ => 0) 0
        (fun D => S.pseudoSampleCrit n θ Dθ D ω - pseudoPopCrit S.P₀ (S.model θ) Dθ D) Dθ δ' ≤
      ⨆ D ∈ S.sieveBall 𝒟 θ n (4 * δ'), ENNReal.ofReal (Real.sqrt n *
        |S.pseudoSampleCrit n θ Dθ D ω - pseudoPopCrit S.P₀ (S.model θ) Dθ D|) := by
    intro n δ' hδ' ω
    have h4 : 0 < 4 * δ' := by positivity
    rw [penLocSup, ENNReal.mul_iSup]
    refine iSup_le fun D => ?_
    rw [ENNReal.mul_iSup]
    refine iSup_le fun hD => ?_
    obtain ⟨hDS, hdD, -⟩ := hD
    change Real.sqrt (discDistSq (S.P₀ + S.model θ) D Dθ).toReal / 4 < δ' at hdD
    simp only [S.pseudoSampleCrit_self, pseudoPopCrit_self, sub_zero]
    rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    rcases mem_insert_iff.1 hDS with h | hD
    · rw [h, S.pseudoSampleCrit_self, pseudoPopCrit_self]
      simp
    · have hDd := h𝒟 n D hD
      have hmem : discDistSq (S.P₀ + S.model θ) D (S.oracle θ) ≤ ENNReal.ofReal ((4 * δ') ^ 2) := by
        have hne := discDistSq_ne_top (Q := S.P₀ + S.model θ)
          (fun x => ⟨(hDd.2 x).1.le, (hDd.2 x).2.le⟩) hDθ
        rw [← discDistSq_congr_ae hDθae D, ← ENNReal.ofReal_toReal hne]
        exact ENNReal.ofReal_le_ofReal ((Real.sqrt_lt' h4).1 (by linarith)).le
      exact le_iSup₂_of_le (f := fun D (_ : D ∈ S.sieveBall 𝒟 θ n (4 * δ')) =>
        ENNReal.ofReal (Real.sqrt n *
          |S.pseudoSampleCrit n θ Dθ D ω - pseudoPopCrit S.P₀ (S.model θ) Dθ D|)) D
        ⟨hD, hmem⟩ le_rfl
  have key := EmpiricalProcess.SievedMEstimators.boundedOuterProb_sieve_rate (Θ := 𝒳 → ℝ)
    (Ω := fun _ => Ω) (fun _ => S.μ) (fun n => insert Dθ (𝒟 n))
    (fun _ => Dθ) (fun _ => Dθ) Dhat (fun n ω => mem_insert_of_mem _ (hDhat n ω))
    (fun n ω D => S.pseudoSampleCrit n θ Dθ D ω)
    (fun _ _ D => pseudoPopCrit S.P₀ (S.model θ) Dθ D)
    (fun _ _ D => Real.sqrt (discDistSq (S.P₀ + S.model θ) D Dθ).toReal / 4)
    (fun _ _ _ => by positivity) (fun _ => 0) δn (fun n => Real.sqrt n) (ratePhi Jbar S.m)
    (α := α)
    (C := 160 * (4 ^ α * max C 0) *
      (1 + Real.sqrt (κ + 1) + (1 + (κ + 1)) * (4 ^ α * max C 0) / 32))
    hα (by positivity) (Eventually.of_forall fun _ => mem_insert _ _) hδn
    ((eventually_gt_atTop 0).mono fun n hn => Real.sqrt_pos.2 (Nat.cast_pos.2 hn))
    (hδn.mono fun _ h => h.le)
    (Eventually.of_forall fun n ω D hD hdpos => by
      rcases mem_insert_iff.1 hD with h | hD
      · have h0 : discDistSq (S.P₀ + S.model θ) Dθ Dθ = 0 := by
          rw [discDistSq, discHellSq_self, discHellSq_self, add_zero]
        simp only [h, h0, ENNReal.toReal_zero, Real.sqrt_zero, zero_div, lt_irrefl] at hdpos
      · exact hcurv D (h𝒟 n D hD))
    (Eventually.of_forall fun n ω => by
      simp only [sub_self]
      positivity)
    (by
      filter_upwards [hδn, eventually_gt_atTop 0, hmpos, hJ] with n hδ hn hmn hJn δ' hδ'
      have hδ'0 : 0 < δ' := hδ.trans hδ'
      have h4 : 0 < 4 * δ' := by positivity
      obtain ⟨hj0, hJle⟩ := hJn (4 * δ') h4
      calc _ ≤ outerLIntegral S.μ (fun ω => ⨆ D ∈ S.sieveBall 𝒟 θ n (4 * δ'),
            ENNReal.ofReal (Real.sqrt n *
              |S.pseudoSampleCrit n θ Dθ D ω - pseudoPopCrit S.P₀ (S.model θ) Dθ D|)) :=
          outerLIntegral_mono (hpt n δ' hδ'0)
        _ ≤ _ := S.outerLIntegral_sup_pseudoSampleCrit_le θ hDθm hDθ hDθae h4
            (fun D (hD : D ∈ S.sieveBall 𝒟 θ n (4 * δ')) => ⟨h𝒟 n D hD.1, hD.2⟩) hn hmn
        _ ≤ ENNReal.ofReal (ratePhi Jbar S.m n δ') :=
          le_ofReal_ratePhi_aux hj0 hJle (Real.sqrt_nonneg _) (by positivity) (by positivity))
    (by
      filter_upwards [hδn, hJ, hJratio] with n hδ hJn hJr t ht
      exact ratePhi_mul_le hα.le (fun δ hδ => (hJn δ hδ).1) hJr ht hδ)
    (by
      filter_upwards [hδn, eventually_gt_atTop 0, hnm, hJ, hJratio, hJδ] with n hδ hn hnm' hJn hJr
        hJδ'
      exact ratePhi_le hn hκ hnm' (fun δ hδ => (hJn δ hδ).1) hJr hδ hJδ')
    (BoundedOuterProb.of_abs_le (c := 1) hS2 (Eventually.of_forall fun n ω => by
      have hD := h𝒟 n _ (hDhat n ω)
      have h := S.half_sub_le_pseudoSampleCrit n θ hDθ hD ω
      change |max 0 ((S.pseudoSampleCrit n θ Dθ Dθ ω - S.pseudoSampleCrit n θ Dθ (Dhat n ω) ω) /
        δn n ^ 2)| ≤ 1 * |max 0 ((S.sampleCrit n θ Dθ ω - S.sampleCrit n θ (Dhat n ω) ω) /
          δn n ^ 2)|
      rw [S.pseudoSampleCrit_self, one_mul, abs_of_nonneg (le_max_left _ _),
        abs_of_nonneg (le_max_left _ _)]
      exact max_zero_div_le (by linarith) (sq_nonneg _)))
  refine BoundedOuterProb.of_abs_le (c := 4) key (Eventually.of_forall fun n ω => le_of_eq ?_)
  rw [discDistSq_congr_ae hDθae (Dhat n ω), div_right_comm, abs_div _ (4 : ℝ),
    abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  ring

end Setting

end Adversarial
