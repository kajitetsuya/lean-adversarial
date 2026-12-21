# Upgrading to 0.2.0

The public entry point is still `import Adversarial`. Version 0.2.0 moves the library to Lean
and Mathlib 4.37.1 and to lean-empirical-process 0.2.0, uses that library's results where they
now cover local ones, and generalizes two groups of results with its new tools. Every numbered
result of the paper keeps its Lean statement and name, apart from the declarations listed below.
Check the arguments and conclusions even when a name is unchanged. Result numbers here follow
arXiv:2007.06169v2, as Lean names do; the [result map](Results.md) gives the Econometrica
numbering.

## New pins

| Dependency | 0.1.0 | 0.2.0 |
| --- | --- | --- |
| Lean | `4.35.0` | `4.37.1` |
| Mathlib | `v4.35.0`, commit `56a005855ea17e0b0958f73ec801ae140b0a1679` | `v4.37.1`, commit `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf` |
| lean-empirical-process | `v0.1.0`, commit `8224ecc778542de65a87e1c6b266a4117b445dbf` | `v0.2.0`, commit `4e877e526d31a52bf60042dcdfa171d808966210` |

Update Lean, Mathlib, and this package together. A project that requires this package must use
the same Mathlib commit, and lean-empirical-process 0.2.0 needs Lean and Mathlib 4.37.1. Set the
project's `lean-toolchain` to `leanprover/lean4:v4.37.1` and the `rev` of this package to
`"v0.2.0"`, then run `lake update`. Like lean-empirical-process, the package now sets
`allowNonModules = true`, which keeps the import visibility of its files under modular Mathlib.

Four definitions are now explicitly `noncomputable`: `Adversarial.Setting.paramClass`,
`Adversarial.Setting.paramClassZ`, `Adversarial.logitCube`, and `Adversarial.GaussLoc.ParamE`.
Their mathematical definitions are unchanged. Code that wraps one of them in another data-valued
definition may need the same modifier.

## Removed declarations

| 0.1.0 declaration | What to use in 0.2.0 |
| --- | --- |
| `Adversarial.bracketingNumber_le_of_map` | `EmpiricalProcess.bracketingNumber_le_of_map`, the same statement, in `EmpiricalProcess.Bracketing.Transport` |
| `Adversarial.bracketingNumber_mono_adm` | `EmpiricalProcess.bracketingNumber_mono_adm`, the same statement, in the same module |
| `Adversarial.remEntropy_of_lipschitz` | `Adversarial.tendsto_outerLIntegral_empProcSup_remFun_of_lipschitz`, under weaker hypotheses and with a different conclusion; see [the remainders of Lemma S.1](#the-remainders-of-lemma-s1-under-a-lipschitz-condition) |
| `Adversarial.bernsteinUpperCoeff`, `Adversarial.bernsteinLowerCoeff` | No definition: the new coefficients are written out in the statements; see [the Bernstein bounds](#the-bernstein-bounds-for-the-log-discriminator-ratio) |
| `Adversarial.bernsteinUpperCoeff_pos`, `Adversarial.bernsteinLowerCoeff_pos` | `positivity` for the upper coefficient 2δ²(1 + √c)²; for the lower coefficient, `Real.add_one_lt_exp` with u = δ log c gives 1 + u < eᵘ, so 2(1 − c^{−δ}(1 + δ log c)) > 0 |
| `Adversarial.bernstein_density_lower`, `Adversarial.bernstein_density_upper`, `Adversarial.powerTailDensityKernel` | The pointwise inequalities are no longer exported. The integrated bounds they served come from `EmpiricalProcess.MaximumLikelihood.mul_tailPower_le_bernsteinSq` and `EmpiricalProcess.MaximumLikelihood.bernsteinSq_le_hellingerSq_add_tailPower`, in `EmpiricalProcess.Statistics.MaximumLikelihood.HellingerComparisons` |

The module `Adversarial.BernsteinScalar`, which held the last three rows, is removed; the library
now has 61 modules.

## Renamed declarations

| 0.1.0 name | 0.2.0 name |
| --- | --- |
| `Adversarial.bernsteinLowerCoeff_mul_tailPower_le` | `Adversarial.mul_tailPower_le_bernsteinFunSq_log_disc` |
| `Adversarial.bernsteinLowerCoeff_mul_tailPower_one_sub_le` | `Adversarial.mul_tailPower_le_bernsteinFunSq_log_one_sub_disc` |

Both statements also change; see the next section.

## Changed statements

### The Bernstein bounds for the log discriminator ratio

Write h_θ(D, D_θ)² for `discHellSq (P₀ + P) D (oracleDisc P₀ P)`, ‖·‖²_{P₀,B} for
`bernsteinFunSq P₀`, and P₀[(D_θ/D)^δ ; D_θ/D > c] for `tailPower P₀ (fun x => oracleDisc P₀ P x / D x) c δ`.
The four bounds keep their form,

- upper: ‖δ log(D/D_θ)‖²_{P₀,B} ≤ C_up h_θ(D, D_θ)² + 2P₀[(D_θ/D)^δ ; D_θ/D > c],
- lower: C_low P₀[(D_θ/D)^δ ; D_θ/D > c] ≤ ‖δ log(D/D_θ)‖²_{P₀,B},

with the same pair for 1 − D and 1 − D_θ under P_θ. Their coefficients change, and the lower
bounds no longer need δ ≤ 1:

| Declarations | 0.1.0 | 0.2.0 |
| --- | --- | --- |
| `Adversarial.bernsteinFunSq_log_disc_le`, `Adversarial.bernsteinFunSq_log_one_sub_disc_le` (upper; c > 1, δ in (0, 1]) | C_up = `bernsteinUpperCoeff c δ` = 2δ(1 + √c)² | C_up = `2 * δ ^ 2 * (1 + Real.sqrt c) ^ 2` = 2δ²(1 + √c)², smaller by the factor δ |
| `Adversarial.mul_tailPower_le_bernsteinFunSq_log_disc`, `Adversarial.mul_tailPower_le_bernsteinFunSq_log_one_sub_disc` (lower) | C_low = `bernsteinLowerCoeff c δ` = (1 − c^{−δ})², for c > 1 and δ in (0, 1] | C_low = `2 * (1 - c ^ (-δ) * (1 + δ * Real.log c))` = 2(1 − c^{−δ}(1 + δ log c)), for c > 1 and δ > 0 |

Both changes strengthen the bounds. With u = δ log c > 0, the new lower coefficient exceeds the
old one by e^{−u}(2 sinh u − 2u) > 0. At a call site of a lower bound, drop the argument
`hδ1 : δ ≤ 1`. The upper bounds take the same arguments as before.

`Adversarial.TailCond`, `Adversarial.BernsteinCond`, `Adversarial.tailPower`, and the statement of
`Adversarial.tailCond_iff_bernsteinCond` are unchanged. Its proof now gives the Bernstein
condition with C = 2δ²(1 + √c)² + 2M from condition (T) with constants (δ, c, M).

### The remainders of Lemma S.1 under a Lipschitz condition

`Adversarial.Setting.normality_of_lipschitz` keeps its name and conclusion. Its hypotheses are
weaker: the Lipschitz envelopes need a finite second moment instead of exponential moments of every
order, and the Lipschitz bound needs to hold only almost everywhere.

| 0.1.0 hypotheses | 0.2.0 hypotheses |
| --- | --- |
| `hMX : ∀ x, 0 ≤ MX x` and `hMXexp : ∀ c : ℝ, Integrable (fun x => Real.exp (c * MX x)) S.P₀` | `hMX2 : MemLp MX 2 S.P₀` |
| `hlipX : ∀ θ ∈ Metric.ball θ₀ ρ, ∀ θ' ∈ Metric.ball θ₀ ρ, ∀ x, \|Real.log (D θ x) - Real.log (D θ' x)\| ≤ MX x * ‖θ - θ'‖` | `hlipX : ∀ᵐ x ∂S.P₀, ∀ θ ∈ Metric.ball θ₀ ρ, ∀ θ' ∈ Metric.ball θ₀ ρ, \|Real.log (D θ x) - Real.log (D θ' x)\| ≤ MX x * ‖θ - θ'‖` |
| `hMZ`, `hMZexp`, and `hlipZ`, the same on the shock side under `S.Pz` | `hMZ2 : MemLp MZ 2 S.Pz` and `hlipZ` almost everywhere under `S.Pz` |

The other hypotheses, among them the measurability of the envelopes and the almost-everywhere
gradients at θ₀, are unchanged. A pointwise Lipschitz proof `h` becomes
`ae_of_all _ fun x θ hθ θ' hθ' => h θ hθ θ' hθ' x`.

The deleted `Adversarial.remEntropy_of_lipschitz` derived the entropy condition
`Adversarial.RemEntropy` from such an envelope with exponential moments. Its replacement,
`Adversarial.tendsto_outerLIntegral_empProcSup_remFun_of_lipschitz`, skips the entropy condition:
under the hypotheses above it shows that the outer mean of sup_{h ∈ K} |𝔾_{m n}(remFun n h)| tends
to 0 for every bounded K and any sample sizes m n → ∞. It rests on the library's
`EmpiricalProcess.tendsto_outerLIntegral_empProcSup_localLinearError`. To obtain uniform
negligibility from it, use `Adversarial.Setting.uniformNegligible_remX_of_tendsto` and
`Adversarial.Setting.uniformNegligible_remZ_of_tendsto`. `Adversarial.RemEntropy`,
`Adversarial.tendsto_outerLIntegral_empProcSup`, `Adversarial.Setting.uniformNegligible_remX`,
`Adversarial.Setting.uniformNegligible_remZ`, and `Adversarial.Setting.normality_of_remEntropy` are
unchanged. No declaration of 0.2.0 derives `RemEntropy`; callers of `normality_of_remEntropy` who
relied on `remEntropy_of_lipschitz` should use `normality_of_lipschitz`.

## Additional entry points

- `Adversarial.tendsto_outerLIntegral_empProcSup_remFun_of_lipschitz`, described above.
- `Adversarial.remFun_eq_localLinearError`: the rescaled remainder `remFun g ġ θ₀ n` is the
  library's `EmpiricalProcess.localLinearError g (innerSL ℝ ∘ ġ) θ₀ (√n)⁻¹`, for every n,
  n = 0 included.
- `Adversarial.Setting.uniformNegligible_remX_of_tendsto`,
  `Adversarial.Setting.uniformNegligible_remZ_of_tendsto`: uniform negligibility of the two
  remainders of Lemma S.1 once, for every compact K, the outer mean of the supremum of the
  empirical process over K tends to 0. The versions with `Adversarial.RemEntropy` now go through
  them.
- `Adversarial.mixLogRatio_eq_mixLog`: for f, p ≥ 0, `mixLogRatio f p` is the library's
  `EmpiricalProcess.MaximumLikelihood.mixLog` of `Real.toNNReal ∘ p` and `Real.toNNReal ∘ f`,
  at every point, including where p = 0.

## What did not change

Apart from the declarations above, every exported statement of 0.1.0 is unchanged, and so is
every Lean statement of a numbered result of the paper. The mixture-log Bernstein bounds keep the
paper's constant 4, although their proofs now come from the library's sharper bounds. The
[result map](Results.md) and [Deviations, corrections, and open hypotheses](Deviations.md) describe
version 0.2.0.
