# Upgrading to 0.3.0

Version 0.3.0 moves the library to lean-empirical-process 0.3.0, which renames many of its
declarations and modules, and renames declarations and modules of `Adversarial` in the same way. No
statement of `Adversarial` changed apart from names. Lean and Mathlib stay at 4.37.1.

| Dependency | 0.2.0 | 0.3.0 |
| --- | --- | --- |
| lean-empirical-process | `v0.2.0`, commit `4e877e526d31a52bf60042dcdfa171d808966210` | `v0.3.0`, commit `aa2dc05f7c4aa2c8715e90c4b5a2fc324dcfa845` |
| lean-stochastic-limit | not needed | `v0.1.0`, commit `a747b283247dbe545c61c8d7075f729000daad20`, required by lean-empirical-process |

Set the `rev` of this package to `"v0.3.0"`, then run `lake update`. If your project also uses
lean-empirical-process directly, set that `rev` to `"v0.3.0"` too. Its
[upgrade notes](https://github.com/kajitetsuya/lean-empirical-process/blob/v0.3.0/docs/Renaming.md)
list the old and new names. The results of lean-empirical-process that the 0.2.0 section below names
keep their names in 0.3.0.

## Renamed declarations and modules

The names now follow Mathlib's conventions: a theorem is named after its conclusion, then its
hypotheses, and no name of a declaration carries a result number or an author's name. 185 public
declarations and 25 modules have new names, and the old names are not kept as aliases. No statement
changed apart from the names in it, and the arguments keep their names and order. The
[result map](Results.md) links the numbered results of the paper to the new names.

The namespace `Adversarial.GaussLoc` is now `Adversarial.GaussianLocation`. For 69 declarations this is
the only change, and the table leaves them out. The namespace `Adversarial.External` is gone; its
declarations are in `Adversarial`.

| 0.2.0 name | 0.3.0 name |
| --- | --- |
| `Adversarial.External.BauerKohlerApprox` | `Adversarial.HierModelApproximation` |
| `Adversarial.External.DerivBounded` | `Adversarial.DerivBounded` |
| `Adversarial.External.HierModel` | `Adversarial.HierModel` |
| `Adversarial.External.HierModel.abs_le` | `Adversarial.HierModel.abs_le` |
| `Adversarial.External.NAdmissible` | `Adversarial.AdmissibleActivation` |
| `Adversarial.External.PCSmooth` | `Adversarial.HolderSmooth` |
| `Adversarial.External.hierModel_zero` | `Adversarial.hierModel_fun_zero` |
| `Adversarial.External.nAdmissible_sigmoid_zero` | `Adversarial.admissibleActivation_sigmoid_zero` |
| `Adversarial.FBounded` | `Adversarial.TwoLayerBounded` |
| `Adversarial.FBounded.mono` | `Adversarial.TwoLayerBounded.mono` |
| `Adversarial.FIdx` | `Adversarial.TwoLayerIdx` |
| `Adversarial.GaussLoc.assumption5` | `Adversarial.GaussianLocation.localRegularity` |
| `Adversarial.GaussLoc.discX` | `Adversarial.GaussianLocation.discExt` |
| `Adversarial.GaussLoc.discX_ae_eq` | `Adversarial.GaussianLocation.discExt_ae_eq` |
| `Adversarial.GaussLoc.discX_eq` | `Adversarial.GaussianLocation.discExt_eq` |
| `Adversarial.GaussLoc.discX_zero` | `Adversarial.GaussianLocation.discExt_zero` |
| `Adversarial.GaussLoc.ext` | `Adversarial.GaussianLocation.extSetting` |
| `Adversarial.GaussLoc.ext_Pz` | `Adversarial.GaussianLocation.extSetting_Pz` |
| `Adversarial.GaussLoc.ext_P₀` | `Adversarial.GaussianLocation.extSetting_P₀` |
| `Adversarial.GaussLoc.ext_P₀_eq_model` | `Adversarial.GaussianLocation.extSetting_P₀_eq_model` |
| `Adversarial.GaussLoc.ext_T` | `Adversarial.GaussianLocation.extSetting_T` |
| `Adversarial.GaussLoc.ext_T_θ₀E` | `Adversarial.GaussianLocation.extSetting_T_θ₀E` |
| `Adversarial.GaussLoc.ext_model` | `Adversarial.GaussianLocation.extSetting_model` |
| `Adversarial.GaussLoc.ext_model_eq` | `Adversarial.GaussianLocation.extSetting_model_eq` |
| `Adversarial.GaussLoc.ext_model_θ₀E` | `Adversarial.GaussianLocation.extSetting_model_θ₀E` |
| `Adversarial.GaussLoc.gaussLam` | `Adversarial.GaussianLocation.oracleCoeff` |
| `Adversarial.GaussLoc.glivenkoCantelli_X` | `Adversarial.GaussianLocation.glivenkoCantelli_log_disc` |
| `Adversarial.GaussLoc.glivenkoCantelli_Z` | `Adversarial.GaussianLocation.glivenkoCantelli_log_one_sub_disc` |
| `Adversarial.GaussLoc.hTildeDist_eq` | `Adversarial.GaussianLocation.invertedHellDist_eq` |
| `Adversarial.GaussLoc.hrE` | `Adversarial.GaussianLocation.closedBall_subset_paramE` |
| `Adversarial.GaussLoc.isDisc_discX` | `Adversarial.GaussianLocation.isDisc_discExt` |
| `Adversarial.GaussLoc.lemmaS4` | `Adversarial.GaussianLocation.abs_hellSq_mixture_sub_integral_le` |
| `Adversarial.GaussLoc.logitDisc_gauss_ae` | `Adversarial.GaussianLocation.logitDisc_oracleCoeff_ae_eq` |
| `Adversarial.GaussLoc.logitDisc_gauss_eq` | `Adversarial.GaussianLocation.logitDisc_oracleCoeff_eq` |
| `Adversarial.GaussLoc.nearMinOrthE` | `Adversarial.GaussianLocation.nearMinOrth_discE` |
| `Adversarial.GaussLoc.nearMinOrth_ext` | `Adversarial.GaussianLocation.nearMinOrth_discExt` |
| `Adversarial.GaussLoc.normality_cov` | `Adversarial.GaussianLocation.limitCov_eq_two` |
| `Adversarial.GaussLoc.oracle_ae` | `Adversarial.GaussianLocation.oracle_ae_eq_half` |
| `Adversarial.GaussLoc.pdf_eq` | `Adversarial.GaussianLocation.gaussianPDFReal_eq_mul_exp` |
| `Adversarial.GaussLoc.rateE` | `Adversarial.GaussianLocation.boundedOuterProb_sqrt_mul_norm_θhatE_sub` |
| `Adversarial.GaussLoc.rootDens_ae` | `Adversarial.GaussianLocation.rootDens_ae_eq_sqrt` |
| `Adversarial.GaussLoc.tildeInfo_eq` | `Adversarial.GaussianLocation.adversarialInfo_eq` |
| `Adversarial.GaussLoc.θhat_le` | `Adversarial.GaussianLocation.sampleCrit_θhat_le` |
| `Adversarial.HIdx` | `Adversarial.HierNetIdx` |
| `Adversarial.Setting.Assumption5` | `Adversarial.Setting.LocalRegularity` |
| `Adversarial.Setting.Assumption5.integrable_tilde` | `Adversarial.Setting.LocalRegularity.integrable_adversarialInfoIntegrand` |
| `Adversarial.Setting.DiscBracketAdmS3` | `Adversarial.Setting.WeightedDiscBracketAdm` |
| `Adversarial.Setting.bernsteinFunSq_log_one_sub_oracle_ratio_le` | `Adversarial.Setting.bernsteinFunSq_log_one_sub_oracle_div_le` |
| `Adversarial.Setting.curvature_of_local` | `Adversarial.Setting.exists_mul_hellDist_sq_le_popCrit_sub` |
| `Adversarial.Setting.curvature_of_specified` | `Adversarial.Setting.half_mul_hellDist_sq_le_popCrit_sub` |
| `Adversarial.Setting.expansion_of_dqm` | `Adversarial.Setting.oracleCrit_expansion_of_dqm` |
| `Adversarial.Setting.generator_rate'` | `Adversarial.Setting.generator_rate_of_boundedOuterProb` |
| `Adversarial.Setting.hTildeDist` | `Adversarial.Setting.invertedHellDist` |
| `Adversarial.Setting.hTildeDist_le_of_local` | `Adversarial.Setting.invertedHellDist_le_of_local` |
| `Adversarial.Setting.hTildeDist_le_two` | `Adversarial.Setting.invertedHellDist_le_two` |
| `Adversarial.Setting.hTildeDist_nonneg` | `Adversarial.Setting.invertedHellDist_nonneg` |
| `Adversarial.Setting.hTildeSq` | `Adversarial.Setting.invertedHellSq` |
| `Adversarial.Setting.hTildeSq_comm` | `Adversarial.Setting.invertedHellSq_comm` |
| `Adversarial.Setting.hTildeSq_le_four` | `Adversarial.Setting.invertedHellSq_le_four` |
| `Adversarial.Setting.hTildeSq_self` | `Adversarial.Setting.invertedHellSq_self` |
| `Adversarial.Setting.hellDist_le_of_uniformDQM` | `Adversarial.Setting.exists_hellDist_le_of_uniformDQM` |
| `Adversarial.Setting.ident_of_specified` | `Adversarial.Setting.exists_popCrit_add_le_of_specified` |
| `Adversarial.Setting.integrable_log_one_sub_version` | `Adversarial.Setting.integrable_log_one_sub_of_ae_eq_oracle` |
| `Adversarial.Setting.integrable_log_version` | `Adversarial.Setting.integrable_log_of_ae_eq_oracle` |
| `Adversarial.Setting.integrable_tildeInfoIntegrand_of_smooth` | `Adversarial.Setting.integrable_adversarialInfoIntegrand_of_smooth` |
| `Adversarial.Setting.le_hellDist_of_uniformDQM` | `Adversarial.Setting.exists_le_hellDist_of_uniformDQM` |
| `Adversarial.Setting.lemmaS1` | `Adversarial.Setting.localExpansion_of_popExpansion` |
| `Adversarial.Setting.lemmaS4` | `Adversarial.Setting.abs_hellSq_mixture_sub_integral_le` |
| `Adversarial.Setting.linTerm_eq_centred` | `Adversarial.Setting.linTerm_eq_empiricalVec_sub` |
| `Adversarial.Setting.linVar_eq_of_correct` | `Adversarial.Setting.linVar_eq_smul_fisherInfo` |
| `Adversarial.Setting.mixtureDQM` | `Adversarial.Setting.dqm_mixture` |
| `Adversarial.Setting.neuralNet_approx` | `Adversarial.Setting.exists_mem_nnSieve_discDistSq_oracle_le_of_hierModelApproximation` |
| `Adversarial.Setting.neuralNet_approx_sigmoid` | `Adversarial.Setting.exists_mem_nnSieve_sigmoid_discDistSq_oracle_le` |
| `Adversarial.Setting.neuralNet_approx_unconditional` | `Adversarial.Setting.exists_mem_nnSieve_discDistSq_oracle_le` |
| `Adversarial.Setting.outerLIntegral_sup_logRatio_le` | `Adversarial.Setting.outerLIntegral_sup_log_div_le` |
| `Adversarial.Setting.sampleCrit_sub_le_logRatio` | `Adversarial.Setting.sampleCrit_sub_le_log_div` |
| `Adversarial.Setting.tendsto_measure_sampleCrit_uniform` | `Adversarial.Setting.tendsto_measure_sampleCrit_sub_popCrit` |
| `Adversarial.Setting.tildeInfo` | `Adversarial.Setting.adversarialInfo` |
| `Adversarial.Setting.tildeInfoIntegrand` | `Adversarial.Setting.adversarialInfoIntegrand` |
| `Adversarial.Setting.tildeInfo_eq_fisherInfo` | `Adversarial.Setting.adversarialInfo_eq_fisherInfo` |
| `Adversarial.abs_hEval_le` | `Adversarial.abs_hierNetEval_le` |
| `Adversarial.abs_hEval_sub_le` | `Adversarial.abs_hierNetEval_sub_le` |
| `Adversarial.abs_le_of_fBounded` | `Adversarial.TwoLayerBounded.abs_le` |
| `Adversarial.bauerKohlerApprox` | `Adversarial.hierModelApproximation` |
| `Adversarial.bernsteinFunSq_log_disc_le` | `Adversarial.bernsteinFunSq_log_div_oracleDisc_le` |
| `Adversarial.bernsteinFunSq_log_one_sub_disc_le` | `Adversarial.bernsteinFunSq_log_one_sub_div_le` |
| `Adversarial.bernsteinFunSq_log_oracleDisc_ratio_le` | `Adversarial.bernsteinFunSq_log_oracleDisc_div_le` |
| `Adversarial.bernsteinFun_le_of_abs_le` | `Adversarial.exists_bernsteinFun_le_of_abs_le` |
| `Adversarial.bkApprox_of_tendsto` | `Adversarial.exists_abs_hierNetEval_sub_le_of_tendsto` |
| `Adversarial.bkTheorem2` | `Adversarial.exists_abs_twoLayerEval_sub_le_of_holderSmooth` |
| `Adversarial.bracketingNumber_le_of_lipschitz_bernstein` | `Adversarial.exists_bracketingNumber_le_of_lipschitz_envelope` |
| `Adversarial.bracketingNumber_le_of_lipschitz_bernstein_explicit` | `Adversarial.bracketingNumber_le_of_lipschitz_envelope` |
| `Adversarial.card_hIdx_le` | `Adversarial.card_hierNetIdx_le` |
| `Adversarial.continuous_hEval` | `Adversarial.continuous_hierNetEval` |
| `Adversarial.eventually_nnMesh` | `Adversarial.eventually_nnMesh_bounds` |
| `Adversarial.exists_cell` | `Adversarial.exists_abs_sub_center_le` |
| `Adversarial.exists_fEval_comp_linear` | `Adversarial.exists_twoLayerEval_eq_comp_linear` |
| `Adversarial.exists_fEval_sum` | `Adversarial.exists_twoLayerEval_eq_sum` |
| `Adversarial.exists_hEval_eq_of_le` | `Adversarial.exists_hierNetEval_eq_of_le` |
| `Adversarial.exists_mem_nnSieve_discDistSq_le` | `Adversarial.exists_mem_nnSieve_discDistSq_le_of_hierModelApproximation` |
| `Adversarial.fEval` | `Adversarial.twoLayerEval` |
| `Adversarial.hEval` | `Adversarial.hierNetEval` |
| `Adversarial.hEval_succ_assemble` | `Adversarial.exists_hierNetEval_succ_eq_sum` |
| `Adversarial.hasDerivAt_log_div` | `Adversarial.hasDerivAt_log_div_add` |
| `Adversarial.lemmaS6` | `Adversarial.bracketingNumber_netClass_le` |
| `Adversarial.mul_tailPower_le_bernsteinFunSq_log_disc` | `Adversarial.mul_tailPower_le_bernsteinFunSq_log_div_oracleDisc` |
| `Adversarial.mul_tailPower_le_bernsteinFunSq_log_one_sub_disc` | `Adversarial.mul_tailPower_le_bernsteinFunSq_log_one_sub_div` |
| `Adversarial.nAdmissible_mono` | `Adversarial.AdmissibleActivation.mono` |
| `Adversarial.nAdmissible_sigmoid` | `Adversarial.admissibleActivation_sigmoid` |
| `Adversarial.nnCalibration` | `Adversarial.nnMesh_calibration` |
| `Adversarial.popCrit_oracleDisc_eq` | `Adversarial.popCrit_oracleDisc_eq_neg_toReal_popLoss` |
| `Adversarial.posDef_exists_mul_norm_sq_le` | `Adversarial.exists_mul_norm_sq_le_quadForm` |
| `Adversarial.posSemidef_limitCov` | `Adversarial.posSemidef_mul_mul_of_isHermitian` |
| `Adversarial.sandwich_eq` | `Adversarial.augJac_sandwich_eq` |
| `Adversarial.smm_var_eq` | `Adversarial.augJac_inv_secondMoment_eq_inv_covMatrix` |
| `Adversarial.tendsto_outerLIntegral_empProcSup` | `Adversarial.tendsto_outerLIntegral_empProcSup_of_remEntropy` |

The modules below moved. A project that imports only `Adversarial` needs no change for them.

| 0.2.0 module | 0.3.0 module |
| --- | --- |
| `Adversarial.BauerKohler.CubeNet` | `Adversarial.NeuralApproximation.CubeNetwork` |
| `Adversarial.BauerKohler.PowerNet` | `Adversarial.NeuralApproximation.PolynomialNetwork` |
| `Adversarial.BauerKohler.Ridge` | `Adversarial.NeuralApproximation.RidgePowers` |
| `Adversarial.BauerKohler.SigmoidAdmissible` | `Adversarial.NeuralApproximation.Sigmoid` |
| `Adversarial.BauerKohler.Taylor` | `Adversarial.NeuralApproximation.Taylor` |
| `Adversarial.BauerKohler.Theorem2` | `Adversarial.NeuralApproximation.SmoothFunction` |
| `Adversarial.BauerKohler.Theorem3` | `Adversarial.NeuralApproximation.HierarchicalModel` |
| `Adversarial.Examples.GaussConsistency` | `Adversarial.Examples.GaussianConsistency` |
| `Adversarial.Examples.GaussDQM` | `Adversarial.Examples.GaussianDQM` |
| `Adversarial.Examples.GaussDQMExpansion` | `Adversarial.Examples.GaussianDQMExpansion` |
| `Adversarial.Examples.GaussEuclid` | `Adversarial.Examples.GaussianEuclid` |
| `Adversarial.Examples.GaussExpansion` | `Adversarial.Examples.GaussianExpansion` |
| `Adversarial.Examples.GaussLemmaS1` | `Adversarial.Examples.GaussianLocalExpansion` |
| `Adversarial.Examples.GaussLemmaS4` | `Adversarial.Examples.GaussianMixture` |
| `Adversarial.Examples.GaussLocation` | `Adversarial.Examples.GaussianLocation` |
| `Adversarial.Examples.GaussLogistic` | `Adversarial.Examples.GaussianLogistic` |
| `Adversarial.Examples.GaussNormality` | `Adversarial.Examples.GaussianNormality` |
| `Adversarial.Examples.GaussRate` | `Adversarial.Examples.GaussianRate` |
| `Adversarial.Examples.GaussSieve` | `Adversarial.Examples.GaussianSieve` |
| `Adversarial.External.BauerKohler` | `Adversarial.NeuralApproximation.Defs` |
| `Adversarial.LemmaS1` | `Adversarial.LocalExpansion` |
| `Adversarial.NeuralApprox` | `Adversarial.NeuralApproximation.Discriminator` |
| `Adversarial.NeuralNet` | `Adversarial.SparseNetwork` |
| `Adversarial.OuterFacts` | `Adversarial.OuterProbability` |
| `Adversarial.Specified` | `Adversarial.CorrectSpecification` |

# Upgrading to 0.2.0

This section uses the names of 0.2.0. The table above gives the names that changed in 0.3.0.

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
the current version.
