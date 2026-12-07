# Formalization of *Building your path to escape from home* (`arXiv:1709.10506v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of the mathematical definitions, lemmas,
propositions, theorems, corollaries, and proofs of **Building your path to escape from home** by
Daniel R. Figueiredo, Giulio Iacobelli, Roberto I. Oliveira, Bruce Reed, and Rodrigo Ribeiro
([`arXiv:1709.10506v2`](https://arxiv.org/abs/1709.10506v2), submitted 2017-09-29).

All Lean declarations reside in `namespace Papers.arxiv_1709_10506` across the 27 Lean modules
listed in the Module Guide below.

## Source & Attribution

- **Title**: *Building your path to escape from home*
- **Author(s)**: Daniel R. Figueiredo, Giulio Iacobelli, Roberto I. Oliveira, Bruce Reed, Rodrigo Ribeiro
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/1709.10506v2 (`arXiv:1709.10506v2`, submitted 2017-09-29); arXiv math.PR (2017)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Compiled TeX coverage**: Covers all compiled sections (`§1`–`§7`) and appendices (`§A`–`§B`)
  of `ms.tex`:
  - BGRW model definition on labeled locally finite trees (`BGRWState`, `bgrwKernel`,
    `bgrwStateLaw`) and finite-ball localization (`§2`);
  - Polylogarithmic stretch distance estimates for all `M > 0` (`§3` and `§A`);
  - Backbone transformation, loop-process hitting-time coupling, and stretched-exponential
    return lower bounds (`§4`);
  - Biased random walk coupling, positive drift / transience, return-time tails, and summed
    degree tails (`§5`);
  - Benjamini–Schramm local topology on `RootedTreeClass` (`𝒯_*`), quotient BGRW chain
    (`treeBGRWKernel`, `treeBGRWLaw`), quantitative `p`-escapability, hard-tree counterexample,
    semi-infinite ray renewal coupling and forgetfulness, empirical concentration, empirical-average
    convergence for bounded local functions, and asymptotic linear speed `0 < bgrwSpeed p ≤ p`
    (`§6` and `§1` Theorem 1.1);
  - Local weak convergence criteria on Polish spaces (`§B`), tightness, Cesàro and almost-sure
    empirical weak convergence to the unique `p`-escapable stationary measure `limitTreeMeasure p`,
    bounded-Lipschitz preservation, one-ended infinite-tree support, DFS cylinder positivity for
    `0 < p < 1`, and exponential root-degree tails (`§7` and `§1` Theorems 1.2–1.3).
- **Non-theorem content outside formal scope**: The Monte Carlo simulation figures
  (`simulations.tex`) and the five open research problems posed in Section 8 (`ms.tex:195–218`) are
  not theorem claims to prove, except for the remarked upper bound `c(p) ≤ p` in Problem 2, which
  is formalized as `bgrwSpeed_le_p`.

## Formalization Notes

During formalization of `arXiv:1709.10506v2`, four compiled statements were found to require minor
precision adjustments under the paper's standing hypotheses. Each is paired with a compiling
genuine-carrier counterexample to the unamended wording and a sharp repaired formulation proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Theorem 6.1 (`finiteinfinite.tex:87`): boundedness on `ψ`**:
   - *Source wording*: *"For each parameter $0 < p \le 1$ and each bounded integer $r \ge 1$ and all $r$-local function $\psi : \mathcal{T}_* \to \mathbb{R}$, ..."* attaches *"bounded"* to $r$ rather than $\psi$ (cf. Lemma 6.1 at `finiteinfinite.tex:98` and Lemma 6.2 at `finiteinfinite.tex:101`, which both assume $\psi$ is bounded).
   - *Counterexample witness (`ErrataWitnesses.lean`)*: `limitTreeMeasure_real_rootDeg_eq_pos`, `exists_rLocal_unbounded_diverges`, and `not_thm_rfuncthm_without_boundedness` construct an explicit nonnegative `1`-local function `ψ` whose empirical averages diverge almost surely under both `limitTreeMeasure p` and `pathBGRWState 0`.
   - *Repaired statement (`LocalFunctionsAndSpeed.lean`)*: `ae_empiricalMeasure_tendsto_of_isPEscapable` and `ae_empiricalMeasure_tendsto_of_isPEscapable_local` include the explicit boundedness hypothesis `∀ x, |ψ x| ≤ B`.
2. **Example 6.1 (`finiteinfinite.tex:148`): `ℓ = 1` when `g(0) = 1`**:
   - *Source wording*: Assumes only $g(h) > 0$ with $\sum_{h} 1/g(h) < \infty$ and claims $\mathbb{P}(\tau_\ell = +\infty) > 0$ for every $\ell \in \mathbb{N} \setminus \{0\}$. Since the root has no parent, its degree is $g(0)$; when $g(0) = 1$ (e.g. $g(h) = 2^h$), $[T_{\mathrm{hard}}, x_{\mathrm{hard}}]_1 = [Q_1, 1]$ holds already at $t = 0$, so $\tau_1 = 0$ identically.
   - *Counterexample witness (`TreeProjection.lean`, `ErrataWitnesses.lean`)*: `exists_hardBGRWState_tauPath_one_eq_top_real_zero` / `errata_hard_tree_tauPath_one_zero` witness `g h = 2 ^ h` with `ℙ(τ_1 = ⊤) = 0`.
   - *Repaired statements (`TreeProjection.lean`)*: `not_isPEscapable_hardBGRWState` establishes non-`p`-escapability for all $g(h) > 0$ with $\sum 1/g(h) < \infty$ (via `ℓ = H + 1` where `g h ≥ 3` for `h ≥ H`), and `treeBGRWLaw_real_tauPath_eq_top_pos_hardBGRWState` proves `ℙ(τ_ℓ = ⊤) > 0` for all `ℓ ≥ 1` under `∀ h, 2 ≤ g h`.
3. **Lemma 6.4(b) (`finiteinfinite.tex:253`): truncation index `τ_{2r} ∧ (n + 1)`**:
   - *Source wording*: Writes $\mathbb{E}_{\mu,p}[\tau_{2r} \wedge n]/(n + 1)$ in the statement, whereas $\widehat{P}_n \psi = \frac{1}{n+1}\sum_{t=0}^n \psi([T_t, X_t])$ averages $n + 1$ terms (`t = 0, ..., n`), so on $\{\tau_{2r} > n\}$ all $n + 1$ terms contribute (matching `finiteinfinite.tex:275` and `297`, which use $\tau_{2r} \wedge (n + 1)$).
   - *Counterexample witness (`RayCouplingCore.lean`, `ErrataWitnesses.lean`)*: `samelimit_unrepaired_rhs_lt_lhs_star3` / `errata_samelimit_unrepaired_star3` evaluate at `n = 1, r = 2` on the 4-vertex star `star3BGRWState` (`(K_{1,3}, 0)`), where the left-hand side is `2` while `π(2, 1) = 0` and the unrepaired bound is at most `1 < 2`.
   - *Repaired statement (`RayCouplingCore.lean`)*: `abs_integral_empiricalMeasure_sub_ray_le` proves the sharp bound using `tauPathMin (2 * r) (n + 1)`.
4. **Theorem 7.2 (`localweak.tex:75–76`) & Theorem 1.3 (`intro.tex:43–44`): height `h` and `0 < p < 1`**:
   - *Source wording*: `localweak.tex:75–76` writes *"of diameter $\le h$"* while its proof (`localweak.tex:127`) uses *"has height $h$"*; both Theorem 1.3 and Theorem 7.2 state $0 < p \le 1$ for full cylinder positivity, whereas DFS backtracking (`localweak.tex:131`, *"adding leaves as needed"*) uses $1 - p > 0$. Since $P_p$ is supported on infinite trees, every $h$-ball has exact height $h$; at $p = 1$, every step attaches a leaf of degree $1$ at distance $\le 2$ from the next walker position, precluding `[Q_6, 3]` at radius $3$.
   - *Counterexample witnesses (`CylinderSupport.lean`, `ErrataWitnesses.lean`)*: `errata_limitTreeMeasure_diameter_le_two_zero` witnesses `pathTreeClass 1` (diameter `1 ≤ 2`, height `1`) having `limitTreeMeasure p`-mass `0` on `{x | treeBall 2 x = pathTreeClass 1}` for all `0 < p ≤ 1`; `errata_limitTreeMeasure_p_eq_one_midPath6Class_zero` witnesses `midPath6Class` (`[Q_6, 3]`, exact height `3`) having `limitTreeMeasure 1`-mass `0` on `{x | treeBall 3 x = midPath6Class}`.
   - *Repaired statements (`LimitMeasureSupport.lean`, `CylinderSupport.lean`)*: `limitTreeMeasure_real_treeBall_pos_of_lt_one`, `limitTreeMeasure_real_treeBall_eq_pos_of_treeHeight_eq`, and `exists_limitTreeMeasure_oneEnded_lt_one` establish cylinder positivity under `0 < p < 1` and `treeHeight S₀ = h` (while one-endedness and exponential root-degree tails hold for all `0 < p ≤ 1`).

## Module Guide

| Module | Source Section(s) | Main Declarations |
| :--- | :--- | :--- |
| [`Model.lean`](Papers/arxiv_1709_10506/Model.lean) | `§2` (`model.tex`), `§3.1` | `BGRWState`, `bgrwKernel`, `bgrwLaw`, `bgrwStateLaw`, `bgrwFiltration`, Markov and strong Markov properties |
| [`ModelLocalization.lean`](Papers/arxiv_1709_10506/ModelLocalization.lean) | `§2` (`model.tex`) | `BGRWState.ofFiniteTree`, `pathBGRWState`, `rayBGRWState`, `truncateToFiniteBall`, `bgrwStateLaw_eq_of_closedBall_pointedIso` |
| [`AppendixStochDom.lean`](Papers/arxiv_1709_10506/AppendixStochDom.lean) | `§3`, `§A` (Lemma 3.2) | `HasConsecutiveOnes`, `measureReal_hasConsecutiveOnes_ge`, `measureReal_hasConsecutiveOnes_ge_of_filtration` |
| [`StretchDistanceBase.lean`](Papers/arxiv_1709_10506/StretchDistanceBase.lean) | `§3.1–§3.2` (Definition 3.1, Proposition 3.1, Claim 3.1) | `IsAdmissible`, `IsUniformAdmissible`, `isUniformAdmissible_one_half`, `exists_distNat_eq_add_one_ge_pow` |
| [`StretchDistance.lean`](Papers/arxiv_1709_10506/StretchDistance.lean) | `§3.3` (Proposition 3.2, Observation 3.1, Lemma 3.1) | `obs_consecutive_distNat_ge`, `isUniformAdmissible_add_one_half`, `exists_stretch_distance_uniform`, `claim_growby1` |
| [`LoopProcess.lean`](Papers/arxiv_1709_10506/LoopProcess.lean) | `§4.1` (`loopprocess.tex:1–49`) | `PreBackbone`, `LoopState`, `loopKernel`, `loopLaw`, `etaLoopZero`, `loopJumpTime`, `loopEmbeddedWalk` |
| [`LoopProcessBounds.lean`](Papers/arxiv_1709_10506/LoopProcessBounds.lean) | `§4.1` (Claim 4.1, Lemma 4.1, Corollary 4.1) | `exists_loopLaw_visit_degree_mul_ge_uniform`, `exists_loopLaw_etaLoopZero_le_exp_le_uniform`, `exists_loopLaw_etaLoopZero_le_exp_sqrt_le` |
| [`BackboneCoupling.lean`](Papers/arxiv_1709_10506/BackboneCoupling.lean) | `§4.2` (Proposition 4.14, Corollary 4.2) | `etaHit`, `backboneTransform`, `exists_bgrw_loop_coupling`, `exists_bgrwStateLaw_etaHit_le_exp_sqrt_le` |
| [`PositiveDrift.lean`](Papers/arxiv_1709_10506/PositiveDrift.lean) | `§5.1` (Claim 5.1, Lemma 5.1, Proposition 5.12) | `driftStopTime`, `exists_driftSuccProb_gt_uniform`, `exists_coupled_biased_srw_uniform`, `exists_liminf_distNat_div_ge`, `ae_tendsto_distNat_atTop` |
| [`DegreeTails.lean`](Papers/arxiv_1709_10506/DegreeTails.lean) | `§5.2`, `§6.4` (Lemma 5.2, Lemma 5.3) | `visitCount`, `exists_visitCount_tail_and_return_le_uniform`, `exists_sum_degAtPos_ge_le_uniform`, `isPEscapable_of_isFiniteBGRW` |
| [`RootedTrees.lean`](Papers/arxiv_1709_10506/RootedTrees.lean) | `§6.1`, `§7` (`finiteinfinite.tex`, `localweak.tex`) | `RootedTreeClass`, `paperLocalDist`, `treeBall`, `IsRLocal`, `IsLocalFunction`, `rootDeg`, `maxBallDeg`, `oneEndedShell` |
| [`AppendixLocalWeak.lean`](Papers/arxiv_1709_10506/AppendixLocalWeak.lean) | `§B.1` (Proposition B.1, Proposition B.2) | `isTightMeasureSet_of_doubleIndex`, `exists_universal_countable_boundedLipschitz`, `exists_countable_boundedLipschitz_convergence_criterion` |
| [`RootedTreeDynamics.lean`](Papers/arxiv_1709_10506/RootedTreeDynamics.lean) | `§6.1`, `§7`, `§B.2` (Proposition 7.1, Definition 6.1) | `treeBGRWKernel`, `treeBGRWLaw`, `empiricalMeasure`, `cesaroMeasure`, `tauPath`, `IsPEscapable`, `exists_countable_bounded_local_convergence_criterion` |
| [`TreeProjection.lean`](Papers/arxiv_1709_10506/TreeProjection.lean) | `§6.1`, `§6.4`, `§7` (Example 6.1, Lemma 7.1) | `BGRWState.toTreeClass`, `bgrwKernel_map_toTreeClass`, `hardBGRWState`, `not_isPEscapable_hardBGRWState`, `isTightMeasureSet_cesaroMeasure` |
| [`QuantitativeEscapability.lean`](Papers/arxiv_1709_10506/QuantitativeEscapability.lean) | `§6.4` (Lemma 6.3) | `etaDeg`, `tauPathMin`, `integral_tauPathMin_le`, `isPEscapable_of_sum_rootDeg_le`, `treeBGRWLaw_real_forall_integral_tauPathMin_le_ge` |
| [`RayCouplingGraft.lean`](Papers/arxiv_1709_10506/RayCouplingGraft.lean) | `§6.5` (`finiteinfinite.tex:234–293`) | `rayHitTime`, `rayHitProb`, `GoodRayState`, `graftState` |
| [`RayCouplingCore.lean`](Papers/arxiv_1709_10506/RayCouplingCore.lean) | `§6.5` (Lemma 6.4) | `exists_ray_coupling_of_le_hit`, `abs_integral_empiricalMeasure_sub_ray_le`, `star3BGRWState`, `samelimit_unrepaired_rhs_lt_lhs_star3` |
| [`RayForgetfulness.lean`](Papers/arxiv_1709_10506/RayForgetfulness.lean) | `§6.2`, `§6.5` (Lemma 6.1, Lemma 6.4(a)) | `rayHitProb_le_exp_uniform`, `exists_ray_coupling_eps`, `ae_empiricalMeasure_tendsto_of_escapable` |
| [`SpeedMartingale.lean`](Papers/arxiv_1709_10506/SpeedMartingale.lean) | `§6.3` (`finiteinfinite.tex:110–141`) | `speedLocalFn`, `IsValidBGRWStep`, `ae_tendsto_distNat_div_of_empirical_tendsto`, `speed_le_p_of_tendsto_pathZero` |
| [`EmpiricalConcentration.lean`](Papers/arxiv_1709_10506/EmpiricalConcentration.lean) | `§6.6` (Lemma 6.5) | `meErrBound`, `exists_empiricalMeasure_concentration_uniform` |
| [`EmpiricalLimit.lean`](Papers/arxiv_1709_10506/EmpiricalLimit.lean) | `§6.2`, `§6.6` (Corollary 6.1, Lemma 6.2) | `ae_cauchySeq_empiricalMeasure_of_isFiniteBGRW`, `limitLocalAvg`, `ae_empiricalMeasure_tendsto_limitLocalAvg_of_isFiniteBGRW` |
| [`LocalFunctionsAndSpeed.lean`](Papers/arxiv_1709_10506/LocalFunctionsAndSpeed.lean) | `§1.1`, `§6.1`–`§6.3` (Theorem 6.1, Theorem 6.2, Theorem 1.1) | `ae_empiricalMeasure_tendsto_of_isPEscapable`, `bgrwSpeed`, `bgrwSpeed_pos_and_le`, `ae_tendsto_distNat_div_bgrwSpeed_ofFiniteTree` |
| [`EmpiricalConvergence.lean`](Papers/arxiv_1709_10506/EmpiricalConvergence.lean) | `§1.1`, `§7.1` (Theorem 7.1, Fact 7.1, Theorem 1.2) | `limitTreeMeasure`, `tendsto_cesaroMeasure_limitTreeMeasure`, `ae_tendsto_empiricalMeasure_limitTreeMeasure`, `fact_treeBGRWKernel_bounded_lipschitz`, `invariant_limitTreeMeasure`, `exists_limitTreeMeasure_localWeak` |
| [`ShellTrajectory.lean`](Papers/arxiv_1709_10506/ShellTrajectory.lean) | `§7.2` (`localweak.tex:136–154`) | `tipPathAnc`, `mem_oneEndedShell_zero_iff`, `mem_oneEndedShell_of_path_no_backtrack` |
| [`CylinderSupport.lean`](Papers/arxiv_1709_10506/CylinderSupport.lean) | `§7.2` (`localweak.tex:75–76`, `124–135`) | `invariant_isInfiniteTree_ae`, `invariant_treeBall_pos_of_lt_one`, `errata_diameter_le_two_treeBall_zero`, `errata_p_eq_one_midPath6Class_zero` |
| [`LimitMeasureSupport.lean`](Papers/arxiv_1709_10506/LimitMeasureSupport.lean) | `§1.1`, `§7.2` (Theorem 7.2, Theorem 1.3) | `ae_isInfiniteTree_limitTreeMeasure`, `limitTreeMeasure_real_treeBall_pos_of_lt_one`, `exists_limitTreeMeasure_rootDeg_ge_le`, `ae_isOneEndedTree_limitTreeMeasure`, `exists_limitTreeMeasure_oneEnded_lt_one` |
| [`ErrataWitnesses.lean`](Papers/arxiv_1709_10506/ErrataWitnesses.lean) | `§6`–`§7`, `§1` counterexample witnesses | `limitTreeMeasure_real_rootDeg_eq_pos`, `exists_rLocal_unbounded_diverges`, `not_thm_rfuncthm_without_boundedness`, `errata_hard_tree_tauPath_one_zero`, `errata_samelimit_unrepaired_star3`, `errata_limitTreeMeasure_diameter_le_two_zero`, `errata_limitTreeMeasure_p_eq_one_midPath6Class_zero` |
