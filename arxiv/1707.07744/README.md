# Quantitative Unique Continuation for the Heat Equation with Coulomb Potentials (`arXiv:1707.07744v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Can Zhang, *Quantitative unique continuation for the heat equation with Coulomb potentials* (`arXiv:1707.07744v1`, `main.tex`), inside `namespace Papers.arxiv_1707_07744`, verified **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms.

## Source & Attribution

- **Title**: *Quantitative unique continuation for the heat equation with Coulomb potentials*
- **Author(s)**: Can Zhang
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/1707.07744 (`arXiv:1707.07744v1`); arXiv math.AP (2017)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

- All theorems are proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on canonical `EuclideanSpace ℝ (Fin n)` (`3 ≤ n`), `TauCeti.W1p0`, `Lp`, and `TauCeti.PDE.IsBoundedCkHolderDomain` carriers.
- In `Defs.lean` and downstream modules, `IsCoulombHeatSolutionOn` / `IsCoulombHeatSolution` models weak $C([0, T]; L^2(\Omega)) \cap L^2(0, T; W_0^{1,2}(\Omega))$ solutions of $\partial_t u - \Delta u - (k / \lVert x \rVert) u = 0$ on any bounded open $\Omega \subset \mathbb{R}^n$ ($n \ge 3$); since the critical Hardy inequality holds on $W_0^{1,2}(\Omega)$ unconditionally, `0 ∈ Ω` is not required for the energy, frequency, and unique continuation estimates (and concrete non-vacuity witnesses such as `exists_global_c2_witness` are realized on balls containing the origin).
- In Lemma 1 (`main.tex:265-287`), the paper states pointwise time derivatives $\frac{d}{dt} \log H_\lambda(t)$ and $\frac{d}{dt} N_\lambda(t)$ for inhomogeneous solutions $\partial_t u - \Delta u = f$ with $f \in L^2(\Omega \times (0, T))$. The formalization establishes both the exact pointwise differential identity and monotonicity inequality (including the sharper forcing factor $1 / (2 H_\lambda(t))$ used in the proof) on $C^1((0, T]; W_0^{1,2}(\Omega))$ trajectories (`FrequencyEnergy.lean`, `FrequencySmooth.lean`), and the exact integrated identities and Grönwall-weighted frequency bounds on every closed subinterval $[a, b] \subseteq (0, T]$ for arbitrary $L^2$ weak solutions via smooth finite-eigenmode Galerkin approximation (`FrequencyMonotonicity.lean`, `FrequencyGalerkin.lean`), preserving full strength for all downstream estimates.
- In Lemma 5 (`backwardenergyestimate`, `BackwardEstimate.lean`), the statement includes the benign positivity guard `0 < ∫ x in (Ω : Set _) ∩ ball x₀ R, (u T x) ^ 2` so that the localized energy denominator inside `Real.log` in Eq. `(3.2)` (`main.tex:734`) avoids Lean's `div_zero` and `Real.log_zero` totalizations (on connected bounded convex or $C^2$ domains, unique continuation ensures this localized energy is strictly positive whenever `u 0 ≠ 0`, and `exists_backwardenergyestimate_witness` inhabits it on `ball 0 1 ⊂ ℝ³`).
- Theorem 2 (`global`) models a bounded $C^2$-smooth domain in $\mathbb{R}^n$ (`3 ≤ n`) as a connected bounded $C^{2,0}$ domain (`TauCeti.PDE.IsBoundedCkHolderDomain 2 0 (Ω : Set _)` and `IsConnected (Ω : Set _)`), matching the connected path-chaining argument of Section 3.2.
- The star-shaped boundary covering theorem of Apraiz–Escauriaza–Wang–Zhang (`AEWZ` Theorem 8, cited in Section 3) is proved from scratch inside `exists_finite_starConvex_boundary_cover` (`SmoothDomain.lean`) using `BoundaryGraphChart` regularity.
- Section 4 contains qualitative remarks and open questions (control-theoretic applications, time/space-dependent potentials, and inverse-square potentials) and no numbered theorem statements.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_1707_07744/Defs.lean` | Hardy constant `hardyMuStar`, Coulomb potential `coulombPotentialOp`, solution predicates `IsCoulombHeatSolutionOn`/`IsCoulombHeatSolution`, backward caloric kernel `backwardCaloricAt`, frequency functionals, and `exists_nontrivial_coulombHeatSolution_ball3` |
| `Papers/arxiv_1707_07744/FrequencyEnergy.lean` | Continuity of weighted functionals and Lemma 1(i) logarithmic derivative identity on `C¹` trajectories |
| `Papers/arxiv_1707_07744/ParabolicHardy.lean` | Gaussian integration by parts Eq. `(2.11)`, parabolic Hardy inequalities (Lemmas 2–3, Eq. `(2.9)` and Eq. `(2.12)`), Remark 1 Lipschitz validity, and ball-complement estimate Eq. `(2.16)` |
| `Papers/arxiv_1707_07744/FrequencyGalerkin.lean` | Galerkin eigenmode approximation helpers for weak inhomogeneous heat solutions |
| `Papers/arxiv_1707_07744/FrequencySmooth.lean` | `C¹` frequency monotonicity (Lemma 1(ii)) on star-shaped and convex domains and endpoint-free Gronwall comparison |
| `Papers/arxiv_1707_07744/FrequencyMonotonicity.lean` | Weak-solution integrated Lemma 1 for `IsInhomogeneousHeatSolution` |
| `Papers/arxiv_1707_07744/ConvexDomain.lean` | Lemma 4 (`peiweightestimate`, Eq. `(2.15)`), Theorem 1 (`g_t_explicit`, `g_t`, `g_t_global`, Eq. `(1.3)`), and Remark 2 interior-ball UCP & super-exponential decay UCP |
| `Papers/arxiv_1707_07744/BackwardEstimate.lean` | Localized Gaussian differential inequality Eq. `(3.3)` and Lemma 5 (`backwardenergyestimate`, Eqs. `(3.1)`–`(3.2)`) + non-vacuity witness |
| `Papers/arxiv_1707_07744/BoundaryCutoffs.lean` | Annulus cutoff construction, forcing continuity, and localized forcing bounds Eqs. `(3.15)` and `(3.16)` |
| `Papers/arxiv_1707_07744/BoundaryInterpolation.lean` | Grönwall frequency integration (Eqs. `(3.17)`–`(3.19)`) and Lemma 6 (`interpolation_upto_boundary`, `interpolation_upto_boundary_global`, Eq. `(3.13)`) + witness |
| `Papers/arxiv_1707_07744/InteriorBallChain.lean` | Exponent/cover algebra, interior ball-chain propagation, and compact interior interpolation Eq. `(3.21)` |
| `Papers/arxiv_1707_07744/SmoothDomain.lean` | `C²` star-shaped boundary covering (`exists_finite_starConvex_boundary_cover`), Theorem 2 (`global`, `global_of_isCoulombHeatSolution`, Eq. `(1.4)`), Eq. `(1.2)` (`quantitative_ucp_eq_6172`), Remark 2 doubling & infinite-order vanishing UCP, and `exists_global_c2_witness` |

## Paper-to-Lean Correspondence

| Paper Result (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_1707_07744.*`) |
|:--- |:--- |
| Eq. `(1.1)` (`main.tex:105`) | `IsCoulombHeatSolutionOn`, `IsCoulombHeatSolution`, `exists_isCoulombHeatSolution`, `eqOn_of_isCoulombHeatSolutionOn` |
| Eq. `(1.2)` (`main.tex:134`) | `quantitative_ucp_eq_6172`, `eq_zero_of_isCoulombHeatSolutionOn_integral_eq_zero_of_c2`, `eq_zero_of_isCoulombHeatSolutionOn_ae_zero_of_c2` |
| Theorem 1, Eq. `(1.3)` (`main.tex:163`) | `g_t_explicit`, `g_t`, `g_t_global` |
| Theorem 2, Eq. `(1.4)` (`main.tex:185`) | `boundary_neighborhood_interpolation`, `global`, `global_of_isCoulombHeatSolution`, `exists_global_c2_witness` |
| Lemma 1 (`main.tex:265`) | `weightedFrequency_eq_neg_half_deriv_log`, `deriv_weightedFrequency_le_half`, `deriv_weightedFrequency_le`, `half_log_weightedEnergy_div_eq_integral_of_isInhomogeneousHeatSolution`, `mul_weightedFrequency_sub_le_half_of_isInhomogeneousHeatSolution`, `mul_weightedFrequency_sub_le_of_isInhomogeneousHeatSolution` |
| Lemma 2, Eq. `(2.9)` (`main.tex:401`) | `parabolic_hardy_ineq`, `parabolic_hardy_ineq_backwardCaloricAt` |
| Lemma 3, Eq. `(2.12)` (`main.tex:445`) | `parabolic_improved_hardy_ineq`, `exists_parabolic_improved_hardy_ineq`, `parabolic_improved_hardy_ineq_backwardCaloricAt` |
| Remark 1 (`main.tex:487`) & Eq. `(2.16)` (`main.tex:529`) | `remark1_lipschitz_domain_validity`, `gaussian_ball_complement_le`, `gaussian_ball_complement_le_weightedFrequency` |
| Lemma 4, Eq. `(2.15)` (`main.tex:500`) | `peiweightestimate`, `exists_peiweightestimate` |
| Remark 2 (`main.tex:699`, `main.tex:117-122`) | `doubling_ball_of_isCoulombHeatSolutionOn`, `eq_zero_of_isCoulombHeatSolutionOn_vanishes_of_infinite_order`, `eq_zero_of_isCoulombHeatSolutionOn_integral_ball_eq_zero`, `eq_zero_of_isCoulombHeatSolutionOn_superexp_decay` |
| Lemma 5, Eqs. `(3.1)`–`(3.3)` (`main.tex:724`) | `localizedGaussianEnergy_continuousOn_and_deriv_le`, `backwardenergyestimate`, `exists_backwardenergyestimate_witness` |
| Lemma 6, Eq. `(3.13)` (`main.tex:976`) | `interpolation_upto_boundary`, `interpolation_upto_boundary_global`, `exists_interpolation_upto_boundary_witness` |
| `AEWZ` Theorem 8 covering (`main.tex:1225`) | `exists_finite_starConvex_boundary_cover` |
| Theorem 2 interior estimate Eq. `(3.21)` (`main.tex:1185`) | `interior_ball_chain_interpolation`, `compact_interior_interpolation` |

## Verification

Run scoped verification on a clean repository state:

```bash
lake build --no-ansi -q Papers
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_1707_07744
lake exe axioms --root Papers
```
