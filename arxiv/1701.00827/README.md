# Walks on chains (`arXiv:1701.00827v4`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization (with standard axioms `propext`, `Classical.choice`, `Quot.sound`) of Alexander Gil and Anton Petrunin's article *Walks on chains* (`arXiv:1701.00827v4`, *Kvant*, 2017, no. 3, 10–16).

## Source & Attribution

- **Title**: *Walks on chains*
- **Author(s)**: Alexander Gil, Anton Petrunin
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/1701.00827 (`arXiv:1701.00827v4`); Kvant, 2017, no. 3, 10--16
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all seven sections and all mathematical problems, calculations, and diagrams in the compiled manuscript (`cheburator.tex`, compiled lines 32–542 ending at `\end{document}`, together with companion figures `pics/stol.eps`, `pics/gorod.eps`, `pics/dlinnyj-stol.eps`, and `pics/bar.eps`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), without external axioms or unproven hypotheses.

All paper-specific definitions, lemmas, theorems, and local instances live inside `namespace Papers.arxiv_1701_00827` on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (finite probability mass functions, homogeneous Markov transition kernels, hitting-time and exit-before-set expectations, finite simple graphs, and permutation actions). Informal historical and motivational commentary (frequentist empirical limits in Section 1, Robert Brown's microscopic observations in Section 6, and PageRank or algorithmic music applications in Section 7) appears in prose without formal mathematical statements in the source and is left as prose context.

## Module Overview

| Module | Source Section(s) | Summary of Formalized Content |
|:--- |:--- |:--- |
| [`FiniteChainHelpers.lean`](Papers/arxiv_1701_00827/FiniteChainHelpers.lean) | Sec. 1 (*Probability and Expectation*) & Markov chain foundations | Fair six-sided die expectation `7 / 2`; St. Petersburg lottery divergence (`n / 2 → +∞` in `ℝ` and `+∞` in `ℝ≥0∞`); pre-hitting visit expectation `meanVisitsBefore`; finite-state harmonic Dirichlet and Poisson hitting-time uniqueness |
| [`ShortTableAndCity.lean`](Papers/arxiv_1701_00827/ShortTableAndCity.lean) | Sec. 2 (*Cheburator on a Short Table*), Sec. 7 (*Well, What Were We Talking About?*), `pics/stol(1)`, `pics/gorod(1)` | 4-state absorbing Markov chain `cheburatorKernel 3`; mirror symmetry; short-table exit probabilities `1 / 3` and `2 / 3`; geometric `(1 / 2) ^ n` survival decay to `0`; expected step count `2`; agreement with `integerWalk (1 / 2)`; city graph dog-vs-owner `1 / 3` step (`20` second) expected arrival advantage independent of the rest of the connected graph; explicit 7-vertex connected witness |
| [`DirectCountingAndRenewal.lean`](Papers/arxiv_1701_00827/DirectCountingAndRenewal.lean) | Sec. 3 (*Solutions by Direct Counting*) | Exact timed exit probabilities `hitBeforeAtProb`; geometric and arithmetico-geometric series evaluations (`1 / 3`, `2 / 3`, `2`); agreement with `hitBeforeProb` and `meanSetHittingTime`; resetting chain `cheburatorResetKernel` for any reset policy `resetPos : Bool → Fin 2` with i.i.d. `Bernoulli(1 / 2)` falls, geometric `(1 / 2) ^ (n + 1)` first-fall distribution, and mean `2` inter-fall time |
| [`LongTableAndDrunkard.lean`](Papers/arxiv_1701_00827/LongTableAndDrunkard.lean) | Sec. 4 (*Cheburator on a Long Table*), Sec. 6 (*Brownian Motion*), `pics/dlinnyj-stol(1)`, `pics/bar(1)` | Discrete harmonic segment solution `i / (i + j)` and `j / (i + j)`; quadratic recurrence solution `i * j` for expected steps; even-table midpoint `n ^ 2` steps and Brownian step-length recovery `δ = L / √(E[H])`; undirected and direction-aware drunkard chains with exact path-law lumping, `N ^ 2 - k ^ 2` expected blocks, `N - k` expected bar returns, and the `N = 10` specialization (`100` blocks, `9` bar returns) |
| [`BacteriaTestTube.lean`](Papers/arxiv_1701_00827/BacteriaTestTube.lean) | Sec. 5 (*Bacteria in a Test Tube*) | First proof via green-count Moran chain `moranCountKernel` (`k / N`, giving `3 / 10` green and `7 / 10` yellow for `10` bacteria); second proof via ancestral labeling coalescent chain `moranAncestryKernel`, almost-sure fixation from `N`-minute block geometric decay, and `Equiv.Perm (Fin N)` symmetry (`1 / N` per ancestor, `green.card / N` overall); exact kernel and path-law lumping between both models |
| [`../arxiv-1701.00827.lean`](Papers/arxiv_1701_00827/) | Umbrella module | Re-exports all five modules under `Papers.arxiv_1701_00827` |

## Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_1701_00827'
lake exe axioms --module 'Papers.arxiv_1701_00827'
```
