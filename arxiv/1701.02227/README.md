# Interpolating Between Choices for the Approximate Intermediate Value Theorem

Lean 4 formalization of Matthew Frank's interpolating bisection proof of the Approximate Intermediate Value Theorem (`arXiv:1701.02227v3`).

## Formalization Notes

**Paper**: Matthew Frank, *Interpolating Between Choices for the Approximate Intermediate Value Theorem*, `arXiv:1701.02227v3` (`InterpolatingIVT-dec2017b.tex`; published in *Logical Methods in Computer Science*, Volume 16, Issue 3, July 14, 2020, `lmcs:2638`, DOI: `10.23638/LMCS-16(3:5)2020`).

None.

## Source & Attribution

- **Title**: *Interpolating Between Choices for the Approximate Intermediate Value Theorem*
- **Author**: Matthew Frank
- **Copyright**: Copyright © 2017 Matthew Frank (retained under the Creative Commons license from the source preprint)
- **Source**: https://arxiv.org/abs/1701.02227 (`arXiv:1701.02227v3`, staged TeX source `InterpolatingIVT-dec2017b.tex`; initial arXiv submission 2017-01-04; published in *Logical Methods in Computer Science*, Volume 16, Issue 3, July 14, 2020, `lmcs:2638`, DOI: `10.23638/LMCS-16(3:5)2020`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — https://creativecommons.org/licenses/by/4.0/ (legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original paper is provided without warranties of any kind, as set forth in Section 5 (Disclaimer of Warranties and Limitation of Liability) of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_1701_02227/*.lean`) and companion documentation (`README.md`) are an AI-generated formalization adapted from the source preprint, translating its mathematical definitions, theorem statements, proofs, and worked examples into Lean 4. No endorsement by, or affiliation with, the original author is implied.

## Scope

All definitions, claims, theorems, remarks, and worked numerical examples in Sections 1–3 of `arXiv:1701.02227v3` — including **Theorem 1.1**, **Claim 2.1**, the Section 1 non-strict and classical-bisection remarks, and both Section 3 piecewise-polynomial trajectories — are formalized over Mathlib's real numbers `ℝ` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). While Frank's paper is motivated by constructive mathematics without excluded middle or countable choice (elementary-topos semantics), Mathlib's `ℝ` (including its Cauchy completion, `limUnder`, and linear-order trichotomy) uses `Classical.choice` and `Quot.sound`; accordingly, this formalization works over Mathlib's classical `ℝ` rather than modeling an internal intuitionistic or elementary-topos metatheory, while preserving the algorithmic and proof structure of Frank's argument at every step (never shortcutting through compactness, uniform continuity, or the exact Intermediate Value Theorem):

1. **Continuous interval selection without sign branching**: The sequence of intervals $[a_n, b_n]$ ($n \ge 1$), midpoints $c_n = (a_n + b_n) / 2$, and interpolation weights
   $$d_n = \max\!\left(0,\; \min\!\left(\frac{1}{2} + \frac{f(c_n)}{\varepsilon},\; 1\right)\right)$$
   is defined algebraically without case-splitting on the sign of $f(c_n)$, and each step map is proved continuous on $[a, b] \times [a, b]$ whenever $f$ is continuous on $[a, b]$.
2. **Cauchy convergence and single-point continuity**: Interval widths satisfy $b_n - a_n = (b - a) / 2^{n - 1}$ with $[a_{n+1}, b_{n+1}] \subseteq [a_n, b_n]$, giving the explicit Cauchy modulus $|c_m - c_n| \le (b - a) / 2^{m - 1}$ for $1 \le m \le n$ and convergence of $c_n$ to a limit $c \in [a, b]$. Pointwise continuity of $f$ on $[a, b]$ is invoked only at the single limit point $c$ (`ContinuousWithinAt f (Icc a b) c` in `Papers.arxiv_1701_02227.approx_intermediate_value_from_claim`), deducing **Theorem 1.1** from the finite-prefix disjunctive invariant **Claim 2.1** (`Papers.arxiv_1701_02227.interpBisection_claim`).
3. **Non-strict variant and worked examples**: Both **Theorem 1.1** ($f(a) < 0 < f(b)$) and the Section 1 non-strict remark ($f(a) \le 0 \le f(b)$) are proved to yield $x \in [a, b]$ with $|f(x)| < \varepsilon$ directly from the $\varepsilon$-interpolating sequence, and both Section 3 trajectories for $f(x) = \min\!\left(\frac{1 + 6x^2}{7},\, 8 + 9x\right)$ on $[-1, 1]$ ($\varepsilon = 1/3$ and $\varepsilon = 1/2$) are analyzed quantitatively.

## Section-to-Module Mapping

| Paper section | Module | Main Lean declarations |
|:--- |:--- |:--- |
| Section 1 (Introduction: Theorem 1.1, non-strict remark, classical bisection comparison) | `Papers/arxiv_1701_02227/Algorithm.lean` | `Papers.arxiv_1701_02227.approx_intermediate_value_strict`, `Papers.arxiv_1701_02227.approx_intermediate_value_nonStrict`, `Papers.arxiv_1701_02227.continuousOn_interpWeightOf`, `Papers.arxiv_1701_02227.continuousOn_interpStep`, `Papers.arxiv_1701_02227.interpLeft_succ_eq_convex`, `Papers.arxiv_1701_02227.interpRight_succ_eq_convex`, `Papers.arxiv_1701_02227.classicalBisectionInterval`, `Papers.arxiv_1701_02227.classicalBisectionInterval_succ_eq` |
| Section 2 (Proof of Theorem 1.1: interpolating recurrence, Cauchy modulus, Claim 2.1, Proof of Theorem 1.1 from Claim 2.1) | `Papers/arxiv_1701_02227/Algorithm.lean` | `Papers.arxiv_1701_02227.interpLeft`, `Papers.arxiv_1701_02227.interpRight`, `Papers.arxiv_1701_02227.interpMid`, `Papers.arxiv_1701_02227.interpWeight`, `Papers.arxiv_1701_02227.interpRight_sub_interpLeft`, `Papers.arxiv_1701_02227.interpInterval_subset_succ`, `Papers.arxiv_1701_02227.abs_interpMid_sub_le`, `Papers.arxiv_1701_02227.cauchySeq_interpMid`, `Papers.arxiv_1701_02227.tendsto_interpMid`, `Papers.arxiv_1701_02227.interpMid_trichotomy`, `Papers.arxiv_1701_02227.interpBisection_claim`, `Papers.arxiv_1701_02227.approx_intermediate_value_from_claim` |
| Section 3 (Comments and Examples: $\varepsilon = 1/3$ and $\varepsilon = 1/2$ trajectories on $[-1, 1]$) | `Papers/arxiv_1701_02227/Examples.lean` | `Papers.arxiv_1701_02227.frankExampleFn`, `Papers.arxiv_1701_02227.frankExampleFn_continuous`, `Papers.arxiv_1701_02227.frankExampleFn_root`, `Papers.arxiv_1701_02227.frankExample_first_midpoint`, `Papers.arxiv_1701_02227.frankExample_left_limit_bounds`, `Papers.arxiv_1701_02227.frankExample_left_limit_ne_root`, `Papers.arxiv_1701_02227.frankExample_left_abs_limit_lt`, `Papers.arxiv_1701_02227.frankExample_right_limit_eq`, `Papers.arxiv_1701_02227.frankExample_right_val_limit_gt_eps`, `Papers.arxiv_1701_02227.frankExample_right_continuity_delta`, `Papers.arxiv_1701_02227.frankExample_right_m6_bounds`, `Papers.arxiv_1701_02227.frankExample_right_claim_m6` |

## Verification Commands

```bash
lake build --no-ansi -q Papers_arxiv_1701_02227
lake exe runLinter --no-build Papers.arxiv_1701_02227.Algorithm Papers.arxiv_1701_02227.Examples
lake exe axioms --module Papers.arxiv_1701_02227.Algorithm --module Papers.arxiv_1701_02227.Examples
```
