# On the Glitch Phenomenon (`arXiv:1704.01154v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of Leslie Lamport and Richard Palais, *On the Glitch Phenomenon*, using canonical `Mathlib` continuous-map and compact-open carriers (`ContinuousMap`, `ContinuousMap.compactOpen`, `IsPathConnected`, `JoinedIn`, `MetricSpace.ofDistTopology`).

## Formalization Notes

### Amended Statement Discrepancy

1. **Sign and endpoint discrepancies in the explicit path $\pi : [0, 1] \to \mathcal{U}_\infty$ (`main.tex`, lines 408–414, `arXiv:1704.01154v1`)**:
   - Line 408 describes a path $\pi$ with $\pi(0) = p_1$ and $\pi(1) = p_1$, whereas lines 405–407 pose connecting $p_1$ to $-p_1$.
   - The third piecewise branch (line 413) writes $p_{1/(2s-1)}$ for $1/2 \le s \le 1$, which evaluates to $+p_1$ at $s = 1$ (leaving $-p_1$ unreached) and overlaps the $s = 1/2$ branch (`0`).
   - In Lean (`Papers.arxiv_1704_01154.literalThirdBranch_ne_neg_shift_one` in `Papers/arxiv_1704_01154/PulseSpace.lean`), we verify that for every `PulseShape` `p`, `p.shift (1 / (2 * 1 - 1)) ≠ -p.shift 1`, and construct the repaired continuous path `repairedPulsePath p : Path (p.shift 1) (-p.shift 1)` using `-p.shift (1 / (2 * s - 1))` on the strict half-interval `1 / 2 < s`.

### Minor Typographical Notes in Compiled Source

1. Line 373 writes $f_n(t) = e^{x-n}$ (formalized as `t ↦ Real.exp (t - n)` in `expShiftSeq`).
2. Line 398 writes "$U$ is a pathwise connected subset of $T$" where $T$ is the codomain space of $F : U \to T$ (formalized with `U : Set X` and `F : U → Y` in `isPathConnected_image_of_continuous`).
3. Line 438 writes $\pi(0) = (p_{r_1}, p_{s_1})$ for the terminal endpoint $\pi(1) = (p_{r_1}, p_{s_1})$ (formalized in `linearInputPath` with `γ 0 = p.inputPair r₀ s₀` and `γ 1 = p.inputPair r₁ s₁`).

## Source & Attribution

- **Title**: *On the Glitch Phenomenon*
- **Author(s)**: Leslie Lamport, Richard Palais
- **Copyright**: Copyright © 2017 Leslie Lamport, Richard Palais (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1704.01154 (`arXiv:1704.01154v1`); arXiv cs.IT (2017)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized definitions, examples, intermediate lemmas, and main theorems are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

The qualitative remarks in the concluding paragraphs of `arXiv:1704.01154v1` (lines 443–464) regarding deriving continuity of $\Delta$ from finite-dimensional ODE/DDE theorems in external texts, open infinite-dimensional PDE questions, and physical applicability are non-formal prose commentary outside the formalized topological claims.

## Module Map

| Module | Contents |
|:--- |:--- |
| [`Papers.arxiv_1704_01154.CompactOpenMetric`](Papers/arxiv_1704_01154/CompactOpenMetric.lean) | `intervalSupDist` ($d^r$), compact-open convergence equivalence, Fréchet metric `frechetDist` ($d^*$), `frechetMetricSpace`, and tent / shifted-exponential sequence examples (`tentSeq`, `expShiftSeq`) |
| [`Papers.arxiv_1704_01154.PulseSpace`](Papers/arxiv_1704_01154/PulseSpace.lean) | `PulseShape` waveforms, concrete `standardPulse` witness, shift continuity and `s → +∞` limit to `0`, non-path-connectedness of `decidedPulseSet` ($\mathcal{U}_r$) for $0 < r < \infty$, `repairedPulsePath` and path-connectedness of `allPulseSet` ($\mathcal{U}_\infty$), and approximate pulse spaces `approxDecidedPulseSet` and `approxAllPulseSet` |
| [`Papers.arxiv_1704_01154.GlitchPrinciple`](Papers/arxiv_1704_01154/GlitchPrinciple.lean) | Continuous image of path-connected sets and abstract Principle of the Glitch (`principle_of_the_glitch`, `principle_of_the_glitch_on`, `principle_of_the_glitch_of_separated_outcomes`) |
| [`Papers.arxiv_1704_01154.ArbiterDevice`](Papers/arxiv_1704_01154/ArbiterDevice.lean) | Two-wire arbiter input space `arbiterInputSet`, path-connectedness, `arbiter_glitch_arbitrarily_long`, `arbiter_zero_output_exists`, and concrete joint-satisfiability witness `concreteArbiter` |
