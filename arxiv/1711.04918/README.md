# Hardy Space Decompositions of $L^p(\mathbb{R}^n)$ for $0<p<1$ with Rational Approximation (`arXiv:1711.04918v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Guan-Tie Deng, Hai-Chou Li, and Tao Qian, *"Hardy Space Decompositions of $L^p(\mathbb{R}^n)$ for $0<p<1$ with Rational Approximation"* (`arXiv:1711.04918v1`).

## Source & Attribution

- **Title**: *Hardy Space Decompositions of $L^p(\mathbb{R}^n)$ for $0<p<1$ with Rational Approximation*
- **Author(s)**: Guantie Deng, Haichou Li, Tao Qian (spelled Guan-Tie Deng, Hai-Chou Li, Tao Qian in `main.tex`)
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/1711.04918 (`arXiv:1711.04918v1`); arXiv math.CV (2017), submitted 2017-11-14 (UTC)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every compiled definition, lemma, proposition, theorem, corollary, and remark in `main.tex` is formalized unconditionally **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axiomatized pillars (`PaperLib` megatheorems). All paper-specific declarations are isolated in `namespace Papers.arxiv_1711_04918` and built directly on the shared `PaperLib.Analysis.TubeHardy.*` and `MeasureTheory.Lp` carriers.

## Module Structure

| Module | Contents |
|:--- |:--- |
| [`Defs.lean`](Papers/arxiv_1711_04918/Defs.lean) | Boundary Hardy spaces $H^p_\sigma(\mathbb{R}^n)$ and rational/smooth approximation classes |
| [`OneDRationalHardy.lean`](Papers/arxiv_1711_04918/OneDRationalHardy.lean) | 1D rational Hardy membership in $H^p(\mathbb{C}_+)$ |
| [`RationalTubeHardy.lean`](Papers/arxiv_1711_04918/RationalTubeHardy.lean) | Extended slice convexity/isometry (Lemma 3.1-2) and multi-variable rational $H^p$ membership (Lemma 3.1, Corollary 3.1) |
| [`RationalApproximation.lean`](Papers/arxiv_1711_04918/RationalApproximation.lean) | Series approximation in $\mathcal{A}$ (Lemma 3.2) and $2^n$-octant Cayley splitting (Lemma 3.3) |
| [`Decomposition.lean`](Papers/arxiv_1711_04918/Decomposition.lean) | Interior estimates (Lemmas 3.4–3.5), full $2^n$-octant Hardy decomposition (Theorem 3.1), and 1D specialization (Theorem A) |
| [`SmoothAndRationalDensity.lean`](Papers/arxiv_1711_04918/SmoothAndRationalDensity.lean) | Density of $\mathfrak{w}_N$ and $\mathfrak{R}_N$ (Theorems 4.1–4.2, C, D, Corollary 4.1) |
| [`OctantGluing.lean`](Papers/arxiv_1711_04918/OctantGluing.lean) | Phase-angle averaging and gluing into simple-real-pole rational functions |
| [`RealPoleRational.lean`](Papers/arxiv_1711_04918/RealPoleRational.lean) | Integrability, $X^p \subseteq \bigcap_\sigma H^p_\sigma(\mathbb{R}^n)$, and nonzero witnesses |
| [`NonUniqueness.lean`](Papers/arxiv_1711_04918/NonUniqueness.lean) | Full Lemma 3.1-1 ($\mathbb{C}_\pm$), reverse inclusion, Theorem 4.3, Remark 3.1 non-uniqueness, and Theorem B |

## Theorem & Definition Map

| Source item (`main.tex` lines) | Lean declaration (`Papers.arxiv_1711_04918.*`) |
|:--- |:--- |
| $H^p_\sigma(\mathbb{R}^n)$ (Sec 2, ll. 183–191) | `octantBoundaryHardy` (`Defs.lean`) |
| $\mathcal{A}$, $C_{np}$ (Sec 3, ll. 339–344, 432) | `rationalApproxClass`, `decompConstC` (`Defs.lean`) |
| $\mathfrak{w}_N$, $\mathfrak{R}_N(\alpha)$, $X^p$ (Sec 4, ll. 652–658, 718–721, 794–797) | `smoothDecayClass`, `shiftedRationalClass`, `RealPoleRationalSpec`, `realPoleRationalSet`, `intersectionClosureSpace` (`Defs.lean`) |
| Theorem A (Sec 1, ll. 89–115) | `theorem_A` (`Decomposition.lean`) |
| Theorem 3.1 (i)–(vi) (Sec 3, ll. 202–226) | `theorem_3_1`, `theorem_3_1_space_eq` (`Decomposition.lean`) |
| Remark 3.1 (Sec 3, l. 230) | `remark_3_1_nonunique` (`NonUniqueness.lean`) |
| Lemma 3.1 (Sec 3, ll. 234–242) | `lemma_3_1` (`RationalTubeHardy.lean`) |
| Lemma 3.1-1 (Sec 3, ll. 245–247) | `isTubeHardy_oneD_of_rational` (`OneDRationalHardy.lean`), `lemma_3_1_1` (`NonUniqueness.lean`) |
| Lemma 3.1-2 (Sec 3, ll. 251–254) | `lemma_3_1_2` (`RationalTubeHardy.lean`) |
| Corollary 3.1 (Sec 3, ll. 317–325) | `corollary_3_1` (`RationalTubeHardy.lean`) |
| Lemma 3.2 (Sec 3, ll. 328–345) | `lemma_3_2` (`RationalApproximation.lean`) |
| Lemma 3.3 (Sec 3, ll. 424–433) | `lemma_3_3` (`RationalApproximation.lean`) |
| Lemma 3.4 (Sec 3, ll. 551–554) | `lemma_3_4` (`Decomposition.lean`) |
| Lemma 3.5 (Sec 3, ll. 556–560) | `lemma_3_5` (`Decomposition.lean`) |
| Theorem B (Sec 4, ll. 627–631) | `theorem_B` (`NonUniqueness.lean`) |
| Theorem C (Sec 4, ll. 638–643) | `theorem_C` (`SmoothAndRationalDensity.lean`) |
| Theorem D (Sec 4, ll. 645–648) | `theorem_D` (`SmoothAndRationalDensity.lean`) |
| Theorem 4.1 (Sec 4, ll. 651–659) | `theorem_4_1` (`SmoothAndRationalDensity.lean`) |
| Theorem 4.2 (Sec 4, ll. 724–727) | `theorem_4_2` (`SmoothAndRationalDensity.lean`) |
| Corollary 4.1 (Sec 4, ll. 729–732) | `corollary_4_1` (`SmoothAndRationalDensity.lean`) |
| Theorem 4.3 (Sec 4, ll. 794–800) | `intersectionClosureSpace_subset_inter_octantBoundaryHardy` (`RealPoleRational.lean`), `inter_octantBoundaryHardy_subset_intersectionClosureSpace`, `theorem_4_3` (`NonUniqueness.lean`) |

## Build & Verification

```bash
lake build --no-ansi -q Papers_arxiv_1711_04918
```
