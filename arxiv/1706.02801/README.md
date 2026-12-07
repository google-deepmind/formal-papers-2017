# Semipullbacks of Labelled Markov Processes (`arXiv:1706.02801v4`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of Jan Pachl and Pedro Sánchez Terraf,
*"Semipullbacks of labelled Markov processes"* (`arXiv:1706.02801v4`), proved in Lean with standard
axioms (`propext`, `Classical.choice`, `Quot.sound`) without external axiom extensions.

## Source & Attribution

- **Title**: *Semipullbacks of labelled Markov processes*
- **Author(s)**: Jan Pachl, Pedro Sánchez Terraf
- **Copyright**: Copyright © 2017 Jan Pachl, Pedro Sánchez Terraf (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1706.02801v4 (`arXiv:1706.02801v4`); DOI: https://doi.org/10.23638/LMCS-17(2:3)2021; Logical Methods in Computer Science, Volume 17, Issue 2 (April 14, 2021) lmcs:5886
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every definition, lemma, theorem, corollary, and counterexample in Sections 1–6 of
`arXiv:1706.02801v4` is formalized under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) inside `namespace Papers.arxiv_1706_02801`:

- **Foundations & Categorical Equivalence Relations (`Defs.lean`)**:
  Categorical semipullbacks (`IsSemipullback`, `HasSemipullback`, `HasSemipullbacks`), spans and
  cospans (`HasSpan`, `HasCospan`), Radon (sub)probability kernels (`IsSubprobabilityKernel`,
  `IsRadonKernel`, `IsRadonProbabilityKernel`, `IsRadonSubprobabilityKernel`), surjective
  measure-preserving kernel morphisms (`IsKernelMorphism`, Definition 2.1), measurable cospan
  pullbacks (`cospanPullbackSet`, `cospanPullbackFst`, `cospanPullbackSnd`, Figure 1 and Equation
  (2.1)), labelled Markov processes (`LMP`, `LMPObj`), zigzag morphisms (`IsZigzagMorphism`,
  `ZigzagHom`, Definition 1.1), bisimilarity (`AreBisimilar`), behavioral equivalence
  (`AreBehaviorallyEquivalent`), pushout proof that bisimilarity implies behavioral equivalence
  (`AreBisimilar.areBehaviorallyEquivalent`), and transitivity of behavioral equivalence
  (`AreBehaviorallyEquivalent.trans`).
- **Finitely Additive Contents & Measurable Hahn–Banach Extension (`FinitelyAdditive.lean`)**:
  Positive cones in subspaces of $\ell_\infty(S)$ (`nonnegCone`), simple $\mathfrak{A}$-measurable
  functions $\mathsf{L}(\mathfrak{A})$ (`simpleSubmodule`) and their countable dimension bound
  (`rank_simpleSubmodule_le_aleph0`), finitely additive integration (`finitelyAdditiveIntegral`),
  Lemma 3.3 on common finitely additive probability extensions under disjoint sum bounds
  (`exists_addContent_extension_of_disjoint_add_le_one`,
  `exists_ennrealAddContent_extension_of_disjoint_add_le_one`), and Lemma 3.4 on measurable positive
  Hahn–Banach extension (`exists_measurable_positive_linearMap_extension`).
- **Analytic Images, Product Set Algebras & Radon Permanence (`RadonPreliminaries.lean`)**:
  Product set algebras $\mathcal{B}_1 \otimes \mathcal{B}_2$ (`prodSetAlgebra`), Lemma 3.1 on
  analyticity and universal measurability of Borel images of compact metrizable spaces in separable
  metric spaces (`analyticSet_range_of_compact_metrizable`,
  `universallyMeasurableSet_range_of_compact_metrizable`), Lemma 3.2 on inner Borel approximations of
  images under Radon measure-preserving maps (`exists_measurableSet_subset_image_measure_ge`), and
  Lemma 3.5 on countably additive extensions of product contents with a Radon Hausdorff marginal
  (`exists_measure_extension_prodSetAlgebra`), together with Radon permanence on separable metric
  products, Borel subspaces, and universally measurable subsets of Polish spaces.
- **Main Kernel Semipullback Construction (`MainTheorem.lean`)**:
  Lemma 4.1 and Equation (4.1) on the off-diagonal rectangle representation, Borel measurability,
  and full-measure concentration of the set pullback $S_3$ (`compl_cospanPullbackSet_eq_biUnion`,
  `measurableSet_cospanPullbackSet`, `measure_cospanPullbackSet_eq_one`), the probability-kernel
  semipullback construction (`exists_radonProbabilityKernel_semipullback`,
  `hasSemipullbacks_radonProbSepMetricKernelObj`), and Theorem 2.2 for Radon subprobability kernels
  into separable metric spaces via one-point metric completion
  (`exists_radonSubprobabilityKernel_semipullback`,
  `exists_cospanPullback_semipullback_radonSubprobSepMetricKernelObj`,
  `hasSemipullbacks_radonSubprobSepMetricKernelObj`).
- **Bisimulation of Labelled Markov Processes (`Bisimulation.lean`)**:
  Theorem 5.1 for labelled Markov processes with Radon transition measures over separable metric
  spaces (`exists_radonSepMetricLMP_semipullback`, `hasSemipullbacks_radonSepMetricLMPObj`),
  Definition 5.2 and Theorem 5.3 for separable universally measurable state spaces
  (`IsSeparableUniversallyMeasurableSpace`, `exists_sepUnivMeasLMP_semipullback`,
  `hasSemipullbacks_sepUnivMeasLMPObj`), Corollary 5.4 for coanalytic measurable spaces
  (`IsCoanalyticMetricSpace`, `IsCoanalyticMeasurableSpace`, `hasSemipullbacks_coanalyticLMPObj`,
  `areBisimilar_of_hasCospan_coanalyticLMPObj`), Edalat's analytic corollary
  (`IsAnalyticMeasurableSpace`, `hasSemipullbacks_analyticLMPObj`), and diffuse continuous-state
  non-vacuity witnesses on $[0, 1]$ (`exists_diffuse_unitInterval_lmp_semipullback`).
- **Sub-Borel Counterexample (`Counterexample.lean`)**:
  Example 6.1 on $([0, 1], \Sigma)$ (countable-cocountable $\sigma$-algebra with $\{0, 1\}$ measure
  $\mu_0$) and $\Sigma_V = \sigma(\Sigma \cup \{[0, 1/2]\})$ with extensions $\mu_r$ ($r \in (0, 1)$),
  exhibiting a cospan $\mathbf{S}_1 \to \mathbf{S}_0 \leftarrow \mathbf{S}_2$ of identity zigzag
  morphisms admitting no semipullback whenever $r_1 \neq r_2$
  (`not_exists_semipullback_counterexampleLMP`, `not_hasSemipullback_counterexampleIdZigzagHom`,
  `not_hasSemipullbacks_lmpObj`).

## Section-to-Module Mapping

| Paper Section | Module |
|:--- |:--- |
| Section 1: Introduction (LMPs, Definition 1.1, bisimilarity, behavioral equivalence) | `Papers/arxiv_1706_02801/Defs.lean` |
| Section 2: Probability kernels (Definition 2.1, Theorem 2.2 statement, Figure 1, Equation (2.1)) | `Papers/arxiv_1706_02801/Defs.lean`, `Papers/arxiv_1706_02801/MainTheorem.lean` |
| Section 3: Preliminaries (Lemmas 3.1, 3.2, 3.3, 3.4, 3.5) | `Papers/arxiv_1706_02801/FinitelyAdditive.lean`, `Papers/arxiv_1706_02801/RadonPreliminaries.lean` |
| Section 4: Proof of the main theorem (Lemma 4.1, Equation (4.1), probability & subprobability semipullbacks) | `Papers/arxiv_1706_02801/MainTheorem.lean` |
| Section 5: Application to bisimulation (Theorem 5.1, Definition 5.2, Theorem 5.3, Corollary 5.4, Edalat's corollary) | `Papers/arxiv_1706_02801/Bisimulation.lean` |
| Section 6: Counterexamples (Example 6.1) | `Papers/arxiv_1706_02801/Counterexample.lean` |
