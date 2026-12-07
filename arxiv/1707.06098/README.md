# Formalization of arXiv:1707.06098v2 — *The first common fixed point theorem for commutative set-valued mappings*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Paper**: Issa Mohamadi, *The first common fixed point theorem for commutative set-valued mappings* ([arXiv:1707.06098v2](https://arxiv.org/abs/1707.06098v2), submitted 2017-07-18, revised 2018-01-03)
- **Modules**: `Papers/arxiv_1707_06098/{Defs,CommutativeLCTVS,ExpandingInterval,NonexpansiveRetract}.lean` (namespace `Papers.arxiv_1707_06098`)
- **Build**: `lake build Papers_arxiv_1707_06098`

## Source & Attribution

- **Title**: *The first common fixed point theorem for commutative set-valued mappings*
- **Author(s)**: Issa Mohamadi
- **Source**: [https://arxiv.org/abs/1707.06098v2](https://arxiv.org/abs/1707.06098v2) (`arXiv:1707.06098v2`, submitted 2017-07-18, revised 2018-01-03; `main.tex`)
- **Copyright**: Dedicated to the public domain by the author (2017–2018) via CC0 1.0.
- **Source Paper License**: [CC0 1.0 Universal (CC0 1.0) Public Domain Dedication](https://creativecommons.org/publicdomain/zero/1.0/) ([legal code](https://creativecommons.org/publicdomain/zero/1.0/legalcode))
- **Disclaimer of Warranties**: The original preprint is made available under CC0 1.0 without warranties of any kind (Section 4(b) of [CC0 1.0](https://creativecommons.org/publicdomain/zero/1.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_1707_06098/*.lean`) and accompanying `README.md` are a modified, adapted work generated autonomously by AI from the source preprint: informal definitions, theorems, corollaries, and examples were translated into Lean 4 declarations with machine-checked proofs. Nothing in this formalization implies endorsement by, or affiliation with, the original author.

## Supporting Library Modules

This formalization builds directly on `Mathlib` and the following `PaperLib` modules:

- `PaperLib.Topology.FixedPoint.FanGlicksberg`:
  upper hemicontinuity characterizations (`upperHemicontinuousOn_iff_exists_open`), equivalence between closed graphs and upper hemicontinuity (`hasClosedGraphOn_iff_upperHemicontinuousOn`), and the Fan–Glicksberg fixed-point theorem (`exists_isKakutaniFixedPtOn_of_locallyConvexSpace`, `exists_isKakutaniFixedPtOn_of_upperHemicontinuousOn`).
- `PaperLib.Topology.FixedPoint.Kakutani`:
  set-valued fixed points (`IsKakutaniFixedPtOn`) and subspace closed graphs (`HasClosedGraphOn`, `correspondenceGraphOn`).
- `PaperLib.Topology.FixedPoint.Nadler`:
  closed-bounded sets and Hausdorff metric (`Metric.IsClosedBounded`, `Metric.ClosedBoundeds`, `Metric.hausdorffDist`) and multivalued fixed points (`Function.IsMultivaluedFixedPt`).
- `PaperLib.Analysis.FixedPoint.KrasnoselskiiAveraging`:
  subset fixed-point loci (`fixedPointsOn`), subset nonexpansiveness (`IsNonexpansiveOn`), and closedness/convexity of fixed-point sets (`IsNonexpansiveOn.isClosed_fixedPointsOn`, `IsNonexpansiveOn.convex_fixedPointsOn`).

## Scope & Open Problems

Every theorem, corollary, remark, and counterexample in Sections 1 and 2 of `main.tex` (`arXiv:1707.06098v2`) is formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
- The expanding convex-map fixed-point lemma in Hausdorff locally convex spaces (cited as `[Issa]` in the proof of Theorem 2.1) is proved unconditionally from `FanGlicksberg` via the inverse correspondence (`exists_fixedPt_of_subset_image_of_isConvexSetValuedOn`).
- Open Problems 1 and 2 (`main.tex:98, 132`) are recorded strictly as `Prop` predicates (`MarkovKakutaniSetValuedProperty`, `ExpandingSubspaceCodimZeroProperty`).
- The remark citing Boyce (1969) (`main.tex:172`) on the necessity of nonexpansiveness in Theorem 2.4 is substantiated by explicit counterexamples showing failure when nonexpansiveness, value convexity, or commutativity is dropped.

## Formalization Notes

- **Theorem 2.1 (proof text, `main.tex:94`)**: In the proof, the sentence invoking Theorem 2.2 of Mohamadi (2017) writes "$T_1(x)$ is a nonempty convex compact subset of $X$" immediately before concluding that $T_1$ has a fixed point in $T_2(x)$. The intended nonempty compact convex subset is $T_2(x)$ (which satisfies those properties by hypothesis); the formalization applies `exists_fixedPt_of_subset_image_of_isConvexSetValuedOn` to $T_2(x)$, leaving the statement of Theorem 2.1 unchanged.
- **Example after Corollary 2.3 (`main.tex:127–129`)**: The prose writes $C = [0, 2]$ and abbreviates $T(0) = [1, 2]$ and $T(2) = [0, 1]$, omitting the $\times \{0\}$ factor present in the explicit piecewise formula $T(x) \subseteq \mathbb{R}^2$. In Lean, `exampleInterval2D` embeds $C$ as $[0, 2] \times \{0\} \subseteq \mathbb{R}^2$ so that $C \subseteq T(C)$ and the fixed-point condition $p \in T(p)$ live in the same ambient space $\mathbb{R}^2$.

## Module Breakdown & Paper Correspondence

All declarations below reside in `namespace Papers.arxiv_1707_06098`.

| Paper Item (`main.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sec. 1 (lines 68–81): USC, composition, commutativity, right-commutativity, convex set-valued maps, fixed points, Hausdorff nonexpansiveness, retractions | `Defs.lean` | `setComp`, `IsCommutativeOn`, `CommutesRightOn`, `IsConvexSetValuedOn`, `multivaluedFixedPtsOn`, `IsSetValuedNonexpansiveOn`, `IsRetractionOn`, `IsRetractOf`, `IsNonexpansiveRetractOf`, `clampIcc`, `isNonexpansiveRetractOf_Icc` |
| Sec. 2, Open Problem 1 & Open Problem 2 (lines 98, 132) | `Defs.lean` | `MarkovKakutaniSetValuedProperty`, `ExpandingSubspaceCodimZeroProperty` |
| Sec. 2, Thm. 2.1 & Remark (lines 91–100): common fixed point for commuting / right-commuting convex set-valued maps in LCTVS | `CommutativeLCTVS.lean` | `nonempty_multivaluedFixedPtsOn`, `exists_fixedPt_of_subset_image_of_isConvexSetValuedOn`, `exists_common_fixedPt_of_commutesRightOn`, `exists_common_fixedPt_of_isCommutativeOn`, `witness_commutesRightOn_Icc_third_const`, `witness_isCommutativeOn_pi_half_third` |
| Sec. 2, Thm. 2.2 & Cor. 2.3 (lines 101–125): expanding-interval and endpoint-intersection fixed-point theorems on $\mathbb{R}$ | `ExpandingInterval.lean` | `exists_forall_subset_Iio_or_Ioi_of_no_fixedPt`, `exists_fixedPt_of_subset_image_real`, `exists_fixedPt_Icc_of_subset_image`, `exists_fixedPt_Icc_of_endpoint_inter`, `exists_fixedPt_Icc_of_endpoint_inter'`, `exampleExpand1D` |
| Sec. 2, Example (lines 127–129): 2D counterexample on $[0, 2] \times \{0\} \subseteq \mathbb{R}^2$ | `ExpandingInterval.lean` | `exampleInterval2D`, `exampleExpandingMap`, `upperHemicontinuousOn_exampleExpandingMap`, `exampleInterval2D_subset_image`, `not_exists_fixedPt_exampleExpandingMap` |
| Sec. 2, Thm. 2.4 & Remark (lines 135–173): commuting nonexpansive family on $\mathbb{R}$ ($\le 2$ multivalued) & sharpness | `NonexpansiveRetract.lean` | `commonFixedPtsOn`, `hausdorffDist_Icc_eq`, `metricProjSet`, `isNonexpansiveOn_metricProjSet`, `two_commuting_nonexpansive_fixedPtsOn`, `fixedPointsOn_comp_clampIcc_eq`, `exists_common_fixedPt_nonexpansiveRetract`, `exists_common_fixedPt_nonexpansiveRetract_of_isClosed_nonempty`, `witness_infinite_common_fixedPt_nonexpansiveRetract`, `not_commonFixedPt_without_nonexpansive`, `not_commonFixedPt_without_convex_values`, `not_commonFixedPt_without_commutativity` |
