# Formalization of `arXiv:1709.03700v4`

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source inspected: `lmc-zhao-xu_version_3.tex` (`arXiv:1709.03700v4`,
Dongsheng Zhao and Luoshan Xu, *Uniqueness of directed complete posets based on Scott closed set
lattices*, Logical Methods in Computer Science 14(2:10), 2018).

1. **Remark 2.2(2) (`lmc-zhao-xu_version_3.tex:164-165`, `arXiv:1709.03700v4`)**:
   - **Literal statement**: *"If $X$ and $Y$ are both sober spaces and the closed set lattices $C(X)$ and $C(Y)$ are homomorphic, then the sobrification of $X$ and that of $Y$ are homeomorphic. Hence $X$ and $Y$ are homeomorphic."*
   - **Note**: "homomorphic" is a typographical slip for "isomorphic" (Remark 2.2(3) at line 167 writes "isomorphic"). A bounded lattice homomorphism $C(X) \to C(Y)$ between sober spaces does not imply a homeomorphism $X \simeq_t Y$.
   - **Formal counterexample**: `Papers.arxiv_1709_03700.remark_2_2_2_homomorphic_counterexample` (`Papers/arxiv_1709_03700/Preliminaries.lean`), taking discrete `Fin 1` and discrete `Fin 2` (both finite Hausdorff, hence `T_0` and sober), equipped with the bounded lattice homomorphism sending `⊥ ↦ ⊥` and `⊤ ↦ ⊤`.
   - **Formalized statement**: `Papers.arxiv_1709_03700.homeomorph_of_closedsOrderIso_of_sober` (`Papers/arxiv_1709_03700/Preliminaries.lean`), requiring an order isomorphism `Closeds X ≃o Closeds Y`. All downstream results use this repaired isomorphism statement.

2. **Corollary 3.14 (`lmc-zhao-xu_version_3.tex:434-436`) and Lemma 3.15(2) (`lmc-zhao-xu_version_3.tex:443-444`, `arXiv:1709.03700v4`)**:
   - **Literal statements**: Under Definition 3.12 (`lmc-zhao-xu_version_3.tex:414-420`), $x \prec y$ quantifies over *nonempty* Scott-closed subsets $S \subseteq L$, and $\kappa(L) = \{x \in L : x \prec x\}$. Corollary 3.14 asserts $\kappa(C_\sigma(P)) \subseteq \mathrm{Irr}_\sigma(P)$ for every dcpo $P$, and Lemma 3.15(2) asserts that when $P$ satisfies property $M$, $A \in \kappa(C_\sigma(P))$ iff $A = \downarrow x$ for some $x \in P$.
   - **Note**: Since every nonempty Scott-closed (in particular lower) subset $S \subseteq C_\sigma(P)$ contains the bottom element $\bot = \emptyset$, one has $\emptyset \prec \emptyset$, so $\emptyset \in \kappa(C_\sigma(P))$ for every dcpo $P$. Because $\mathrm{Irr}_\sigma(P)$ contains only *nonempty* irreducible Scott-closed sets (`lmc-zhao-xu_version_3.tex:138, 262`) and no principal lower set $\downarrow x$ is empty, both literal statements fail at $A = \emptyset$.
   - **Formal counterexamples**: `Papers.arxiv_1709_03700.corollary_cCompact_irreducible_counterexample` and `Papers.arxiv_1709_03700.lemmaC_2_empty_counterexample` (`Papers/arxiv_1709_03700/PropertyM.lean`), witnessed by `⊥ : Closeds (WithScott PUnit)`.
   - **Amended statements**: Restricting to nonempty Scott-closed subsets `A : Closeds (WithScott P)` yields the sharp amended statements `Papers.arxiv_1709_03700.corollary_cCompact_nonempty_isIrreducible` and `Papers.arxiv_1709_03700.lemmaC_2_cCompact_iff_principal` (`Papers/arxiv_1709_03700/PropertyM.lean`). The downstream Theorem 3.16 (`lmc-zhao-xu_version_3.tex:448-450`, `Papers.arxiv_1709_03700.theorem_3_15_isCσUnique_of_propertyM_downLinear`) holds as literally stated using these nonempty characterizations.

3. **Fact A.3 (`lmc-zhao-xu_version_3.tex:549-565`, `arXiv:1709.03700v4`)**:
   - **Literal statement**: *"A topological space is both sober and $T_D$ iff every irreducible closed set in the space is strongly irreducible."*
   - **Note**: The displayed statement omits the $T_0$ separation hypothesis on $X$, although the source proof explicitly invokes $X$ being $T_0$ at `lmc-zhao-xu_version_3.tex:563` (*"which is not possible because $X$ is $T_0$"*). Without `T0Space X`, the backward implication fails on `Bool` equipped with the indiscrete topology (`⊤ : TopologicalSpace Bool`): its only closed sets are `∅` and `Set.univ`, so the unique lattice-irreducible closed set `⊤` is vacuously strongly irreducible, yet the space is neither `T_0` nor `T_D` (since `closure {true} \ {true} = {false}` is not closed).
   - **Formalized statement**: `Papers.arxiv_1709_03700.appendix_fact_2_sober_and_tD_iff` (`Papers/arxiv_1709_03700/Appendix.lean`), explicitly adding `[T0Space X]` to match the source proof. Downstream Fact A.4 (`lmc-zhao-xu_version_3.tex:568-571`, `Papers.arxiv_1709_03700.appendix_fact_3_unique_iff_sober_and_tD`) holds for arbitrary topological spaces `X` without requiring `[T0Space X]` as an extra hypothesis.

## Source & Attribution

- **Title**: *Uniqueness of directed complete posets based on Scott closed set lattices*
- **Author(s)**: Dongsheng Zhao, Luoshan Xu
- **Copyright**: Copyright © 2017 Dongsheng Zhao, Luoshan Xu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1709.03700 (`arXiv:1709.03700v4`); DOI: https://doi.org/10.23638/LMCS-14(2:10)2018; Logical Methods in Computer Science, Volume 14, Issue 2 (May 16, 2018) lmcs:1530
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion README.md are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete Lean 4 formalization of Dongsheng Zhao and Luoshan Xu,
*Uniqueness of directed complete posets based on Scott closed set lattices* (`arXiv:1709.03700v4`,
compiled source `lmc-zhao-xu_version_3.tex`).

Every definition, remark, lemma, theorem, corollary, example, and appendix fact in the compiled
paper is formalized in `namespace Papers.arxiv_1709_03700` on canonical `Mathlib` and
`PaperLib` carriers (`Order.IsDirectedComplete`, `Topology.WithScott`,
`TopologicalSpace.Closeds`, `TopologicalSpace.Opens`, `TopologicalSpace.IrreducibleCloseds`,
`QuasiSober`, `T0Space`, `TopologicalSpace.IsDSpace`, `Order.IsQuasicontinuous`,
`TopologicalSpace.IsLocallyFinitaryCompact`, `Order.Beneath`). All proofs—including the cited
domain-theory results (Proposition III-3.7 and Theorem VII-3.9 of Gierz et al., Lemma 3.15 of
He–Xu, and Corollary A.1 / Facts A.2–A.4 of Drake–Thron and Thornton)—are proved completely under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Three minor source clarifications (the "homomorphic" slip in Remark 2.2(2), the empty closed
set `⊥ = ∅` edge case in Corollary 3.14 and Lemma 3.15(2), and the implicit `T_0` hypothesis
used in the proof of Fact A.3) are recorded with counterexamples and adjusted formulations in
`## Formalization Notes`.

## Module Map

| Module | Paper Coverage | Key Declarations |
| --- | --- | --- |
| `Papers/arxiv_1709_03700/Defs.lean` | Core definitions (Sections 1–3, Appendix) | `IsCσUnique`, `HullKernelIrr`, `IsSobrification`, `IsScottSobrifiable`, `IsBoundedSober`, `IsDownLinear`, `SatisfiesDLSup`, `IsQuasicontinuousElement`, `IsBeneath`, `IsCCompact`, `HasPropertyM`, `IsTDSpace`, `IsLatticeIrreducible`, `IsStronglyIrreducible`, `IsCLattice`, `IsRepresentationBase` |
| `Papers/arxiv_1709_03700/Preliminaries.lean` | Remarks 2.1–2.4, Lemma 2.5, Lemma 3.1, Theorem 3.2, Remark 3.7 | `isDirectedComplete_irreducibleCloseds`, `isSobrification_hullKernelIrr`, `remark_2_2_2_homomorphic_counterexample`, `homeomorph_of_closedsOrderIso_of_sober`, `isScottSobrifiable_iff_forall_scottClosed`, `lemma_2_5_sup_directed_points`, `lemma_3_1_scottSobrifiable_iff_sober`, `theorem_3_2_sober_boundedSober_iso`, `closedsWithScottSubtypeOrderIso` |
| `Papers/arxiv_1709_03700/DownLinear.lean` | Lemma 3.4, Theorem 3.5, Example 3.6, Remark 4.1(1) | `lemma_3_4_1_of_isDownLinear`, `lemma_3_4_2_of_isLUB_downLinear`, `theorem_3_5_isCσUnique_of_satisfiesDLSup`, `JohnstoneDcpo`, `johnstone_isCσUnique`, `johnstone_not_quasiSober`, `johnstone_not_hasPropertyM`, `isCσUnique_withTop`, `exists_isCσUnique_not_isBoundedSober` |
| `Papers/arxiv_1709_03700/Quasicontinuous.lean` | Prop. III-3.7, Thm. VII-3.9, Lemma 3.8, Theorem 3.9, Corollary 3.10 | `quasiSober_withScott_of_isQuasicontinuous`, `isQuasicontinuous_iff_isHypercontinuous_opens_withScott`, `lemma_3_8_isCσUnique_of_isQuasicontinuous`, `theorem_3_9_isCσUnique_of_quasicontinuousElements`, `corollary_3_10_isCσUnique_of_boundedSober_downLinear` |
| `Papers/arxiv_1709_03700/KouExample.lean` | Example 3.11, Property `M` remark | `KouDcpo`, `kou_isDirectedComplete`, `kou_not_quasiSober`, `kou_isBoundedSober`, `kou_isCσUnique`, `kou_not_hasPropertyM` |
| `Papers/arxiv_1709_03700/PropertyM.lean` | Def. 3.12 API, Remark 3.13, Corollary 3.14, Lemma 3.15, Theorem 3.16 | `remark_cCompact_joinIrreducible`, `corollary_cCompact_irreducible_counterexample`, `corollary_cCompact_nonempty_isIrreducible`, `lemmaC_1_principal_isCCompact`, `lemmaC_2_empty_counterexample`, `lemmaC_2_cCompact_iff_principal`, `theorem_3_15_isCσUnique_of_propertyM_downLinear` |
| `Papers/arxiv_1709_03700/Appendix.lean` | Appendix Corollary A.1 and Facts A.2–A.4 | `appendix_cor_unique_representationBase_iff`, `appendix_fact_1_t0_unique_iff`, `appendix_fact_2_sober_and_tD_iff`, `appendix_fact_3_unique_iff_sober_and_tD` |
