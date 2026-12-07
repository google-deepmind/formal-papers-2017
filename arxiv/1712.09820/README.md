# Some new results on functions in $C(X)$ having their support on ideals of closed sets (`arXiv:1712.09820v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Sagarmoy Bag, Sudip Kumar Acharyya, Pritam Rooj, and Goutam Bhunia, *Some new results on functions in $C(X)$ having their support on ideals of closed sets* (`arXiv:1712.09820v1`).

## Formalization Notes

Source: Sagarmoy Bag, Sudip Kumar Acharyya, Pritam Rooj, and Goutam Bhunia, *Some new results on functions in $C(X)$ having their support on ideals of closed sets*, `arXiv:1712.09820v1` (`main.tex`).

### 1. Converse Implications in Product Theorems for Locally and Almost Locally Pseudocompact Spaces

- **Compiled locations**: `main.tex`, Theorem 3.6 (lines 174–176) and the unlabelled Theorem 3.7 immediately following it (lines 178–180).
- **Compiled statements**:
  - Theorem 3.6: *"The product space $X \equiv \prod_{\alpha \in \Lambda} X_\alpha$ is locally pseudocompact if and only if each $X_\alpha$ is locally pseudocompact and for all but finitely many $\alpha$'s, $X_\alpha$'s are pseudocompact."*
  - Unlabelled Theorem 3.7: *"The product space $X \equiv \prod_{\alpha \in \Lambda} X_\alpha$ is almost locally pseudocompact if and only if each $X_\alpha$ is almost locally pseudocompact and for all but finitely many $\alpha$'s, $X_\alpha$'s are pseudocompact."*
- **Note**:
  While the forward implications ($\Rightarrow$) hold under the paper's standing assumptions of nonempty completely regular Hausdorff spaces, the reverse implications ($\Leftarrow$) are false under standard Lean axioms. On line 171, the paper derives both equivalences from Theorems 3.2 and 3.3 with $\mathcal{P}_\alpha = \mathcal{B}(X_\alpha)$, the ideal of closed bounded subsets of $X_\alpha$, which tacitly assumes $\prod_{\alpha \in \Lambda} \mathcal{B}(X_\alpha) = \mathcal{B}(\prod_{\alpha \in \Lambda} X_\alpha)$. However, by the Novák–Terasaka theorem (J. Novák, *Czech. Math. J.* 3 (1953), 385–395; H. Terasaka, *Osaka Math. J.* 4 (1952), 11–15), there exist two countably compact (and hence pseudocompact) Tychonoff spaces $M$ and $N$ whose product $M \times N$ is not pseudocompact. Taking $X = \prod_{k \in \mathbb{N}} X_k$ with $X_{2k} = M$ and $X_{2k+1} = N$, every factor $X_k$ is Tychonoff, countably compact, pseudocompact, locally pseudocompact, and almost locally pseudocompact, whereas $X$ is neither locally pseudocompact nor almost locally pseudocompact.
- **Formalized counterexamples and adjusted formulations**:
  - **Counterexamples (under standard Lean axioms)**: `Papers.arxiv_1712_09820.exists_novakTerasaka_pair` and `Papers.arxiv_1712_09820.exists_t35_countablyCompact_not_isPseudocompact_pi` (`NovakTerasaka.lean`), together with `Papers.arxiv_1712_09820.exists_t35_countablyCompact_not_isLocallyPseudocompact_pi` and `Papers.arxiv_1712_09820.exists_t35_countablyCompact_not_isAlmostLocallyPseudocompact_pi` (`ProductLocalP.lean`).
  - **Forward implications**: `Papers.arxiv_1712_09820.isLocallyPseudocompact_and_cofinite_isPseudocompact_of_pi` and `Papers.arxiv_1712_09820.isAlmostLocallyPseudocompact_and_cofinite_isPseudocompact_of_pi` (`ProductLocalP.lean`).
  - **Amended full equivalences**:
    1. Under the closed-bounded product ideal identity $\prod_{\alpha \in \Lambda} \mathcal{B}(X_\alpha) = \mathcal{B}(\prod_{\alpha \in \Lambda} X_\alpha)$: `Papers.arxiv_1712_09820.isLocallyPseudocompact_pi_iff_of_closedSetIdealPi_bounded_eq` and `Papers.arxiv_1712_09820.isAlmostLocallyPseudocompact_pi_iff_of_closedSetIdealPi_bounded_eq` (`ProductLocalP.lean`).
    2. When all but finitely many factors are compact and at most one factor fails to be compact: `Papers.arxiv_1712_09820.isLocallyPseudocompact_pi_iff_of_subsingleton_not_compactSpace` and `Papers.arxiv_1712_09820.isAlmostLocallyPseudocompact_pi_iff_of_subsingleton_not_compactSpace` (`ProductLocalP.lean`).

### 2. Minor Typographical Notes

- **Theorem 2.1 (`main.tex:96`)**: Prints *"For a ring $A(X) \in \Omega(X)$"* where the preceding sentence specifies *"amongst members of $\Sigma(X)$"* (the family of intermediate rings between $C^*(X)$ and $C(X)$). Formalized with `ContinuousMap.IsIntermediateRing A` in `Papers.arxiv_1712_09820.deAcharyya_tfae` (`CTypePseudocompact.lean`).
- **Unlabelled Theorem 4.10(1) (`main.tex:304`)**: Prints *"every closed pseudocompact subset of $S$ has finite interior"* where $S$ is a typographical slip for the ambient space $X$ (matching part (2) on line 305). Formalized with closed pseudocompact subsets of $X$ in `Papers.arxiv_1712_09820.supportPseudocompactIdeal_eq_socle_iff` (`SocleCharacterization.lean`).

## Source & Attribution

- **Title**: *Some new results on functions in $C(X)$ having their support on ideals of closed sets*
- **Author(s)**: Sagarmoy Bag, Sudip Kumar Acharyya, Pritam Rooj, Goutam Bhunia
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/1712.09820 (`arXiv:1712.09820v1`); arXiv math.GN (2017)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification

All definitions, intermediate constructions, theorems, corollaries, remarks, and separating examples across Sections 1–5 of `main.tex` (`arXiv:1712.09820v1`) are formalized inside `namespace Papers.arxiv_1712_09820` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

In Section 3, the forward implications of Theorem 3.6 and the unlabelled Theorem 3.7 hold unconditionally, whereas their reverse implications fail under standard Lean axioms for Tychonoff spaces because a product of two countably compact (hence pseudocompact) Tychonoff spaces need not be pseudocompact (Novák–Terasaka). Both the counterexamples under standard Lean axioms and sharp repaired equivalences are formalized and documented in `## Formalization Notes`.

## Module Map

- [`Papers/arxiv_1712_09820/Defs.lean`](Papers/arxiv_1712_09820/Defs.lean): Core paper definitions and basic API (`ringFromPoints`, `upsilonSet`, `upsilonIdeal`, `intermediateRingEquiv`, `closedSetIdealPi`, `IsAlmostLocallyIn`, `IsAlmostLocallyPseudocompact`, `supportPseudocompactIdeal`, `vanishingPseudocompactSubring`, `vanishingPseudocompactIdeal`, `boundedAddVanishingSubring`, `vanishingIdealInBoundedAdd`, `IsFreeIdeal`, `IsPseudoDiscrete`, `closedSetIdealOfIdeal`).
- [`Papers/arxiv_1712_09820/CTypePseudocompact.lean`](Papers/arxiv_1712_09820/CTypePseudocompact.lean): Section 2 characterization of pseudocompact spaces via realcompact spaces $\upsilon_{C_{\mathcal{P}}} X$ between $X$ and $\beta X$ (Theorems 2.1–2.3 and Remark 2.4).
- [`Papers/arxiv_1712_09820/NovakTerasaka.lean`](Papers/arxiv_1712_09820/NovakTerasaka.lean): Construction under standard Lean axioms of a Novák–Terasaka pair of Tychonoff countably compact spaces whose product fails to be pseudocompact.
- [`Papers/arxiv_1712_09820/ProductLocalP.lean`](Papers/arxiv_1712_09820/ProductLocalP.lean): Section 3 product theorems for locally-$\mathcal{P}$ and almost locally-$\mathcal{P}$ spaces (Theorems 3.1–3.5), forward results, counterexamples under standard Lean axioms, and adjusted formulations for locally and almost locally pseudocompact products (Theorems 3.6–3.7), and separating examples (Examples 3.8–3.9).
- [`Papers/arxiv_1712_09820/FreenessEssentiality.lean`](Papers/arxiv_1712_09820/FreenessEssentiality.lean): Section 4a characterizations of freeness and essentiality of $C_{\mathcal{P}}(X)$ and $C^{\mathcal{P}}_\infty(X)$ (Theorems 4.1, 4.4–4.6, Remarks 4.2–4.3).
- [`Papers/arxiv_1712_09820/SocleCharacterization.lean`](Papers/arxiv_1712_09820/SocleCharacterization.lean): Section 4b characterizations of when $C_{\mathcal{P}}(X)$ or $C^{\mathcal{P}}_\infty(X)$ equals the socle of $C(X, \mathbb{R})$ (Theorems 4.7–4.10 and Example 4.11).
- [`Papers/arxiv_1712_09820/ZZeroIdeals.lean`](Papers/arxiv_1712_09820/ZZeroIdeals.lean): Section 5 identification of support ideals $C_{\mathcal{P}}(X)$ with $z^\circ$-ideals of $C(X, \mathbb{R})$ and extension of zero-divisor ideals to proper $z^\circ$-ideals (Theorems 5.1–5.2 and Corollary 5.3).

## Statement-to-Declaration Index

| Source Statement (`main.tex`) | Lean Declaration (`Papers.arxiv_1712_09820.*`) | Module |
|:--- |:--- |:--- |
| Theorem 2.1 | `deAcharyya_tfae` | `CTypePseudocompact.lean` |
| Theorem 2.2 | `dominguezGomezMulero_isCType` | `CTypePseudocompact.lean` |
| Theorem 2.3 | `forall_isRealcompactSpace_eq_upsilonSupport_iff_isPseudocompact` | `CTypePseudocompact.lean` |
| Remark 2.4 | `forall_isCType_eq_boundedAddIdeal_iff_isPseudocompact` | `CTypePseudocompact.lean` |
| Theorem 3.1 | `mem_closedSetIdealPi_iff` | `ProductLocalP.lean` |
| Theorem 3.2 | `isLocallyIn_closedSetIdealPi_iff` | `ProductLocalP.lean` |
| Theorem 3.3 | `isAlmostLocallyIn_closedSetIdealPi_iff` | `ProductLocalP.lean` |
| Theorem 3.4 | `isBoundedSubset_closure_compl_zeroSet_iff_isPseudocompact` | `ProductLocalP.lean` |
| Theorem 3.5 | `isLocallyPseudocompact_iff_isLocallyIn_bounded`, `isAlmostLocallyPseudocompact_iff_isAlmostLocallyIn_bounded` | `ProductLocalP.lean` |
| Theorem 3.6 | `isLocallyPseudocompact_and_cofinite_isPseudocompact_of_pi` (forward), `exists_t35_countablyCompact_not_isLocallyPseudocompact_pi` (counterexample to converse under standard Lean axioms), `isLocallyPseudocompact_pi_iff_of_closedSetIdealPi_bounded_eq`, `isLocallyPseudocompact_pi_iff_of_subsingleton_not_compactSpace` (repairs) | `ProductLocalP.lean` |
| Unlabelled Theorem 3.7 | `isAlmostLocallyPseudocompact_and_cofinite_isPseudocompact_of_pi` (forward), `exists_t35_countablyCompact_not_isAlmostLocallyPseudocompact_pi` (counterexample to converse under standard Lean axioms), `isAlmostLocallyPseudocompact_pi_iff_of_closedSetIdealPi_bounded_eq`, `isAlmostLocallyPseudocompact_pi_iff_of_subsingleton_not_compactSpace` (repairs) | `ProductLocalP.lean` |
| Example 3.8 | `isAlmostLocallyIn_compact_onePointLindelof`, `not_isLocallyIn_compact_onePointLindelof`, `isAlmostLocallyIn_compact_onePointLindelof_real`, `not_isLocallyIn_compact_onePointLindelof_real` | `ProductLocalP.lean` |
| Example 3.9 | `OnePointAlephOne`, `isAlmostLocallyIn_onePointAlephOne`, `not_isLocallyIn_onePointAlephOne`, `isAlmostLocallyIn_onePointAlephOne_alephTwo`, `not_isLocallyIn_onePointAlephOne_alephTwo` | `ProductLocalP.lean` |
| Theorem 4.1 | `isLocallyIn_tfae_isFreeIdeal` | `FreenessEssentiality.lean` |
| Remark 4.2 | `vanishingCompactIdeal`, `locallyCompactSpace_tfae_isFreeIdeal` | `FreenessEssentiality.lean` |
| Remark 4.3 | `isLocallyPseudocompact_tfae_isFreeIdeal` | `FreenessEssentiality.lean` |
| Theorem 4.4 & Corollary | `isEssential_iff_isNowhereDense_iInter_zeroSet`, `isEssential_of_isFreeIdeal` | `FreenessEssentiality.lean` |
| Theorem 4.5 | `isAlmostLocallyIn_tfae_isEssential` | `FreenessEssentiality.lean` |
| Unlabelled Theorem 4.6 | `isAlmostLocallyPseudocompact_tfae_isEssential` | `FreenessEssentiality.lean` |
| Socle & Karamzadeh–Rostami bridge | `socle_eq_sInf_isEssential`, `socle_continuousMap_eq_sInf_isEssential`, `mem_socle_continuousMap_iff_finite_cozero` | `SocleCharacterization.lean` |
| Theorem 4.7 | `supportIdeal_compact_eq_socle_iff`, `vanishingSubring_compact_eq_socle_iff` | `SocleCharacterization.lean` |
| Theorem 4.8 | `supportIdeal_eq_socle_iff_isPseudoDiscrete`, `vanishingSubring_eq_socle_iff_isPseudoDiscrete` | `SocleCharacterization.lean` |
| Theorem 4.9 | `forall_isPseudocompact_finite_interior_iff_isBoundedSubset` | `SocleCharacterization.lean` |
| Unlabelled Theorem 4.10 | `supportPseudocompactIdeal_eq_socle_iff`, `vanishingPseudocompactSubring_eq_socle_iff` | `SocleCharacterization.lean` |
| Example 4.11 | `sumRealUnitMissingPointIdeal`, `exists_ne_socle_of_missing_isolated_singleton` | `SocleCharacterization.lean` |
| Theorem 5.1 | `mem_minimalPrimeInter_continuousMap_iff` | `ZZeroIdeals.lean` |
| Theorem 5.2 | `isZZeroIdeal_iff_exists_supportIdeal`, `isZZeroIdeal_iff_exists_supportIdeal_of_ne_top` | `ZZeroIdeals.lean` |
| Corollary 5.3 | `exists_isZZeroIdeal_ne_top_le_of_subset_zeroDivisors` | `ZZeroIdeals.lean` |
