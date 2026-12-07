# On completely regular and Clifford ordered semigroups (`arXiv:1701.01282v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Anjan Kumar Bhuniya and Kalyan Hansda, *On completely regular and Clifford
ordered semigroups* (`arXiv:1701.01282v1`).

All definitions, propositions, lemmas, theorems, examples, and dual characterizations in the
compiled source (`main.tex`) are formalized in `namespace Papers.arxiv_1701_01282` and proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), building on the shared
ordered-semigroup and semigroup theories in `Mathlib` and `PaperLib`
(`PaperLib.Algebra.Order.OrderedSemigroup.Basic`, `PaperLib.Algebra.Order.OrderedSemigroup.Transversal`, and
`PaperLib.GroupTheory.Semigroup.ReesMatrix`).

Theorem 5.10 (`main.tex:1176-1180`) omits the regularity hypothesis required for its converse; the
forward direction is proved unconditionally, the exact converse without regularity is refuted on a
zero-free ordered semigroup (`BaerLeviOp`,
`Papers.arxiv_1701_01282.thm_5_10_counterexample_without_regular`), and the sharp equivalence with
regularity is proved as `Papers.arxiv_1701_01282.thm_5_10` (see
[Formalization Notes](#formalization-notes)).

## Source & Attribution

- **Title**: *On completely regular and Clifford ordered semigroups*
- **Author(s)**: Anjan Kumar Bhuniya, Kalyan Hansda
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain
  Dedication.
- **Source**: https://arxiv.org/abs/1701.01282 (`arXiv:1701.01282v1`); arXiv math.RA (2017)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication
  (https://creativecommons.org/publicdomain/zero/1.0/, legal code:
  https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of
  CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an
  AI-generated mathematical formalization adapted from the source preprint. No endorsement by or
  affiliation with the original authors or copyright holders is implied.

## Module Structure

- `Papers/arxiv_1701_01282/Preliminaries.lean` — Section 2 (Part 1): subset products (`setMul`),
  congruences, semilattice and complete semilattice congruences, left/right/two-sided/$t$-simple
  ordered semigroups, principal ideal characterizations of Green's relations in regular ordered
  semigroups, ordered semigroup filters (`IsOrderedSemigroupFilter`, `principalFilter`), and
  Kehayopulu's filter congruence $\mathcal{N}$ (`greenN`,
  `isLeastCompleteSemilatticeCongruence_greenN`).
- `Papers/arxiv_1701_01282/Defs.lean` — Section 2 (Part 2) and core definitions: complete
  semilattice decompositions (`IsCompleteSemilatticeOf`,
  `HasIndexedCompleteSemilatticeDecomposition`, and their equivalence), semilattice ordered
  semigroups (`IsSemilatticeOrderedSemigroup`), the nonempty finite-subset ordered semigroup
  $P_f(F)$ (`FiniteSubsets`), Proposition 2.1 (`prop_2_1`), and the definitions used across
  Sections 3–5.
- `Papers/arxiv_1701_01282/GroupLike.lean` — Section 3: group-like and left/right group-like
  ordered semigroups, Propositions 3.1 and 3.4, Theorem 3.5, ordered idempotents, Lemma 3.7,
  Example 3.8 ($(\mathbb{R}^+, \cdot, \leq)$), and Theorems 3.9–3.10.
- `Papers/arxiv_1701_01282/CompletelyRegular.lean` — Section 4.1 and Section 4.2 (Part 1):
  Theorem 4.2, Proposition 4.3, Lemma 4.4, Theorems 4.5–4.6, Lemma 4.7, and Theorem 4.8.
- `Papers/arxiv_1701_01282/CompletelyRegularStructure.lean` — Section 4.2 (Part 2): Lemmas
  4.9–4.11, Theorem 4.12 (idempotent components $G_e$), Lemma 4.13 ($\mathcal{J}$ as the least
  complete semilattice congruence, hence $\mathcal{J} = \mathcal{N}$), and Theorem 4.14
  (Clifford's decomposition theorem for completely regular ordered semigroups).
- `Papers/arxiv_1701_01282/Clifford.lean` — Section 5.1: Clifford ordered semigroups, Theorems
  5.2–5.6, and the counterexample showing complete regularity does not imply Clifford
  (`exists_completelyRegular_not_isClifford`).
- `Papers/arxiv_1701_01282/LeftClifford.lean` — Section 5.2: left (and dual right) Clifford
  ordered semigroups, Theorems 5.8–5.11, the Baer–Levi counterexample to Theorem 5.10 without
  regularity (`BaerLeviOp`, `thm_5_10_counterexample_without_regular`), and right-sided duals.

## Result Index

| Paper item (`main.tex`) | Primary Lean declaration(s) in `Papers.arxiv_1701_01282` |
| :--- | :--- |
| Section 2: $\mathcal{N}$ least complete semilattice congruence (`L208-214`) | `isLeastCompleteSemilatticeCongruence_greenN` |
| Section 2: congruence vs. indexed decomposition (`L216-237`) | `isCompleteSemilatticeOf_iff_hasIndexedCompleteSemilatticeDecomposition` |
| Proposition 2.1 (`L254-275`) | `liftFiniteSubsets`, `prop_2_1` |
| Proposition 3.1 (`L293-312`) | `prop_3_1`, `prop_3_1_groupLike` |
| Section 3: $t$-simple $\implies$ regular (`L314-317`) | `isRegularOrderedSemigroup_of_isGroupLikeOrderedSemigroup`, `isRegularOrderedSemigroup_of_isTSimpleOrderedSemigroup` |
| Proposition 3.4 (`L342-347`) | `isLeftGroup_iff_isLeftSimple_and_regular`, `prop_3_4` |
| Theorem 3.5 (`L348-366`) | `thm_3_5_part1`, `thm_3_5_part2`, `thm_3_5` |
| Lemma 3.7 (`L386-418`) | `lemma_3_7_part1`, `lemma_3_7_part2`, `lemma_3_7_part3`, `lemma_3_7` |
| Example 3.8 (`L427-430`) | `example_3_8` |
| Theorem 3.9 (`L437-454`) | `thm_3_9` |
| Theorem 3.10 (`L463-496`) | `thm_3_10`, `isInverseOrderedSemigroup_iff_orderedIdempotents_hComm` |
| Theorem 4.2 (`L536-548`) | `thm_4_2` |
| Proposition 4.3 (`L556-574`) | `prop_4_3` |
| Lemma 4.4 (`L580-590`) | `lemma_4_4` |
| Theorem 4.5 (`L595-610`) | `thm_4_5` |
| Theorem 4.6 (`L614-635`) | `thm_4_6` |
| Lemma 4.7 (`L641-662`) | `lemma_4_7_mul_mem`, `lemma_4_7_exists_h`, `lemma_4_7` |
| Theorem 4.8 (`L666-711`) | `isGroupLikeSubsemigroup_greenHClass`, `thm_4_8` |
| Lemma 4.9 (`L716-729`) | `lemma_4_9` |
| Lemma 4.10 (`L734-737`) | `lemma_4_10` |
| Lemma 4.11 (`L745-766`) | `lemma_4_11`, `exists_mem_idempotentGroupComponent` |
| Theorem 4.12 (`L771-799`) | `thm_4_12` |
| Lemma 4.13 (`L813-857`) | `isCompleteSemilatticeCongruence_greenJ`, `lemma_4_13`, `greenJ_eq_greenN` |
| Theorem 4.14 (`L858-892`) | `isCompletelySimpleSubsemigroup_greenJClass`, `thm_4_14` |
| Theorem 5.2 (`L929-986`) | `thm_5_2`, `greenL_eq_greenR_of_isClifford`, `downClosure_mul_eq_of_isClifford` |
| Theorem 5.3 (`L990-1005`) | `thm_5_3` |
| Section 5.1: Clifford $\implies$ completely regular, converse fails (`L1006-1015`) | `isCompletelyRegularOrderedSemigroup_of_isCliffordOrderedSemigroup`, `exists_completelyRegular_not_isClifford` |
| Theorem 5.4 (`L1016-1035`) | `thm_5_4` |
| Theorem 5.5 (`L1037-1065`) | `thm_5_5` |
| Theorem 5.6 (`L1067-1087`) | `greenJ_eq_greenH_of_isClifford`, `thm_5_6` |
| Theorem 5.8 (`L1104-1140`) | `thm_5_8`, `thm_5_8_dual` |
| Theorem 5.9 (`L1142-1173`) | `thm_5_9`, `thm_5_9_dual` |
| Theorem 5.10 (`L1176-1236`) | `isLeastCompleteSemilatticeCongruence_greenL_of_isLeftClifford`, `thm_5_10`, `thm_5_10_counterexample_without_regular`, `thm_5_10_dual` |
| Theorem 5.11 (`L1237-1262`) | `thm_5_11`, `thm_5_11_dual` |

## Formalization Notes

- **Finite subsets $P_f(F)$**: Following the paper's standing assumption that ordered semigroups
  do not contain a zero element (`main.tex:160-161`), `FiniteSubsets F` models $P_f(F)$ as the
  semilattice ordered semigroup of *nonempty* finite subsets of $F$, excluding the absorbing
  element $\emptyset$.
- **Ordered semigroup filters**: `IsOrderedSemigroupFilter` uses Kehayopulu's standard filter
  definition cited in Section 2 (`main.tex:203-214`, correcting the typographical slip
  "$c \leq a$ implies $c \in F$" at `main.tex:205` to the upper-set condition $c \in F, c \leq a
  \implies a \in F$, together with subsemigroup closure).
- **Right Clifford duals**: Following the closing remark of Section 5.2 (`main.tex:1264-1265`),
  `LeftClifford.lean` also formalizes the dual characterizations of right Clifford ordered
  semigroups (`thm_5_8_dual` through `thm_5_11_dual`).

### Theorem 5.10 (`main.tex:1176-1180`): missing regularity hypothesis in the converse

- **Source statement** (`main.tex:1176-1180`):
  > Let $S$ be an ordered semigroup. Then $S$ is left Clifford ordered semigroup if and only if
  > $\mathcal{L}$ is the least complete semilattice congruence on $S$.
- **Observation**: The forward implication holds for every left Clifford ordered semigroup
  (`Papers.arxiv_1701_01282.isLeastCompleteSemilatticeCongruence_greenL_of_isLeftClifford`),
  because left Clifford ordered semigroups are regular by Definition 5.7 (`main.tex:1097-1101`).
  However, the converse does not hold for an arbitrary ordered semigroup without a zero element
  (`main.tex:155-161`): $\mathcal{L}$ being the least complete semilattice congruence does not
  imply that $S$ is regular.
- **Counterexample** (proved under standard Lean axioms in
  `Papers/arxiv_1701_01282/LeftClifford.lean`):
  Consider `Papers.arxiv_1701_01282.BaerLeviOp`, the opposite of the Baer–Levi semigroup on
  $\mathbb{N}$ (injective maps $f : \mathbb{N} \to \mathbb{N}$ whose range has infinite
  complement, under composition and the discrete partial order $\leq$ given by equality).
  - It is a nonempty ordered semigroup with no zero element (`BaerLeviOp.no_zero`).
  - It is left simple (`BaerLeviOp.exists_mul_eq`), so $\mathcal{L}$ is the universal relation
    (`BaerLeviOp.greenL_all`) and is the least complete semilattice congruence on `BaerLeviOp`
    (`BaerLeviOp.isLeastCompleteSemilatticeCongruence_greenL`).
  - It is not regular (`BaerLeviOp.not_isRegularOrderedSemigroup`), hence not left Clifford
    (`BaerLeviOp.not_isLeftCliffordOrderedSemigroup`).
  - Combined counterexample theorem:
    `Papers.arxiv_1701_01282.thm_5_10_counterexample_without_regular`.
- **Clarified hypothesis**: Assuming that $S$ is a regular ordered semigroup
  (`[IsRegularOrderedSemigroup S]`) restores the exact equivalence, formalized as
  `Papers.arxiv_1701_01282.thm_5_10` (with its right-sided dual
  `Papers.arxiv_1701_01282.thm_5_10_dual`). Downstream Theorem 5.11 (`main.tex:1237-1241`) already
  explicitly assumes that $S$ is a regular ordered semigroup and relies only on the forward
  implication of Theorem 5.10.
