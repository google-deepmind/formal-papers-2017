# Formalization of `arXiv:1710.02229v2`: *On Winning Strategies for Banach–Mazur Games*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The following notes record three discrepancies in the compiled text of Anumat Srivastava, *On winning strategies for Banach-Mazur games* (`arXiv:1710.02229v2`, `Banach-Mazur.tex`), together with compiling counterexamples and amended formulations in `Papers/arxiv_1710_02229/`.

### 1. Displayed Interior Formula in Definition 1.3 (`Banach-Mazur.tex`, lines 72–77)

- **Compiled statement**: Line 73 defines a subset $Y$ of a metric space $X$ to be *nowhere dense* if $\overline{Y}$ has no interior points, whereas the displayed formula on line 75 writes $\mathrm{int}(Y) = \emptyset$ rather than $\mathrm{int}(\overline{Y}) = \emptyset$.
- **Counterexamples & formalization**:
  - `Papers.arxiv_1710_02229.interior_ratCast_eq_empty_and_not_isNowhereDense` (`Category.lean`) proves on the complete metric space $\mathbb{R}$ that $\mathrm{int}(\mathbb{Q}) = \emptyset$ whereas $\mathrm{int}(\overline{\mathbb{Q}}) = \mathbb{R}$, so $\mathbb{Q}$ is not nowhere dense.
  - `Papers.arxiv_1710_02229.exists_seq_interior_eq_empty_iUnion_interior_univ` (`Category.lean`) exhibits the sequence $E_0 = \mathbb{Q}$ and $E_{n + 1} = \mathbb{R} \setminus \mathbb{Q}$ in $\mathbb{R}$, where $\mathrm{int}(E_n) = \emptyset$ for every $n \in \mathbb{N}$ yet $\mathrm{int}\!\left(\bigcup_{n \in \mathbb{N}} E_n\right) = \mathbb{R}$, showing that $\mathrm{int}(Y) = \emptyset$ does not satisfy Corollary 1.4.
  - `Papers.arxiv_1710_02229.isNowhereDense_iff_interior_closure_eq_empty` (`Category.lean`) formalizes the intended condition $\mathrm{int}(\overline{Y}) = \emptyset$, under which Corollary 1.4 holds (`Papers.arxiv_1710_02229.interior_iUnion_eq_empty_of_isNowhereDense`).

### 2. Singleton Decomposition and Non-Closed Difference in the Proof of Theorem 3.1 (`Banach-Mazur.tex`, lines 145–147)

- **Compiled argument**: Line 145 writes a meagre space $X$ as a countable union of nowhere-dense singletons $X = \bigcup_{n = 1}^\infty \{x_n\}$, and line 146 forms $V_k = U_k \setminus \{x_k\}$ (analogously $U_k \setminus E_k$ for general nowhere-dense sets $E_k$).
- **Counterexamples & formalization**:
  - `Papers.arxiv_1710_02229.isMeagre_univ_and_not_countable_rat_prod_real` (`BanachMazurGame.lean`) proves that the metric space $\mathbb{Q} \times \mathbb{R}$ is meagre in itself yet uncountable, so a meagre space need not be a countable union of singletons.
  - `Papers.arxiv_1710_02229.isNowhereDense_range_inv_succ_and_not_isOpen_sdiff` (`BanachMazurGame.lean`) proves that $E = \{1 / (n + 1) \mid n \in \mathbb{N}\} \subseteq \mathbb{R}$ is nowhere dense while $(-1, 1) \setminus E$ is not open (because $0 \in (-1, 1) \setminus E$ is an accumulation point of $E$), so subtracting $E_k$ rather than $\overline{E_k}$ need not produce a valid open move.
  - Both `Papers.arxiv_1710_02229.alice_hasWinningSecondMoverStrategy_of_isMeagre` and `Papers.arxiv_1710_02229.alice_hasWinningFirstMoverStrategy_of_isMeagre` (`BanachMazurGame.lean`) prove Theorem 3.1 by decomposing $X = \bigcup_{n \in \mathbb{N}} E_n$ into general nowhere-dense subsets and intersecting with the dense open complements $X \setminus \overline{E_n}$.

### 3. Turn-Order Convention Shift Between Definition 2.1 and Section 3 (`Banach-Mazur.tex`, lines 118–125 and 134–170)

- **Compiled statements**: Definition 2.1 (lines 118–125) assigns the opening move $U_0$ to Bob and each response $V_n \subseteq U_n$ to Alice (with Alice winning when $\bigcap_{n = 0}^\infty V_n = \emptyset$), whereas Section 3 (lines 134–137, 158–170) writes strategies with opening move $U_0 = \sigma(\emptyset)$ and proves Theorem 3.3 taking $\sigma$ to be Alice's first-mover strategy.
- **Separation witness & formalization**:
  - On the nonempty metric subspace `Papers.arxiv_1710_02229.MixedCategoryReal` ($(-\infty, 0] \cup ((1, \infty) \cap \mathbb{Q}) \subseteq \mathbb{R}$), `Papers.arxiv_1710_02229.exists_winning_firstMoverStrategy_mixedCategoryReal` proves that first-mover Alice has a winning strategy, whereas `Papers.arxiv_1710_02229.not_hasWinningSecondMoverStrategy_mixedCategoryReal` (`BanachMazurGame.lean`) proves that second-mover Alice has no winning strategy.
  - Both turn-order conventions are formalized: `Papers.arxiv_1710_02229.alice_hasWinningSecondMoverStrategy_of_isMeagre` and `Papers.arxiv_1710_02229.not_hasWinningSecondMoverStrategy_of_baireSpace` treat Definition 2.1's second-mover Alice, while `Papers.arxiv_1710_02229.alice_hasWinningFirstMoverStrategy_of_isMeagre` and `Papers.arxiv_1710_02229.not_exists_winning_firstMoverStrategy_of_baireSpace` treat Section 3's first-mover Alice.

## Source & Attribution

- **Title**: *On winning strategies for Banach-Mazur games*
- **Author(s)**: Anumat Srivastava
- **Copyright**: Copyright © 2017 Anumat Srivastava (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1710.02229 (`arXiv:1710.02229v2`); arXiv math.GN (2017)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_1710_02229/*.lean`) and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

This package formalizes the mathematical content of `arXiv:1710.02229v2` (`Banach-Mazur.tex`, lines 1–180) in Lean 4 (`v4.36.0`, `module` system) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero custom axioms, and zero open-conjecture hypotheses:

- **Section 1 — Topological Category, Baire Spaces, and Finite Positional Games (`Category.lean`)**:
  - Characterizations of dense subsets $T \subseteq X$ via $\overline{T} = X$ and $T \cup \partial T = X$ (Definition 1.1).
  - The shrinking-closed-ball proof of the Baire Category Theorem on complete metric spaces (Theorem 1.2) in both $0$-indexed and $1$-indexed formulations.
  - Nowhere dense subsets characterized via $\mathrm{int}(\overline{Y}) = \emptyset$ (Definition 1.3), countable unions of nowhere dense subsets having empty interior in complete metric spaces deduced directly from the Baire Category Theorem applied to $X \setminus \overline{E_n}$ (Corollary 1.4), and concrete witnesses on $\mathbb{R}$ distinguishing $\mathrm{int}(Y) = \emptyset$ from $\mathrm{int}(\overline{Y}) = \emptyset$.
  - First-category (meagre), second-category, and comeagre subsets, the implication comeagre $\implies$ second category in nonempty Baire spaces, and $(0, 1) \subseteq \mathbb{R}$ as a second-category set that is neither meagre nor comeagre (Remark after Corollary 1.4).
  - Baire space characterizations via countable dense open intersections and second-category nonempty open subsets, and deduction from the Baire Category Theorem that every complete metric space is a Baire space (Definition 1.5 and Remark).
  - Finite positional games $(X, \mathcal{F})$ on finite boards with Maker–Maker win/draw predicates and the $3 \times 3$ Tic-Tac-Toe benchmark (Definition 1.6), plus perfect-information history dependence (Definition 1.7).
- **Sections 2 & 3 — Banach–Mazur Game, Strategies, and Baire Category Necessary Conditions (`BanachMazurGame.lean`)**:
  - Infinite plays $(U_n, V_n)_{n \in \mathbb{N}}$ of the Banach–Mazur game $BM(X)$ on a topological space $X$ with nested nonempty open sets $U_0 \supseteq V_0 \supseteq U_1 \supseteq V_1 \supseteq \cdots$, complementary winning predicates for Bob ($\bigcap_{n \in \mathbb{N}} V_n \neq \emptyset$) and Alice ($\bigcap_{n \in \mathbb{N}} V_n = \emptyset$), and explicit winning plays for both players on $\mathbb{R}$ (Definition 2.1).
  - Full-history first-mover strategies (`FullHistoryFirstStrategy`) and exact equivalence with opponent-move-only strategies (`TopologicalSpace.ChoquetPlayerOneStrategy`, convention `(*)`), together with play-assembly bridges for both first-mover and second-mover strategies.
  - Existence of winning strategies for Alice whenever $X$ is meagre in itself, proved under both second-mover (Definition 2.1) and first-mover (Section 3) conventions by intersecting with the dense open complements $X \setminus \overline{E_k}$ (Theorem 3.1), accompanied by counterexamples on $\mathbb{Q} \times \mathbb{R}$ and $\{1/(n + 1) \mid n \in \mathbb{N}\} \subseteq \mathbb{R}$.
  - Zorn's lemma construction of a pairwise disjoint subcollection $\mathcal{U} \subseteq f(\tau(O))$ with dense union in $O$ for any shrinking map $f : \tau(O) \to \tau(O)$ on nonempty open subsets of $O$ (Lemma 3.2).
  - Nonexistence of a winning strategy for Alice on any Baire space $X$ (Theorem 3.3), separation of first-mover and second-mover solvability on $(-\infty, 0] \cup ((1, \infty) \cap \mathbb{Q}) \subseteq \mathbb{R}$, and concrete benchmarks on $\mathbb{R}$ and $\mathbb{Q}$.

## Module Mapping

| Source Section (`Banach-Mazur.tex`) | Mathematical Content | Lean Module |
|:--- |:--- |:--- |
| Section 1 (lines 40–114): Definitions 1.1, 1.3, 1.5, 1.6, 1.7; Theorem 1.2; Corollary 1.4; Remarks | Dense sets, shrinking-closed-ball Baire Category Theorem, nowhere dense sets & countable unions, meagre / second-category / comeagre sets, Baire spaces, finite positional games & Tic-Tac-Toe | [`Papers/arxiv_1710_02229/Category.lean`](Papers/arxiv_1710_02229/Category.lean) |
| Sections 2–3 (lines 115–171): Definition 2.1; strategy definitions & `(*)`; Theorem 3.1; Lemma 3.2; Theorem 3.3 | Plays & outcomes of $BM(X)$, full-history vs opponent-move strategies, Alice winning strategies on meagre spaces, Zorn disjoint dense subcollections, nonexistence of Alice winning strategies on Baire spaces | [`Papers/arxiv_1710_02229/BanachMazurGame.lean`](Papers/arxiv_1710_02229/BanachMazurGame.lean) |

## Verification

```bash
lake build --no-ansi -q Papers_arxiv_1710_02229
```
