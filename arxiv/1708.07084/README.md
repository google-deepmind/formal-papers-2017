# Symbol Invariant of Partition and the Construction (`arXiv:1708.07084v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Bao Shou, *"Symbol Invariant of Partition and the Construction"* (`arXiv:1708.07084v2`, revised 2019-09-01; originally submitted 2017-08-23), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms or megatheorems.

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing Bao Shou, *"Symbol Invariant of Partition and the Construction"*, `arXiv:1708.07084v2` (`main.tex`, 2019-09-01), under standard Lean axioms. Every item below corresponds to compiled LaTeX before `\end{document}` and is accompanied by compiling counterexamples on genuine rigid classical partitions (`Nat.Partition` satisfying `IsRigidTypeB`, `IsRigidTypeC`, or `IsRigidTypeD`) in `Papers/arxiv_1708_07084/ErrataExamples.lean` together with the amended theorem proved in the main formalization modules.

Throughout Sections 3 and 4 of `arXiv:1708.07084v2`, the author draws Young diagrams of $\lambda = m^{n_m} \cdots 1^{n_1}$ in transposed orientation, so the $i$-th "row" of length $S_i = \sum_{k=i}^m n_k$ (`1^s` in Section 3) denotes the $i$-th column of the standard Young diagram (`conjRowLen`).

---

### 1. Closed Symbol Formulas (`Proposition 1` at `main.tex:322–340`, `Proposition 5` at `main.tex:1168–1184`, and `Proposition 8` at `main.tex:1419–1437`)

In Propositions 1 and 8 (equations `Eq. (1.1)` at `main.tex:332–339` and `Eq. (3.60)` at `main.tex:1429–1436`) and Proposition 5 (`Eq. (3.41)` at `main.tex:1177–1183`), the closed-form rewrite of the row-contribution tables contains three formula slips:

1. **Swapped top and bottom projection signs**: With $\pi_i = (-1)^{S_i} (-1)^{i+1+t}$ ($t = -1, 0, 1$ for $B_n, C_n, D_n$), `main.tex:324–330, 1171–1174, 1421–1427` defines
   $$P^T_i = \frac{1 + \pi_i}{2}, \qquad P^B_i = \frac{1 - \pi_i}{2}.$$
   In type $B_n$ ($t = -1$), the first column $i = 1$ of any rigid $B_n$ partition has odd length $S_1$, giving $\pi_1 = (-1)^1(-1)^{S_1} = +1$, so the printed $(1 + \pi_1)/2 = 1$ and $(1 - \pi_1)/2 = 0$ place column $1$'s ones in the top row rather than the bottom row required by `Eq. (3.40)` (`main.tex:1154–1157`) and the unified tables (`main.tex:306–320, 1394–1408`, which route odd $i + t + 1$ with odd $S_i$ to the bottom row and even $i + t + 1$ with odd $S_i$ to the top row).
   - **Rigid counterexample**: `exampleB1RigidPart` ($\lambda = 1^3$ in $B_1$, rigid special via `exampleB1RigidPart_isRigidSpecialTypeB`) has `symbolB exampleB1RigidPart = ⟨[0, 0], [1]⟩`, whereas `printedProjTop .B 1 3 = 1` and `printedProjBot .B 1 3 = 0` evaluate the printed sum to `⟨[1, 1], [0]⟩` (`exampleB1RigidPart_printed_closedFormula_ne` in `ErrataExamples.lean`).
   - **Formalization**: `closedProjTop g i S = (1 - closedSign g i S) / 2` and `closedProjBot g i S = (1 + closedSign g i S) / 2` in `ClosedFormula.lean`.

2. **Parity index in $\Delta^T_i$ and $\Delta^B_i$**: Equations `main.tex:324–330, 1171–1174, 1421–1427` write
   $$\Delta^T_i = \frac{1}{2}\!\left(S_i + \frac{1 + (-1)^{i+1}}{2}\right), \qquad \Delta^B_i = \frac{1}{2}\!\left(S_i + \frac{1 + (-1)^i}{2}\right),$$
   using $(-1)^{i+1}$ and $(-1)^i$ instead of the column-length parity $(-1)^{S_i}$. In the row-contribution tables (`main.tex:306–320, 1134–1151, 1271–1285, 1363–1377, 1394–1408`), an even column $S_i = 2b$ always contributes $b = S_i/2$ ones (to either row), while an odd column $S_i = 2b + 1$ contributes $b + 1 = (S_i + 1)/2$ ones when routed to the top row and $b = (S_i - 1)/2 = \lfloor S_i/2 \rfloor$ ones when routed to the bottom row. Using $(-1)^{i+1}$ or $(-1)^i$ makes $2\Delta^T_i$ or $2\Delta^B_i$ odd over $\mathbb{Z}$ whenever $i$ and $S_i$ have matching (respectively opposite) parities.
   - **Rigid counterexample**: On the paper's worked rigid special $B_{10}$ partition $\lambda = 3^3 2^4 1^4$ (`exampleB10Part`, `exampleB10Part_isRigidSpecialTypeB`, with $S_1 = 11, S_2 = 7, S_3 = 3$), `printedTwoDeltaTop 2 7 = 7` and `printedTwoDeltaBot 1 11 = 11` are odd over $\mathbb{Z}$ (`exampleB10Part_printed_delta_discrepancy` in `ErrataExamples.lean`).
   - **Formalization**: `closedDeltaTop S = (S + 1) / 2` and `closedDeltaBot S = S / 2` in `ClosedFormula.lean`.

3. **Zero-symbol padding width $l$ in Propositions 1 and 8**: Lines `main.tex:339` and `1436` write $l = (m + (1 - (-1)^m)/2)/2$, reusing the letter $m$ already bound at `main.tex:323, 1420` to the largest part of $\lambda$, whereas Proposition 5 (`main.tex:1179, 1181`) writes $(l - 1)/2$ and $(l + 1)/2$ directly in terms of the partition length $l = S_1 = \sum_{k=1}^m n_k$.
   - **Rigid counterexample**: On $\lambda = 3^3 2^4 1^4$ in $B_{10}$, $m = 3$ gives $(3 + 1)/2 = 2$, whereas `(symbolB exampleB10Part).top.length = 6 = (11 + 1)/2` (`exampleB10Part_printed_paddingWidth_ne` in `ErrataExamples.lean`).
   - **Formalization**: `seriesTopLen` and `seriesBotLen` in `ClosedFormula.lean`, verified across all three series in `symbolB_eq_closedFormulaSymbol`, `symbolC_eq_closedFormulaSymbol`, and `symbolD_eq_closedFormulaSymbol`.

---

### 2. Single-Step Odd-Column Bottom-Row Update (`Lemma 3.4`, `Eq. (3.22)`, `main.tex:967–981`)

In Lemma 3.4 (`main.tex:967–981`), when $l + \lambda_1$ is odd and a single odd transposed row $1^{2b+1}$ ($a > 2b + 1$) is added, `Eq. (3.22)` (`main.tex:974–976`) prints the updated bottom row as
$$\cdots \;\; \beta_{m+t-b} \;\; \beta_{m+t-b+1} + 1 \;\;\cdots\;\; \beta_{m+t-1} + 1$$
(before appending the extra entry $\beta_{m+t} + 1$ when deleting the trailing entry from `Eq. (3.21)`), omitting $+ 1$ on $\beta_{m+t-b}$. Note that in the proof of Lemma 3.4 (`main.tex:983–1030`), `Eq. (3.27)` (`main.tex:1004–1006`, applying `Lemma 3.1` to $\lambda^V + 1^{2b+2}$) repeats this omission on $\beta_{m+t-b}$ while adding $\beta_{m+t} + 1$ (restated in `Eq. (3.28)` at `1008–1010`), and `Eq. (3.29)` (`main.tex:1021–1023`) is the even-$l+\lambda_1$ case.

- **Rigid counterexample**: `exampleB5RigidPart` ($\lambda = 2^4 1^3$ in $B_5$, rigid via `exampleB5RigidPart_isRigidTypeB`) has $a = 4 > 2 \cdot 1 + 1$ ($b = 1$) and $l + \lambda_1 = 7 + 2 = 9$ odd, with `symbolB exampleB5RigidPart = ⟨[0, 0, 0, 0], [1, 2, 2]⟩`. Adding $1^3$ gives `rawSymbol (addOnesColList 3 ...) = ⟨[0, 0, 0, 0, 0], [1, 3]⟩`, incrementing index `1` (`m + t - b = 2` in 1-based indexing) from `2` to `3` rather than leaving `[1, 2]` (`exampleB5RigidPart_oddCol_step` in `ErrataExamples.lean`).
- **Formalization**: `lemma_Lo` in `RowConstruction.lean` records the exact entrywise update; when two odd columns $1^{2b+1} + 1^{2c+1}$ are added consecutively (`rawSymbol_addOnes_oddPair`), the intermediate shift cancels so the Section 3 row-contribution tables remain unaffected.

---

### 3. Type-Specific Column-Addition Lemmas (`Lemmas 3.7, 3.9, 3.11, 3.13, 3.15, 3.17`, `main.tex:1057–1120, 1202–1257, 1295–1350`)

1. **Largest-part parity hypotheses (`Eqs. (3.31), (3.36), (3.42), (3.47), (3.51), (3.56)`)**:
   Lemmas 3.7, 3.9, 3.11, 3.13, 3.15, and 3.17 relate the rightmost $b$ entries of the bottom row to those of the top row ($\beta_{m-1} = \alpha_m + 1$ in $B_n$, $\beta_m = \alpha_m$ in $C_n$, and $\beta_{m+1} = \alpha_m - 1$ in $D_n$), assuming parity agreement of the last two rows while omitting the parity condition on the largest part $\lambda_1$ (the number of columns added so far in the inductive construction: odd $\lambda_1$ in types $B_n$ and $D_n$ because the first column is paired with the remaining column pairs, and even $\lambda_1$ in type $C_n$ because columns are added in pairs from $\emptyset$).
   - **Rigid counterexamples**:
     - Type $B_n$: `exampleB17EvenHeadRigidPart` ($4^4 3^4 2^2 1^3$ in $B_{17}$, rigid via `exampleB17EvenHeadRigidPart_isRigidTypeB`) has last two transposed rows $8$ and $4$ (both even) and $a = 4 > 2 \cdot 1$, yet largest part $4$ is even and `symbolB` has last top entry `1` and last bottom entry `3 = 1 + 2 ≠ 1 + 1` (`exampleB17EvenHeadRigidPart_lastEntry_discrepancy`).
     - Type $C_n$: `exampleC11OddHeadRigidPart` ($3^4 2^4 1^2$ in $C_{11}$, rigid via `exampleC11OddHeadRigidPart_isRigidTypeC`) has last two transposed rows $8$ and $4$ (both even) and $a = 4 > 2 \cdot 1$, yet largest part $3$ is odd and `symbolC` has last top entry `1` and last bottom entry `2 ≠ 1` (`exampleC11OddHeadRigidPart_lastEntry_discrepancy`).
     - Type $D_n$: `exampleD6EvenHeadRigidPart` ($2^4 1^4$ in $D_6$, rigid via `exampleD6EvenHeadRigidPart_isRigidTypeD`) has transposed rows $8$ and $4$ (both even) and $a = 4 > 2 \cdot 1$, yet largest part $2$ is even and `symbolD` has last top entry `1` and last bottom entry `1 ≠ 1 - 1` (`exampleD6EvenHeadRigidPart_lastEntry_discrepancy`).
   - **Formalization**: `lemma_Lbe`, `lemma_Lbo`, `lemma_Lde`, and `lemma_Ldo` include `Odd (xs.headD 0)`, and `lemma_Lce` and `lemma_Lco` include `Even (xs.headD 0)` (`SeriesColumnLemmas.lean`), matching the exact invariants maintained during pairwise column induction in `ClosedFormula.lean`.

2. **Constant-prefix bound $2b \le a$ vs. $a > b$ in `Lemma 3.11` (`main.tex:1204`) and `Lemma 3.15` (`main.tex:1297`)**:
   Whereas `Lemma 3.1` (`main.tex:812`) and `Lemma 3.7` (`main.tex:1059`) require $a > 2b$, `Lemma 3.11` and `Lemma 3.15` print $(a > b)$. When $b < a < 2b$, the $2b$ rightmost parts of $\lambda$ are not all equal, so `Eq. (3.42)` and `Eq. (3.51)` do not hold across the last $b$ symbol columns.
   - **Rigid counterexamples**: `exampleC4ShortPrefixRigidPart` ($2^3 1^2$ in $C_4$, $a = 3, b = 2$, rigid via `exampleC4ShortPrefixRigidPart_isRigidTypeC`, `exampleC4ShortPrefixRigidPart_prefix_discrepancy`) and `exampleD9ShortPrefixRigidPart` ($3^3 2^2 1^5$ in $D_9$, $a = 3, b = 2$, rigid via `exampleD9ShortPrefixRigidPart_isRigidTypeD`, `exampleD9ShortPrefixRigidPart_prefix_discrepancy`).
   - **Formalization**: `lemma_Lce` and `lemma_Lde` require `2 * b ≤ a` (`SeriesColumnLemmas.lean`).

3. **Bottom-row entries in `Eq. (3.33)` (`main.tex:1069`) and `Eq. (3.58)` (`main.tex:1343`)**:
   - In `Eq. (3.33)` (`Lemma 3.7`, adding $1^{2b} + 1^{2c}$ in type $B_n$), the first of the last $b$ bottom entries (aligned at index $m - b$ under $\alpha_{m-b+1}$) is printed as $\alpha_{m-b} + 1$; because `Eq. (3.31)` (`main.tex:1061`) sets $\beta_{m-b} = \alpha_{m-b+1} + 1$ ($= \alpha_m + 1$) and Remark 3.8 (`Eqs. (3.34)–(3.35)`, `main.tex:1083–1091`) increments all last $b$ bottom entries by $1$, that entry is $\beta_{m-b} + 1 = \alpha_m + 2$. Witnessed on the rigid special $B_2$ base partition $1^5$ with $b = 2, c = 1$ (`exampleB2BaseRigidPart`, `exampleB2BaseRigidPart_evenPair_bot_entry` in `ErrataExamples.lean`).
   - In `Eq. (3.58)` (`Lemma 3.17`, adding $1^{2b+1} + 1^{2c+1}$ in type $D_n$), the $(m + 1 - b)$-th bottom entry (indexed as $\alpha_{m-b}$ at `main.tex:1343`) is printed without $- 1$ (as are entries up to $\alpha_{m-c}$); because `Eq. (3.56)` (`main.tex:1335`) has $\beta_{m+1-b} = \alpha_{m-b} - 1$ ($= \alpha_m - 1$) and Remark 3.18 (`Eq. (3.59)`, `main.tex:1354–1361`) increments only the last $c < b$ bottom entries by $1$, index $m + 1 - b$ remains $\alpha_{m-b} - 1 = \alpha_m - 1$. Witnessed on the rigid special $D_4$ base partition $1^8$ with $b = 2, c = 1$ (`exampleD4BaseRigidPart`, `exampleD4BaseRigidPart_oddPair_bot_entry` in `ErrataExamples.lean`).
   - **Formalization**: `lemma_Lbe` and `lemma_Ldo` (`SeriesColumnLemmas.lean`) formulate the updated symbols via tail-increment lists (`⟨incTailList c s.top, incTailList b s.bot⟩` and `⟨incTailList (b + 1) s.top, incTailList c s.bot⟩`, after padding/trimming), agreeing with Remarks 3.8 and 3.18.

---

### 4. Domain of $Y_S$ and Multiplicity Notation (`Section 4.1`, `main.tex:1532–1548`)

1. **Non-speciality of positive-rank odd-column rigid type-$C_n$ partitions (`main.tex:1543`)**:
   Line 1543 introduces $Y_S$ (`Eq. (4.8)`) as taking *"a special rigid partition with only odd rows in the $C_n$ theory to a special rigid partition with only even rows in the $D_n$ theory"*. For $n \ge 1$, a rigid type-$C_n$ partition is special if and only if every column (transposed row) is even (`isRigidSpecialTypeC_iff_hasOnlyEvenCols`), so no positive-rank type-$C_n$ partition with only odd columns is special (`not_isSpecialTypeC_of_pos_of_hasOnlyOddCols` in `RigidityAndDuality.lean`). Indeed, `main.tex:1532` and Section 4.2 (`main.tex:1572–1618`) apply $Y_S$ to the odd-column subpartition $\lambda_{\mathrm{odd}}$, which is rigid of type $C_k$ with only odd columns.
   - **Rigid counterexample**: `exampleC2OddColsRigidPart` ($\lambda = 2^1 1^2$ in $C_2$) satisfies `IsRigidTypeC` and `HasOnlyOddCols`, yet `¬ exampleC2OddColsRigidPart.IsSpecialTypeC` (`exampleC2OddColsRigidPart_props` in `ErrataExamples.lean`).
   - **Formalization**: `mapYS` and `equivYS` (`DualMapYS.lean`) are defined on `{μ : (2 * n).Partition // μ.IsRigidTypeC ∧ HasOnlyOddCols μ}` onto `{ν : (2 * n).Partition // IsRigidSpecialTypeD ν}`, preserving symbols up to leading zeros (`symbolEquiv_mapYS`).

2. **Multiplicity display in `Eq. (4.7)` (`X_S`, `main.tex:1536–1539`) and `Eq. (4.8)` (`Y_S`, `main.tex:1544–1547`)**:
   In `Eq. (4.7)` and `Eq. (4.8)`, the factor $2^{n_2}$ omits the factor of $2$ in the exponent ($2^{2n_2}$ for $m > 2$, since part $2$ has even multiplicity in rigid $B_n$ for odd $m$ and in odd-column rigid $C_n$ for $m > 2$; see `mapXS_exampleB10Part_props` on $3^3 2^4 1^4 \mapsto 3^2 2^6 1^2$). Moreover, in `Eq. (4.8)`, when the largest even part is $m = 2$, its multiplicity $2n_2 + 1$ decreases by $1$ ($2n_2 + 1 \mapsto 2n_2$, matching $m^{2n_m+1} \mapsto m^{2n_m}$) rather than by $2$ (`mapYS_exampleC2OddColsRigidPart` on $2^1 1^2 \mapsto 1^4$). Exact multiplicity formulas valid for all $k \ge 1$ (including $m = 1$ in $X_S$ and $m = 2$ in $Y_S$) are proved in `mapXS_count` (`DualMaps.lean`) and `mapYS_count` (`DualMapYS.lean`).

---

### 5. Non-Discrepant Typographical Notes in Section 4

The following minor typographical slips in prose or intermediate remarks do not alter any theorem statement:
- In the proof of Proposition 9 (`main.tex:1455–1523`), the intermediate three-column remarks at `main.tex:1475` and `1512` write $\alpha_i = \beta_{i-1} + 1$ (instead of $\alpha_i = \beta_{i-1} - 1$) and $\alpha_i = \beta_{i+1} - 1$ (instead of $\alpha_i = \beta_{i+1} + 1$), while the statement of Proposition 9 (`main.tex:1455–1457`) holds verbatim for all rigid partitions (`prop_Dual_B`, `prop_Dual_C_even`, `prop_Dual_C_odd`, `prop_Dual_D` in `RigidityAndDuality.lean`; necessity of the standing Section 2–4 rigidity assumption is illustrated by `exampleB8NonRigidPart_violates_dual`).
- Line `main.tex:1548` cites `Eq. (4.7)` ($X_S$) in place of `Eq. (4.8)` ($Y_S$); `main.tex:1583` writes `"$C_n$ theory"` before `WD` (`Eq. (4.12)`, which acts on $(\lambda_D, \emptyset)_D$); and `main.tex:1612, 1618, 1621` write $Y_s$ for $Y_S$ and repeat `WC` (`Eq. (4.12)`) in place of `WC` (`Eq. (4.11)`) and `WD` (`Eq. (4.12)`).

## Source & Attribution

- **Title**: *Symbol Invariant of Partition and the Construction*
- **Author(s)**: Bao Shou
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/1708.07084 (`arXiv:1708.07084v2`, submitted 2017-08-23, revised 2019-09-01); arXiv math.RT (2017)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Shared Foundations

All definitions, lemmas, propositions, closed formulas, dual bijections, surface-operator decompositions, and worked examples in Sections 1–4 of `arXiv:1708.07084v2` reside in `namespace Papers.arxiv_1708_07084` (across `Papers/arxiv_1708_07084/*.lean`) and are proved under standard Lean axioms.

The formalization states partitions, Young diagrams, conjugates, classical rigidity/specialness predicates, and Springer duality directly on canonical shared carriers from Mathlib (`Nat.Partition`, `YoungDiagram`) and `PaperLib.RepresentationTheory.NilpotentOrbit.DegreeSeesaw` (`Nat.Partition.IsRigidTypeB`, `IsRigidTypeC`, `IsSpecialTypeB`, `IsSpecialTypeC`, `IsSpecialTypeD`, `IsRigidSpecialTypeB`, `IsRigidSpecialTypeC`, `springerDual`, `springerDualInv`).

### Terminology Note: Transposed Rows vs. Columns

In Sections 3 and 4 of `arXiv:1708.07084v2`, Young diagrams of $\lambda = m^{n_m} (m-1)^{n_{m-1}} \cdots 1^{n_1}$ are drawn in transposed orientation: what the paper calls the $i$-th "row" of length $S_i = \sum_{k=i}^m n_k$ (written $1^s$ in Section 3) is the $i$-th **column** of the standard Young diagram of $\lambda$, formalized as `conjRowLen μ (i - 1) = (μ.conjugate.parts.sort (· ≥ ·)).getD (i - 1) 0`. Consequently, "partitions with only even rows" and "partitions with only odd rows" in Section 4 denote partitions whose Young-diagram columns are all even (`HasOnlyEvenCols`) or all odd (`HasOnlyOddCols`).

### Statement Discrepancies & Repairs

Several displayed formulas in Sections 1, 3, and 4.1 contain sign, parity-index, prefix-bound, or domain-specialness slips (for example, swapped projection signs and index-based parities in Propositions 1, 5, and 8, a missing $+1$ at $\beta_{m+t-b}$ in Lemma 3.4 `Eq. (3.22)`, largest-part parity and $2b \le a$ prefix hypotheses in Lemmas 3.7, 3.9, 3.11, 3.13, 3.15, and 3.17, and non-speciality of positive-rank odd-column rigid type-$C_n$ partitions in the domain of $Y_S$). Each discrepancy is documented in `## Formalization Notes` alongside compiling counterexamples on genuine rigid classical partitions in `ErrataExamples.lean` and amended theorems proved across `RowConstruction.lean`, `SeriesColumnLemmas.lean`, `ClosedFormula.lean`, and `DualMapYS.lean`.

## Module Map

| Module | Coverage (`main.tex`) | Key Declarations (`namespace Papers.arxiv_1708_07084`) |
|:--- |:--- |:--- |
| `Symbol.lean` | §1, §2.1–2.2 (`Eqs. (2.2), (2.8)–(2.17)`) | `ClassicalSeries`, `seriesOffset`, `IsRigidTypeD`, `IsRigidSpecialTypeD`, `PartitionSymbol`, `trimZeros`, `SymbolEquiv`, `rightAdd` (`+`), `unitTopBlock`, `unitBotBlock`, `shiftedSeq`, `rawSymbol` |
| `UnifiedSymbol.lean` | §2.2 (`Def. 3`), §3.2–3.4 (`Props. 4, 6, 7`) | `paddedParts`, `symbolB`, `symbolC`, `symbolD`, `symbolOfSeries`, `symbol{B,C,D}_length`, `conjRowLen`, `prop_Pb`, `prop_Pc`, `prop_Pd` |
| `EquivalenceAndOps.lean` | §2.1–2.3 (`Def. 1`, `Lemmas 2.2, 2.4, 2.6`, `Def. 2`, `Props. 2, 3`, `Lemmas 2.10, 2.12`, worked examples) | `oldSymbol{B,C,D}`, `altSymbol{B,C,D}`, `symbolB_eq_oldSymbolB`, `symbolEquiv_symbol{C,D}_oldSymbol{C,D}`, `lemma_Lem_one_zero`, `lemma_Lem_two_zeros`, `lemma_Lem_v_append_zeros`, `lemma_Lem_v_prepend`, `example{B10,C10,C12,D10}Part` |
| `RowConstruction.lean` | §3.1 (`Lemmas 3.1, 3.3, 3.4`, `Eq. (3.40)`) | `addOnesColList`, `incTailList`, `lemma_Lsy`, `lemma_Lsysy`, `lemma_Lo`, `rawSymbol_addOnes_oddPair`, `rawSymbol_replicate_one` |
| `SeriesColumnLemmas.lean` | §3.2–3.4 (`Lemmas 3.7, 3.9, 3.11, 3.13, 3.15, 3.17`) | `symbolOfSeries_length_ge_of_const_prefix`, `lemma_Lbe`, `lemma_Lbo`, `lemma_Lce`, `lemma_Lco`, `lemma_Lde`, `lemma_Ldo` |
| `ClosedFormula.lean` | §1, §3.2–3.5 (row-contribution tables, `Props. 1, 5, 8`, `Eqs. (1.1), (3.41), (3.60)`) | `colOffsetParity`, `rowContrib`, `rowContrib_table`, `closedSign`, `closedProjTop`, `closedProjBot`, `closedDeltaTop`, `closedDeltaBot`, `closedSymbol`, `closedFormulaSymbol`, `symbol{B,C,D}_eq_closedSymbol`, `symbol{B,C,D}_eq_closedFormulaSymbol` |
| `RigidityAndDuality.lean` | §4.1 (even-row `Rule`, `Prop. 9`) | `symbolEquiv_iff_reverse_getD`, `HasOnlyEvenCols`, `HasOnlyOddCols`, `isRigidSpecialTypeB_hasOnlyOddCols`, `isRigidSpecialType{C,D}_iff_hasOnlyEvenCols`, `evenCol_rowContrib_rule`, `prop_Dual_B`, `prop_Dual_C_even`, `prop_Dual_C_odd`, `prop_Dual_D`, `exampleB8NonRigidPart_violates_dual` |
| `ColumnPartitions.lean` | §2.1, §4.1–4.2 (column-list constructors and rigidity criteria) | `partitionOfCols`, `partition_eq_of_conjRowLen_eq`, `rigidSpecial{B,C,D}_col_props`, `rigidTypeC_oddCols_col_props`, `partitionOfCols_isRigidSpecialType{B,C,D}`, `partitionOfCols_isRigidTypeC_oddCols` |
| `ColumnShifts.lean` | §4.1 (alternating column-length shifts and symbol-bit lemmas) | `xsColFn`, `xsInvColFn`, `xsColFn_pairwise_gt`, `xsInvColFn_pairwise_gt`, `rcBits_xsCol_B_to_C`, `rcBits_xsInvCol_C_to_D`, `symbolEquiv_of_closedSymbol_bits_eq` |
| `DualMaps.lean` | §4.1 (`Eq. (4.7)` $X_S$, $p_C$ collapse / $p^B$ expansion) | `mapXS`, `mapXSInv`, `equivXS`, `mapXS_count`, `symbolEquiv_mapXS`, `symbolEquiv_mapXSInv`, `mapXS_eq_springerDualInv`, `mapXSInv_eq_springerDual` |
| `DualMapYS.lean` | §4.1 (`Eq. (4.8)` $Y_S$, $p_D$ collapse / $p^C$ expansion) | `mapYS`, `mapYSInv`, `equivYS`, `mapYS_count`, `symbolEquiv_mapYS`, `symbolEquiv_mapYSInv` |
| `ColumnSplit.lean` | §4.2 (odd/even column splitting, `Eqs. (4.13)–(4.14)`) | `oddColsList`, `evenColsList`, `splitOddRank{B,C,D}`, `splitOddPart{B,C,D}`, `splitEvenPart{B,C,D}`, `symbolB_split_equiv`, `symbolC_split_equiv`, `symbolD_split_equiv` |
| `SurfaceOperators.lean` | §4.2 (`Eqs. (4.10)–(4.12), (4.15)–(4.17)`) | `emptyPartition`, `RigidSemisimpleOp{B,C,D}`, `unipotentOp{B,C,D}`, `surfaceSymbol{B,C,D}`, `surfaceSymbol{B,C,D}_decomp_equiv`, `wbMap`, `wcMap`, `wdMap`, `{wb,wc,wd}Map_preserves_symbol`, `exampleSurfaceOp{B,C,D}` |
| `ErrataExamples.lean` | §1–§4.1 discrepancy witnesses & worked $X_S, Y_S$ checks | `exampleB1RigidPart_printed_closedFormula_ne`, `exampleB10Part_printed_delta_discrepancy`, `exampleB10Part_printed_paddingWidth_ne`, `exampleB5RigidPart_oddCol_step`, `example{B17EvenHead,C11OddHead,D6EvenHead}RigidPart_lastEntry_discrepancy`, `example{C4,D9}ShortPrefixRigidPart_prefix_discrepancy`, `exampleC2OddColsRigidPart_props`, `mapYS_exampleC2OddColsRigidPart`, `mapXS_exampleB10Part` |
