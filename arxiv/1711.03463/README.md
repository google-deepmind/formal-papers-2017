# Formalization of `arXiv:1711.03463v3`

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`, `module` system, under standard Lean axioms `propext`,
`Classical.choice`, `Quot.sound`) of *Rigid Surface Operator and Symbol Invariant of Partitions*
by Chuanzhong Li and Bao Shou (`arXiv:1711.03463v3`; *Commun. Math. Phys.* **405**, 70 (2024)).

## Source & Attribution

- **Title**: *Rigid Surface Operator and Symbol Invariant of Partitions*
- **Author(s)**: Chuanzhong Li, Bao Shou
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain
  Dedication.
- **Source**: https://arxiv.org/abs/1711.03463 (`arXiv:1711.03463v3`); DOI:
  https://doi.org/10.1007/s00220-024-04940-9; *Communications in Mathematical Physics* (2024) 405:70
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication
  (https://creativecommons.org/publicdomain/zero/1.0/, legal code:
  https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of
  CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an
  AI-generated mathematical formalization adapted from the source preprint. No endorsement by or
  affiliation with the original authors or copyright holders is implied.

## Formalization Notes

The notes below record statement discrepancies, clarified hypotheses, and minor typographical
adjustments observed in `arXiv:1711.03463v3`
(`Rigid_surface_operators_and_Symbol_Invariant_of_Partitions.tex`), together with machine-checked
Lean counterexamples and amended statements.

---

### 1. Type `IC` / `IB` operators can still admit rigid duals with matching symbol and dimension

- **Source location**:
  - Section 4.2 (L1111): states that rigid $C_n$ surface operators $(C_1, C_2)$ with
    $|L(C_1) - L(C_2)| = 1$ (excluding pure `(even, odd)` pairs) "can not have rigid $B_n$ duals".
  - Section 4.3 (L1182): makes the symmetric claim that rigid $B_n$ surface operators $(B_1, D_2)$
    with $|L(B_1) - L(D_2)| = 1$ (excluding pure `(odd, even)` pairs) "can not have rigid $C_n$
    duals".
  - Section 4.7, Table 5 (L1308–1309) and surrounding text (L1332, L1361): describes all Type `IC`
    and Type `IB` operators as existing only in one theory and lacking a rigid dual in the Langlands
    dual theory.

- **Discrepancy and counterexample**:
  At rank $n = 7$:
  - In $C_7$ ($\mathrm{Sp}(14)$), let $\mathrm{op}_C = (1^4;\, 3^2\, 2\, 1^2)_C$, whose conjugate
    row lengths are $([4],\, [5, 3, 2])$. Both factors are rigid in type $C$ (sum $4 + 10 = 14$),
    the leading lengths satisfy $L_2 = 5 = 4 + 1 = L_1 + 1$, and the second factor has mixed-parity
    rows ($5, 3$ odd and $2$ even), so $\mathrm{op}_C$ satisfies every condition of Type `IC`.
  - In $B_7$ ($\mathrm{SO}(15)$), let $\mathrm{op}_B = (2^2\, 1^3;\, 2^2\, 1^4)_B$, whose
    conjugate row lengths are $([5, 2],\, [6, 2])$. The first factor is rigid in $B_3$ (sum $7$)
    and the second is rigid in $D_4$ (sum $8$), the leading lengths satisfy
    $L_D = 6 = 5 + 1 = L_B + 1$, and the first factor has mixed-parity rows ($5$ odd, $2$ even),
    so $\mathrm{op}_B$ satisfies every condition of Type `IB`.
  - Nevertheless, $\mathrm{op}_C$ and $\mathrm{op}_B$ share the same normalized symbol
    $\binom{1\ 1\ 1}{1\ 3}$ and the same complex dimension $74$.

  Genuinely unmatched Type `IB` operators do occur starting at rank $n = 4$ (e.g.,
  $(2^2\, 1;\, 1^4)_B$ with conjugate rows $([3, 2], [4])$), and genuinely unmatched Type `IC`
  operators do occur starting at rank $n = 10$ (e.g., $(2^4\, 1^2;\, 3^2\, 2\, 1^2)_C$ with
  conjugate rows $([6, 4], [5, 3, 2])$). The sharp statement established by the row-transfer
  analysis is that the specific algorithms $CE$/$CO$ and $BO$/$BE$ fail to preserve rigidity
  precisely when $|L_1 - L_2| = 1$, rather than that every Type `IC`/`IB` operator has no rigid
  dual at all.

  Separately, Section 4.5 (L1284) and Table 5 remark symmetrically on Type `IIB` that there exist
  symbols with strictly more rigid $C_n$ operators than $B_n$ operators ($\#C_n > \#B_n > 0$). The
  formalization models the Type `IIB` predicate and algorithm $EO$ (`IsTypeIIB`, `algEO`) without
  asserting or refuting that multiplicity inequality (an exhaustive check for ranks $n \le 17$
  exhibits no symbol with $\#C_n > \#B_n > 0$).

- **Lean verification**:
  - [`Papers.arxiv_1711_03463.erratum1_typeIC_typeIB_have_dual_rank7`](Papers/arxiv_1711_03463/Mismatch.lean) constructs
    `opC : RigidSurfaceOpC 7` and `opB : RigidSurfaceOpB 7`, proves `IsTypeIC opC` and
    `IsTypeIB opB`, and proves `opC.symbol.Equiv opB.symbol`,
    `opC.symbol.normalize = ⟨[1, 1, 1], [1, 3]⟩`, and `opC.dim = 74 ∧ opB.dim = 74`.
  - Genuine unmatched witnesses are verified in
    [`Papers.arxiv_1711_03463.exists_unmatched_typeIB_rank4`](Papers/arxiv_1711_03463/Mismatch.lean) and
    [`Papers.arxiv_1711_03463.exists_unmatched_typeIC_rank10`](Papers/arxiv_1711_03463/Mismatch.lean).

- **Sharp amended statements**:
  - [`Papers.arxiv_1711_03463.algCtoBRows_rigid_iff`](Papers/arxiv_1711_03463/Algorithms.lean): on ordered rigid
    $C$-type conjugate rows with $L_1 \le L_2$, the algorithms $EE$/$OO$/$CE$/$CO$ preserve
    rigidity if and only if $L_2 \neq L_1 + 1$.
  - [`Papers.arxiv_1711_03463.algBtoCRows_rigid_iff`](Papers/arxiv_1711_03463/Algorithms.lean): on rigid $(B, D)$-type
    conjugate rows of rank $n \ge 1$, the algorithms $BO$/$BE$ preserve rigidity if and only if
    $|L_B - L_D| \neq 1$.

---

### 2. Ordered vs. unordered $C_n$ pairs in Proposition 4.4

- **Source location**:
  - Section 4.4, Proposition 4.4 (L1192–1206) and its count-equality application (L1236): asserts
    that the algorithms $EE$, $OO$, $CO$, $CE$, $BO$, and $BE$ yield a 1-to-1 correspondence of
    same-theory symbol-preserving maps and thereby ensure equality of the numbers of rigid surface
    operators on both sides of these algorithms.

- **Clarified domain and rank-7 splitting**:
  Physical rigid semisimple surface operators in type $C_n$ are *unordered* pairs $\{C_1, C_2\}$ of
  rigid $C$-type partitions (as counted in Section 4, Eq. (4.30), and Appendix A). The formalization
  proves Proposition 4.4 in [`Papers.arxiv_1711_03463.prop_oto`](Papers/arxiv_1711_03463/Algorithms.lean) as an exact
  mutual-inverse, symbol-preserving bijection between the subtype of *ordered* non-exceptional
  $C_n$ pairs `IsNonExceptionalOrderedC` ($L(C_1) \le L(C_2)$ and $L(C_2) \neq L(C_1) + 1$) and the
  subtype of non-exceptional $B_n$ operators `IsNonExceptionalB`, inducing a 1-to-1 correspondence
  of symbol-preserving endomorphisms between these subtypes.

  Whenever $L(C_1) < L(C_2)$ (or $C_1 = C_2$), the ordering $L(C_1) \le L(C_2)$ selects a unique
  representative for each unordered pair $\{C_1, C_2\}$. However, whenever $L(C_1) = L(C_2)$ with
  $C_1 \neq C_2$ (which first occurs at rank $n = 7$), a single unordered non-exceptional $C_n$
  operator admits two distinct orderings in `IsNonExceptionalOrderedC`, and algorithm $OO$ (or $EE$)
  maps those two orderings to two distinct non-exceptional $B_n$ operators. Concretely, at rank
  $n = 7$, the single unordered $C_7$ operator with conjugate rows $([5, 1], [5, 3])$ (leading
  length $L = 5$ in both factors) maps under `algCtoB` ($OO$) to $([3], [6, 5, 1])$ in one ordering
  and to $([1], [6, 5, 3])$ in the swapped ordering — two distinct non-exceptional $B_7$ operators
  sharing the same symbol. Consequently, the bijection does not descend to unordered $C_n$
  operators for $n \ge 7$, and the unordered count-equality remark at L1236 does not hold starting
  at rank $7$.

---

### 3. Boundary condition in Definition 1 for non-rigid type-$D_n$ partitions

- **Source location**:
  - Section 3.1, Definition 1 (L462–486) and Table 1 (L524–539): defines the type-$D_n$ symbol by
    appending $0$ to $\lambda$, applying the type-$B$ construction, and deleting the first two
    entries (assumed to be $0$) of the bottom row.

- **Clarified scope**:
  In Lean, `symbolD` implements Definition 1 literally, while `symbolDStd` implements the standard
  Lusztig type-$D_n$ symbol. The two definitions agree and satisfy the Table 1 conjugate-row
  decomposition whenever $1 \in \mu.\mathrm{parts}$
  ([`Papers.arxiv_1711_03463.symbolD_equiv_symbolFromConjRows_of_mem_one`](Papers/arxiv_1711_03463/SymbolDecomposition.lean)).
  Because every rigid $D_n$ partition is gapless, $1 \in \mu.\mathrm{parts}$ holds automatically
  within the paper's standing rigid scope (Section 2.1, L399), yielding the exact decomposition
  [`Papers.arxiv_1711_03463.symbolD_equiv_symbolFromConjRows_of_isRigidTypeD`](Papers/arxiv_1711_03463/SymbolDecomposition.lean).
  On non-rigid $D_n$ partitions lacking part $1$, the literal two-zero deletion fails: for the
  non-rigid $D_2$ partition $2^2$, `symbolD` produces $\binom{1}{\emptyset}$ rather than
  `symbolDStd`'s $\binom{1}{1}$
  ([`Papers.arxiv_1711_03463.symbolD_not_equiv_symbolDStd_two_two`](Papers/arxiv_1711_03463/SymbolDecomposition.lean)),
  whereas `symbolDStd` satisfies the Table 1 decomposition for all partitions in $\mathcal{P}_1(2n)$
  ([`Papers.arxiv_1711_03463.symbolDStd_equiv_symbolFromConjRows`](Papers/arxiv_1711_03463/SymbolDecomposition.lean)).

---

### 4. Exponent convention in the excess generating series (Eq. (4.30))

- **Source location**:
  - Section 4, Eq. (4.30) (L957–960): displays the excess generating series
    $$q^9 + 2q^{11} + 4q^{13} + 5q^{15} + 9q^{17} + 12q^{19} + 17q^{21} + 23q^{23} + \cdots$$
    and adds "where the degree corresponds to the rank $n$ of Lie algebra."

- **Discrepancy and verification**:
  For $B_n$ ($\mathrm{SO}(2n+1)$) and $C_n$ ($\mathrm{Sp}(2n)$), the exact counts of rigid
  semisimple surface operators for $n = 1, \dots, 6$ are:
  - $n = 1$: $\#B_1 = 1$, $\#C_1 = 1$, excess $= 0$;
  - $n = 2$: $\#B_2 = 3$, $\#C_2 = 3$, excess $= 0$;
  - $n = 3$: $\#B_3 = 4$, $\#C_3 = 4$, excess $= 0$;
  - $n = 4$: $\#B_4 = 9$, $\#C_4 = 8$, excess $= 1$ (coefficient of $q^9 = q^{2 \cdot 4 + 1}$);
  - $n = 5$: $\#B_5 = 14$, $\#C_5 = 12$, excess $= 2$ (coefficient of $q^{11} = q^{2 \cdot 5 + 1}$);
  - $n = 6$: $\#B_6 = 24$, $\#C_6 = 20$, excess $= 4$ (coefficient of $q^{13} = q^{2 \cdot 6 + 1}$).
  Appendix A itself exhibits $24 - 20 = 4$ mismatched operators at rank $n = 6$, matching the
  coefficient $4$ of $q^{13} = q^{2 \cdot 6 + 1}$ rather than $q^6$. Thus the exponent of $q$ is
  the $B_n$ partition size $2n + 1$, not the rank $n$.

- **Lean verification**:
  - [`Papers.arxiv_1711_03463.excess_counts_rank_1_to_6`](Papers/arxiv_1711_03463/Mismatch.lean) verifies the exact pairs
    `(#B_n, #C_n)` for $n = 1, \dots, 6$ using the sound-and-complete duplicate-free enumerators
    `enumRigidOpBRows` and `enumRigidOpCRows`.

---

### 5. Minor typographical slips in formulas, tables, and prose

The following typographical slips in `arXiv:1711.03463v3` have unambiguous intended meanings from
the surrounding proofs and figures, and are formalized in their corrected form:

- **Section 2.1 (L362)**: describes $C_n$ as "partitions of $2n$, $\sum \lambda_i = 2n + 1$"; the
  partition size is $2n$, formalized on `(2 * n).Partition`.
- **Section 3.1, Table 4 (L719, L722)**: writes an even top row of length $2n$ (contributing $n$
  ones) alongside an odd bottom row of length $2n + 1$ (contributing $n + 1$ ones); matching
  Proposition 3.2 (L726–728), the equal-contribution even top row has length $2n + 2$ (contributing
  $n + 1$ ones), formalized in `prop_row_eo` and `pairRowContribution_odd_eq_even`
  ([`RowContributions.lean`](Papers/arxiv_1711_03463/RowContributions.lean)).
- **Section 3.2, Eq. (3.21) (L777) and Eq. (3.22) (L819)**: the displayed multiplicities of part
  $2$ under $X_S$ and $Y_S$ write $2^{n_2 + 2}$ (resp. $2^{n_2 - 2}$), omitting the factor of $2$
  from $2n_2$; the actual multiplicities are $2^{2n_2 + 2}$ (resp. $2^{2n_2 - 2}$), formalized via
  conjugate rows in `mapXSRows` / `mapYSRows` ([`XYBijections.lean`](Papers/arxiv_1711_03463/XYBijections.lean)).
- **Section 3.3, map $WCC$ prose (L918)**: describes applying $X_S$ to an odd-row tableau and
  $Y_S^{-1}$ to an even-row tableau, whereas Eq. (3.28) (L916) and Figure 13 (L927) apply
  $X_S^{-1}$ to $\rho_{\mathrm{even}}$ and $Y_S$ to $\rho_{\mathrm{odd}}$; formalized following
  Eq. (3.28) and Figure 13 in `mapWCC` ([`SDualityMaps.lean`](Papers/arxiv_1711_03463/SDualityMaps.lean)).
- **Section 4.5 (L1282)**: refers to "an algorithm $OE$" immediately before displaying
  `EO: (\lambda'_{odd}, \rho'_{even})_B -> ...`. Formalized as `algOE` ($C_n \to B_n$) and
  `algEO` ($B_n \to C_n$) in [`Mismatch.lean`](Papers/arxiv_1711_03463/Mismatch.lean).
- **Section 4.7, Table 5 (L1308, L1311)**: writes $(\lambda_{\mathrm{odd}}, \rho_{\mathrm{even}})_C$
  where Section 3.3 (Eq. (3.29), L938) and Section 4.5 (L1252) use unordered pairs
  $(\lambda_{\mathrm{even}}, \rho_{\mathrm{odd}})_C$. Formalized symmetrically in
  [`Papers.arxiv_1711_03463.IsPureEvenOddC`](Papers/arxiv_1711_03463/Mismatch.lean).

## Scope & Architecture

This formalization covers all combinatorial definitions, propositions, lemmas, algorithms,
counterexamples, and the Appendix A rank-6 classification table of `arXiv:1711.03463v3` under
standard Lean axioms, with zero unproved axioms or `sorry`s. Physical gauge-theory background
paragraphs in Section 2 (Hitchin/Nahm differential equations, monodromy integrals, and discrete
quantum numbers) are background motivation in the source and are not modeled as PDEs; in Appendix A,
all 24 $\mathrm{SO}(13)$ and 20 $\mathrm{Sp}(12)$ partition pairs, complex dimensions, normalized
symbols, completeness, and Type I/II mismatch classifications are machine-verified, while the
external Kazhdan–Lusztig `Fingerprint` column (undefined in the source) and the `[ShO06]` `Type`
label column are not formalized. Statement discrepancies and clarified hypotheses observed in the
source are documented with machine-checked counterexamples and sharp amended theorems in the
[Formalization Notes](#formalization-notes) section above.

All declarations live strictly inside `namespace Papers.arxiv_1711_03463` and build directly on
canonical Mathlib `Nat.Partition` / `YoungDiagram` types and the upstream nilpotent-orbit
predicates and orbit dimension formulas in
`PaperLib.RepresentationTheory.NilpotentOrbit.DegreeSeesaw` (and its transitive dependencies
`Partition`, `RigidSpecial`, `SpringerDuality`, `SommersQuotient`).

### Modules (`Papers/arxiv_1711_03463/`)

- [`RigidPartitions.lean`](Papers/arxiv_1711_03463/RigidPartitions.lean) — Section 2.1: type-$D_n$ rigid and
  rigid-special partitions (`IsRigidTypeD`, `IsRigidSpecialTypeD`), conjugate-row API
  (`conjRows`, `conjRow`, `ofConjRows`), and partwise partition addition (`partwiseAdd`).
- [`RigidConjugateRows.lean`](Papers/arxiv_1711_03463/RigidConjugateRows.lean) — Section 2.1: length parities in
  $\mathcal{P}_1$, conjugate-row characterizations of rigidity in types $B_n$, $C_n$, $D_n$, and
  type-$D_n$ rigid-special normal form.
- [`ClassicalSymbols.lean`](Papers/arxiv_1711_03463/ClassicalSymbols.lean) — Sections 2.2 & 3.1: `ClassicalSymbol`,
  right-aligned addition, leading-zero normalization, Lusztig shift equivalence, $\beta$-numbers,
  and Definition 1 (`symbolB`, `symbolC`, `symbolD`, `symbolDStd`).
- [`SymbolDecomposition.lean`](Papers/arxiv_1711_03463/SymbolDecomposition.lean) — Section 3.1: Table 1 row-contribution
  formula (`rowContribution`, `symbolFromConjRows`) and exact decomposition theorems for types
  $B_n$, $C_n$, and $D_n$.
- [`SurfaceOperators.lean`](Papers/arxiv_1711_03463/SurfaceOperators.lean) — Section 2 (Propositions 2.1–2.3,
  `RigidSurfaceOpB`/`C`/`D`, complex dimensions Eq. (2.11), symbol addition Eqs. (2.12)–(2.13)).
- [`RowContributions.lean`](Papers/arxiv_1711_03463/RowContributions.lean) — Sections 3.1–3.2 (Example Eq. (3.16),
  Proposition 3.1, Table 2, Lemma 3.1, Proposition 3.2, Tables 3–4, $D_{e1221}$, $S_{e1221}$).
- [`XYBijections.lean`](Papers/arxiv_1711_03463/XYBijections.lean) — Section 3.2 ($X_S$, $Y_S$, mutual inverses,
  Lemmas 3.2 & 3.3, Eqs. (3.21)–(3.23), even/odd conjugate-row splittings).
- [`SDualityMaps.lean`](Papers/arxiv_1711_03463/SDualityMaps.lean) — Section 3.3 ($WB$ Eq. (3.25), rank-16 Example
  Eq. (3.26), $WC$ Eq. (3.27), $WCC$ Eq. (3.28) with `partwiseAdd` identification, $CB_{eo}$
  Eq. (3.29) and its inverse).
- [`Algorithms.lean`](Papers/arxiv_1711_03463/Algorithms.lean) — Sections 4.1–4.4 ($EE$, $OO$, $CE$, $CO$, $BO$, $BE$,
  Propositions 4.1–4.4, row-level obstruction maps `CES`/`COS` and pre-swaps).
- [`Mismatch.lean`](Papers/arxiv_1711_03463/Mismatch.lean) — Sections 4.5–4.7 ($OE$/$EO$, $D_n$ self-duality, Table 5,
  exact enumeration & Eq. (4.30), unmatched `IB`/`IC` witnesses, and Note 1 rank-7 counterexample).
- [`AppendixSO13Sp12.lean`](Papers/arxiv_1711_03463/AppendixSO13Sp12.lean) — Appendix A (verification and completeness of
  all 24 $\mathrm{SO}(13)$ and 20 $\mathrm{Sp}(12)$ rigid semisimple surface operators).

## Source Correspondence

All declarations below lie in `namespace Papers.arxiv_1711_03463` and correspond to
`arXiv:1711.03463v3` (`Rigid_surface_operators_and_Symbol_Invariant_of_Partitions.tex`).

| Paper Item | `.tex` Location (v3) | Lean Declaration(s) | File | Status |
|---|---|---|---|---|
| Rigid partitions, conjugate rows, partwise sum | Sec. 2.1, L339–368 | `IsRigidTypeD`, `conjRows`, `partwiseAdd`, `isRigidTypeB/C/D_iff_conjRows` | `RigidPartitions.lean`, `RigidConjugateRows.lean` | Exact (Note 5) |
| Proposition 2.1 (rigid $B_n$ conjugate rows) | Sec. 2.1, L370–372 | `prop_Pb` | `SurfaceOperators.lean` | Exact |
| Proposition 2.2 (rigid $C_n$ conjugate rows) | Sec. 2.1, L373–375 | `prop_Pc` | `SurfaceOperators.lean` | Exact |
| Proposition 2.3 (rigid $D_n$ conjugate rows) | Sec. 2.1, L376–378 | `prop_Pd` | `SurfaceOperators.lean` | Exact |
| Rigid semisimple surface operators & dims (Eq. (2.11)) | Sec. 2.1–2.2, L380–413 | `RigidSurfaceOpB`/`C`/`D`, `dim`, `dim_eq_orbitDims` | `SurfaceOperators.lean` | Exact |
| Symbol addition (Eqs. (2.12)–(2.13)) | Sec. 2.2, L422–431 | `RigidSurfaceOpB`/`C`/`D.symbol`, `example_symboladd` | `SurfaceOperators.lean` | Exact |
| Definition 1 (classical symbols, Eq. (3.14)) | Sec. 3.1, L462–486 | `ClassicalSymbol`, `symbolB`, `symbolC`, `symbolD`, `symbolDStd` | `ClassicalSymbols.lean` | Note 3 |
| Table 1 row-contribution decomposition | Sec. 3.1, L524–539 | `rowContribution`, `symbolFromConjRows`, `symbolB/C/D_equiv_symbolFromConjRows*`, `symbolD_not_equiv_symbolDStd_two_two` | `SymbolDecomposition.lean` | Note 3 |
| Example Eq. (3.16) ($\lambda = 3^2 2^2 1^2$ in $D_6$) | Sec. 3.1, L510–522 | `example_D6_3_3_2_2_1_1` | `RowContributions.lean` | Exact |
| Proposition 3.1 & Table 2 | Sec. 3.1, L616–637 | `prop_pair_row`, `table_tsyn`, `rowContribution_eq_pairRowContribution` | `RowContributions.lean` | Exact |
| Lemma 3.1 | Sec. 3.1, L660–662 | `lemma_pair` | `RowContributions.lean` | Exact |
| Proposition 3.2 & Tables 3–4 | Sec. 3.1, L700–728 | `prop_row_eo`, `pairRowContribution_odd_eq_even` | `RowContributions.lean` | Exact (Note 5) |
| Maps $D_{e1221}$, $S_{e1221}$ (Fig. 10) | Sec. 3.2, L756–767 | `mapDe1221Rows`, `mapSe1221Rows`, `*_preserves_sum_and_symbol` | `RowContributions.lean` | Exact |
| Map $X_S$, Lemma 3.2, Eq. (3.21) | Sec. 3.2, L775–800 | `mapXS`, `mapXSInv`, `mapXS_mapXSInv`, `mapXSInv_mapXS`, `lemma_sxs` | `XYBijections.lean` | Note 5 |
| Map $Y_S$, Lemma 3.3, Eq. (3.22) | Sec. 3.2, L816–825 | `mapYS`, `mapYSInv`, `mapYS_mapYSInv`, `mapYSInv_mapYS`, `lemma_sys` | `XYBijections.lean` | Note 5 |
| Eq. (3.23) ($X_S(m \to m-1) = Y_S$) | Sec. 3.2, L843–845 | `eq_xyxy` | `XYBijections.lean` | Exact |
| Map $WB$ (Eq. (3.25)) & Example Eq. (3.26) | Sec. 3.3, L873–884 | `mapWB`, `mapWB_symbol_equiv`, `example_rank16` | `SDualityMaps.lean` | Exact |
| Map $WC$ (Eq. (3.27)) | Sec. 3.3, L902–904 | `mapWC`, `mapWC_symbol_equiv` | `SDualityMaps.lean` | Exact |
| Map $WCC$ (Eq. (3.28), Fig. 13) | Sec. 3.3, L915–929 | `wccDRows`, `wccBRows`, `wccDRows_perm`, `wccBRows_perm`, `mapWCC`, `mapWCC_eq_partwiseAdd`, `mapWCC_symbol_equiv` | `SDualityMaps.lean` | Exact (Note 5) |
| Map $CB_{eo}$ (Eq. (3.29)) & inverse | Sec. 3.3, L937–940 | `mapCBeo`, `mapCBeoInv`, `mapCBeo_symbol_equiv`, `mapCBeoInv_mapCBeo`, `mapCBeo_mapCBeoInv` | `SDualityMaps.lean` | Exact |
| Excess series Eq. (4.30) | Sec. 4, L957–960 | `excess_counts_rank_1_to_6` | `Mismatch.lean` | Note 4 |
| Algorithms $EE, OO, CE, CO$, Propositions 4.1–4.3 | Sec. 4.1–4.2, L970–1069 | `algCtoBRows`, `algCtoBRows_preserves_sum_and_symbol`, `algCtoBRows_rigid_iff`, `prop_eeoo` | `Algorithms.lean` | Note 1 |
| Obstructions $CES, COS$ & Figs. 18–20, 23 | Sec. 4.2–4.3, L1072–1180 | `algCESRows`, `algCOSRows`, `preSwapCBERows`, `preSwapBOEaRows`, `preSwapBOEbRows`, `preSwapBEaRows`, `preSwapBEbRows`, `*_preserves_sum_and_symbol`, `*_not_rigid` | `Algorithms.lean` | Exact |
| Algorithms $BO, BE$ (Figs. 21–22) | Sec. 4.3, L1119–1161 | `algBtoCRows`, `algBtoCRows_preserves_sum_and_symbol`, `algBtoCRows_rigid_iff`, `algBtoC` | `Algorithms.lean` | Note 1 |
| Proposition 4.4 (functorial 1-to-1 correspondence) | Sec. 4.4, L1192–1236 | `prop_oto` | `Algorithms.lean` | Note 2 |
| Sec. 4.5 ($OE$, $EO$, Figs. 27–29) | Sec. 4.5, L1238–1285 | `algOE`, `algEO`, `fig_noto1_correspondence`, `fig_noto2_rank6_witness` | `Mismatch.lean` | Notes 1, 5 |
| Sec. 4.6 ($D_n$ self-duality $\mathbf{1}$) | Sec. 4.6, L1287–1291 | `mapDId`, `mapDId_symbol_and_dim` | `Mismatch.lean` | Exact |
| Table 5 (`IC`, `IB`, `IIC`, `IIB`) & mismatch analysis | Sec. 4.7, L1302–1375 | `IsTypeIC`/`IB`/`IIC`/`IIB`, `erratum1_typeIC_typeIB_have_dual_rank7`, `exists_unmatched_typeIB_rank4`, `exists_unmatched_typeIC_rank10` | `Mismatch.lean` | Notes 1, 5 |
| Appendix A ($\mathrm{SO}(13)$ & $\mathrm{Sp}(12)$; partitions, dims, symbols, completeness, mismatches) | App. A, L1390–1767 | `appendixRows`, `appendix_all_entries_verified`, `appendix_B6_complete`, `appendix_C6_complete`, `appendix_rank6_mismatch_classification` | `AppendixSO13Sp12.lean` | Scoped (omits `Fingerprint` & `Type` cols) |
