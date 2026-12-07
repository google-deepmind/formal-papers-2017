# Construction of the Symbol Invariant of Partition (`arXiv:1708.07090v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization of Bao Shou and Qiao Wu's preprint *Construction of the Symbol Invariant of Partition*
(`arXiv:1708.07090v1`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record the statement discrepancies encountered while formalizing Bao Shou and Qiao
Wu, *Construction of the Symbol Invariant of Partition* (`arXiv:1708.07090v1`, compiled source
`Construction_of_the_Symbol_Invariant_of_Patition.tex`, lines 1–1239). Each statement discrepancy
below is verified by a compiling counterexample on genuine rigid partitions (`IsRigidTypeB`,
`IsRigidTypeC`, or `IsRigidTypeD`) and paired with a sharp repaired theorem in
[`Errata.lean`](Papers/arxiv_1708_07090/Errata.lean).

### 1. Propositions 6, 7, and 8 — Summand indexing, $\Delta W$, upper bound, and type-$D$ bottom length (lines 806–822, 931–946, 960–976)

- **Source statement**: The closed building-block sums write $n_j$, $\Delta(j)$, $Sp(j + 1)$, and
  $\Delta W(j) = \frac{1}{2}(n_j - \Delta(j))$ inside the $j$-sum, take upper limit
  $\lfloor (m + 1)/2 \rfloor$ in Proposition 7, and display $l/2$ zeros under
  $\overbrace{1 \cdots 1}^{l/2}$ in the initial term of Proposition 8 (lines 957–958, 968).
- **Note**:
  1. Matching the derivations (Sections 3.2–3.4), the row-pair index is $k = 2j$ in Propositions 6
     and 8 and $k = 2j - 1$ in Proposition 7, and the single-row offset is
     $\Delta W(k) = n_k / 2 + \Delta(k + 1)$ rather than $\frac{1}{2}(n_k - \Delta(k))$, which is
     half-integral whenever $\Delta(k) = 1$ (since $n_k$ is even), e.g., on rigid $B_5$
     `[3, 2, 2, 1, 1, 1, 1]` at $k = 2$ ($(2 - 1)/2 = 1/2$) and rigid $C_4$ `[2, 2, 2, 1, 1]` at
     $k = 1$ ($(2 - 1)/2 = 1/2$).
  2. In Proposition 7, stopping at $j = \lfloor (m + 1)/2 \rfloor$ omits the final term whenever
     the largest part $m$ is even: on rigid $C_4$ `[2, 2, 2, 1, 1]` ($m = 2$), summing only to
     $j = 1$ gives `([1, 1, 0], [0, 0, 0])` instead of $\sigma_C = ([1, 1, 1], [0, 0, 1])$. The
     upper bound should be $\lfloor (m + 2)/2 \rfloor$ (with $W(1) := 0$).
  3. In Proposition 8, appending the extra trailing $0$ produces $\beta_1 = 0$, giving $l/2 + 1$
     entries on the bottom row rather than $l/2$: on rigid $D_4$ `[3, 2, 2, 1]` ($l = 4$),
     $\sigma_D = ([2, 2], [0, 0, 0])$ has bottom length $3 \neq 2$.
- **Lean witness and repair**: `propPpb_deltaW_half_integer_B5`, `propPpc_truncation_C4`,
  `propPpd_bot_length_D4`, and `closedFormulas_repair_witnesses` in [`Errata.lean`](Papers/arxiv_1708_07090/Errata.lean),
  along with `prop_Ppb_repaired`, `prop_Ppc_repaired`, `prop_Ppd_repaired` in
  [`Section3.lean`](Papers/arxiv_1708_07090/Section3.lean).

### 2. Proposition 9 — Sign selector, $t$-shift in widths, and shape length (lines 982–1000)

- **Source statement**: Defines $\pi_i = (-1)^{\sum_{k=i}^m n_k} (-1)^{i + 1 + t}$,
  $\Delta_i^T = \frac{1}{2}(L(i) + \frac{1 + (-1)^{i+1}}{2})$,
  $\Delta_i^B = \frac{1}{2}(L(i) + \frac{1 + (-1)^i}{2})$, and
  $l = (m + (1 - (-1)^m)/2)/2$.
- **Note**: Relative to the Section 4 comparison table (lines 1004–1016):
  1. $\pi_i$ has the opposite overall sign: on rigid $B_0$ `[1]` ($t = -1, i = 1$) and rigid $C_1$
     `[1, 1]` ($t = 0, i = 1$), $\pi_1 = +1$ assigns the contribution to the top row instead of the
     bottom row ($\sigma_B([1]) = ([0], [])$ and $\sigma_C([1, 1]) = ([0], [1])$).
  2. $\Delta_i^T$ and $\Delta_i^B$ omit the type shift $t$ (and $\Delta_i^B$ has opposite parity
     sign), giving half-integers such as `3/2` on rigid $C_1$ `[1, 1]` ($i = 1$) and `5/2` on rigid
     $C_4$ `[2, 2, 2, 1, 1]` ($i = 1$).
  3. Line 999 computes the symbol row-length parameter $l$ from the largest part $m$ rather than
     from the partition length $L(1)$: on rigid $B_5$ `[3, 2, 2, 1, 1, 1, 1]` ($m = 3, L(1) = 7$),
     the formula gives $2 \neq 4 = \ell(\alpha)$.
- **Lean witness and repair**: `propFbcd_counterexamples`, `tableColTerm_eq_sharp_fbcd`, and
  `propFbcd_length_repair_B5` in [`Errata.lean`](Papers/arxiv_1708_07090/Errata.lean); `prop_Fbcd_repaired` in
  [`Section4.lean`](Papers/arxiv_1708_07090/Section4.lean).

### 3. Proposition 11 — Reversed type-$C_n$ row inequalities (lines 1086–1104)

- **Source statement**: Claims $\alpha_i \le \beta_{i+t}$ in type $B_n$ and in type $C_n$ with only
  odd rows, and $\alpha_i \ge \beta_{i+t}$ in type $D_n$ and in type $C_n$ with only even rows.
- **Note**: The two type-$C_n$ inequalities are interchanged relative to the paper's own proof
  (line 1099):
  - Rigid $C_1$ `[1, 1]` has only even transposed row $L(1) = 2$, and $\sigma_C([1, 1]) = ([0], [1])$
    satisfies $\alpha_1 = 0 < 1 = \beta_1$, giving a counterexample to $\alpha_i \ge \beta_i$.
  - Rigid $C_2$ `[2, 1, 1]` has only odd transposed rows $L = [3, 1]$, and
    $\sigma_C([2, 1, 1]) = ([1, 1], [0, 0])$ satisfies $\alpha_1 = 1 > 0 = \beta_1$, refuting
    $\alpha_i \le \beta_i$.
  Also in type $B_n$ ($t = -1$), the bound $\alpha_i \le \beta_{i-1}$ applies for $2 \le i \le m$
  (while $\alpha_1 = 0$ in 1-based indexing).
- **Lean witness and repair**: `propDual2_counterexamples` and `propDual2_repair` in
  [`Errata.lean`](Papers/arxiv_1708_07090/Errata.lean), and `prop_Dual_inequalities_{B,D,C_odd_rows,C_even_rows}` in
  [`Section4.lean`](Papers/arxiv_1708_07090/Section4.lean).

### Additional Typographical Observations

- **Section 3.1 Summary Table hook label (lines 603–616)**: In the printed summary table (lines 611
  and 613), the two hook rows print $1^{2m+1}$ instead of the hook $2 \cdot 1^{2m}$ derived
  immediately above in Eqs. (3.3)–(3.4) (lines 569–599); adding $1^{2m+1}$ alters the symbol shape
  rather than preserving it. `section3_building_block_summary_table` in
  [`Section3.lean`](Papers/arxiv_1708_07090/Section3.lean) formalizes the intended $2 \cdot 1^{2m}$ hook (`addHookBlock`).
- **Proposition 4 scope and rigidity invariants (lines 325–352)**: Proposition 4 applies to a row
  $k$ that is the second row of a pairwise pattern ($2j + 1$ in $B_n/D_n$, $2j$ in $C_n$) when
  $L(k)$ is odd. Under the standing rigidity hypothesis (Section 2.1, line 228), every rigid
  partition satisfies `Odd (L(k - 1))` and `Odd (l_pad - L(k) + \lambda_{L(k)})` automatically
  (`prop_L_rigid_second_row_B`, `prop_L_rigid_second_row_C`, `prop_L_rigid_second_row_D` in
  [`Section2.lean`](Papers/arxiv_1708_07090/Section2.lean)), so the `even` branch Eqs. (2.5)–(2.6) never occurs on rigid
  partitions, while `prop_L_B`, `prop_L_C`, `prop_L_D` establish the `((L(k) + 1)/2, L(k)/2)`
  prefix counts unconditionally for all $k \in \mathbb{N}$.
- **Section 3.3 example label (line 838)**: The partition $8^4 7^2 6^3 5^4 4^4 3^4 2^4 1^2$ sums to
  $122 = 2 \cdot 61$ (type $C_{61}$) rather than $116 = 2 \cdot 58$.
- **Section 3.2 intermediate matrices (lines 702, 714, 718)**: The printed intermediate block
  matrices in the $B_{72}$ example contain display shifts in Eqs. (3.15) and (3.17), while the
  final summed symbol Eq. (3.18) on line 732 agrees identically with `classicalSymbolB`
  (`example_B72_symbol`).
- **Proof typography (lines 411, 435, 440, 452, 1054, 1059)**: In the proof of Proposition 4,
  several $\beta$-indices carry $\mu$ instead of $\nu$; in the odd-row pair proof of Proposition
  10, the bottom-row width is written as $b + 1$ instead of $b = (L(k+1) - 1)/2$
  (`pair_odd_rows_tableColTerm_eq` in [`Section4.lean`](Papers/arxiv_1708_07090/Section4.lean)).

## Source & Attribution

- **Title**: *Construction of the Symbol Invariant of Partition*
- **Authors**: Bao Shou (B. Shou), Qiao Wu
- **Copyright / Dedication**: Dedicated to the public domain by the authors under the CC0 1.0
  Universal Public Domain Dedication (`https://creativecommons.org/publicdomain/zero/1.0/`).
- **Source**: <https://arxiv.org/abs/1708.07090v1> (`arXiv:1708.07090v1`, arXiv `math.CO`, dated
  2017-08-23; compiled source
  `Construction_of_the_Symbol_Invariant_of_Patition.tex`, lines 1–1239)
- **Source Paper License**: CC0 1.0 Universal Public Domain Dedication
  (<https://creativecommons.org/publicdomain/zero/1.0/>; legal code:
  <https://creativecommons.org/publicdomain/zero/1.0/legalcode>)
- **Disclaimer of Warranties**: As stated in Section 4(b) of CC0 1.0 Universal
  (<https://creativecommons.org/publicdomain/zero/1.0/legalcode>), the source work is provided
  "as-is" without warranties of any kind.
- **Modifications / Adaptation & Non-Endorsement Notice**: These Lean 4 modules, `README.md`, and
  `## Formalization Notes` are an AI-generated formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors is implied.

## Scope

This formalization covers all compiled mathematical definitions, propositions, building-block moves,
closed symbol formulas, comparison tables, and concrete examples in Sections 1–4 of the preprint
under namespace `Papers.arxiv_1708_07090`, modeled directly on canonical partition and Young
diagram carriers (`Nat.Partition`, `YoungDiagram`, `YoungDiagram.betaNumber`,
`Nat.Partition.IsRigidTypeB`, `Nat.Partition.IsRigidTypeC`, and `Nat.Partition.IsRigidTypeD`).

Every declaration is proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s and zero extra axioms. Three statement
discrepancies identified during formalization are documented in `## Formalization Notes` with
compiling rigid-partition counterexamples and sharp amended theorems in
[`Errata.lean`](Papers/arxiv_1708_07090/Errata.lean).

## Module Structure

- [`Section2.lean`](Papers/arxiv_1708_07090/Section2.lean): rigid partition classes (`IsRigidTypeB`, `IsRigidTypeC`,
  `IsRigidTypeD`), transposed row-length parities (`prop_Pb`, `prop_Pb_remark`, `prop_Pc`,
  `prop_Pd`), classical Lusztig–Springer symbols and `YoungDiagram.betaNumber` correspondence
  (`def_Dn_*`), prefix-count structure (`prop_L_{B,C,D}`, `prop_L_rigid_second_row_{B,C,D}`),
  and compact symbol row lengths (`prop_ss_{B,C,D}`, `prop_ss_compact_int`).
- [`Section3.lean`](Papers/arxiv_1708_07090/Section3.lean): elementary box-addition building blocks (`rule_A`, `rule_B`,
  `rule_extended_B`, `rule_hook_two_ones`, `section3_building_block_summary_table`,
  `rule_square_2_2`, `rule_square_2_2_decompositions`, `rule_rectangle_2_2r`,
  `rule_rectangle_2m_2r`), repaired closed building-block formulas (`prop_Ppb_repaired`,
  `prop_Ppc_repaired`, `prop_Ppd_repaired`), and worked examples (`b72Partition`, `yb3Partition`,
  `c61Partition`, `d4Partition`).
- [`Section4.lean`](Papers/arxiv_1708_07090/Section4.lean): repaired row-by-row symbol formula (`prop_Fbcd_repaired`),
  exact agreement with the Section 4 table and building-block closed formulas
  (`prop_Dual_equivalence_{B,C,D}`), and repaired rigid symbol row inequalities
  (`prop_Dual_inequalities_{B,D,C_odd_rows,C_even_rows}`).
- [`Errata.lean`](Papers/arxiv_1708_07090/Errata.lean): concrete counterexamples on genuine rigid partitions and sharp
  amended statements corresponding to `## Formalization Notes`.
- Reusable classical symbol infrastructure resides in `PaperLib.RepresentationTheory.NilpotentOrbit.Symbol`
  ([`Defs.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/RepresentationTheory/NilpotentOrbit/Symbol/Defs.lean),
  [`Blocks.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/RepresentationTheory/NilpotentOrbit/Symbol/Blocks.lean),
  [`Table.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/RepresentationTheory/NilpotentOrbit/Symbol/Table.lean), and
  [`Formula.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/RepresentationTheory/NilpotentOrbit/Symbol/Formula.lean)).
