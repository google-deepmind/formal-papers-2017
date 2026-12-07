# Formalization of `arXiv:1710.05326v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All findings below refer strictly to the compiled source `main.tex` (`arXiv:1710.05326v1`). Each discrepancy is locally repairable, so all statements, adjusted formulations, and downstream consequences are proved in full **under standard Lean axioms**.

### Summary of Formalized Statement Discrepancies

1. **Section 1 (`main.tex:59-61`, citing Mùi [3]): omitted Koszul and shuffle signs in the general Cartan formula**
   - **Printed statement**: Writes the sign-free Cartan formula
     $$St^{S,R}(uv) = \sum_{\substack{S_1 \cup S_2 = S,\, S_1 \cap S_2 = \emptyset \\ R_1 + R_2 = R}} St^{S_1,R_1}(u)\,St^{S_2,R_2}(v)$$
     for all $u, v \in P_n$.
   - **Counterexample**: Under the paper's standing assumptions ($p$ odd prime, $n \ge 2$), whenever $S \ne \emptyset$ the exterior variables $x_k$ carry odd degree and introduce Koszul/shuffle signs. Specifically, for $S = \{0\}$, $R = 0$, $u = x_0$, and $v = x_1$, one has $x_0 x_1 \ne 0$ and $\mathrm{St}^{\{0\}, 0}(x_0 x_1) = y_0 x_1 - x_0 y_1 \ne y_0 x_1 + x_0 y_1$.
   - **Lean 4 counterexample and formalization**: `Papers.arxiv_1710_05326.cartan_sign_free_disproof` in [`MuiInvariants.lean`](Papers/arxiv_1710_05326/MuiInvariants.lean), derived from `AlgebraicTopology.milnorOp_singleton_extGen_mul_witness` in `PaperLib.AlgebraicTopology.SteenrodAlgebra.MilnorAction` (holds for every odd prime $p \ne 2$ and $n \ge 2$).
   - **Adjusted formulations**: `AlgebraicTopology.milnorOp_mul_of_mem_exteriorPower` (full graded Koszul/shuffle-signed Cartan formula for arbitrary finite $S$) and `AlgebraicTopology.milnorOp_empty_mul` (the sign-free $S = \emptyset$ specialization used throughout Sections 2–3).

2. **Proposition 3.1 (`main.tex:166-168`): omitted digit bound $r < p$ in $\mathrm{St}^{(i, 0)} Q_{2, 1}$**
   - **Printed statement**: Sets $i = kp + r$ with $r \le k + 1 \le p$ without requiring $r < p$.
   - **Counterexample**: At $k = p - 1$ and $r = p$, one has $i = (p - 1)p + p = p^2 \ne p^2 - p$ and $p \le (p - 1) + 1 \le p$. The literal branch yields $(-1)^{p-1} \binom{p}{p} Q_{2,0}^p Q_{2,1}^0 = Q_{2,0}^p \ne 0$, whereas total-degree stability ($\deg Q_{2,1} = p^2 - p < p^2$) forces $\mathrm{St}^{(p^2, 0)} Q_{2,1} = 0$.
   - **Lean 4 counterexample and formalization**: `Papers.arxiv_1710_05326.stTwo_axis_left_Q21_disproof` in [`AxisActions.lean`](Papers/arxiv_1710_05326/AxisActions.lean) (holds for every prime $p$, including all odd primes).
   - **Formalization**: `Papers.arxiv_1710_05326.stTwo_axis_left_Q21` and `Papers.arxiv_1710_05326.stTwo_axis_left_Q21_of_eq`, restoring the base-$p$ digit condition $r < p$ (equivalently $i < p^2$ and $i \bmod p \le i / p + 1$).

3. **Theorem 3.3(iii) (`main.tex:188-193`; inductive step at `main.tex:262,267`): spurious binomial term in $\mathrm{St}^{(1, j)} Q_{2, 0}$**
   - **Printed statement**: Writes the inner bracket of the $\mathrm{St}^{(1, kp+r)} Q_{2,0}$ summand ($0 \le k, r < p$) as
     $$k \binom{k-1}{i}\binom{r+i+1}{i+1} - \binom{k-2}{i-1}\binom{r+i}{i+1}.$$
   - **Discrepancy & counterexample**: In the inductive step at `main.tex:262,267`, the binomial terms collapse cleanly to $(k+1)\binom{k}{i}\binom{r+i+2}{i+1}$ without the $-\binom{k-2}{i-1}\binom{r+i}{i+1}$ term. For any odd prime $p \ne 2$, evaluating at $j = 2p + 1 < p^2$ ($k = 2, r = 1$) makes the literal printed expression differ from $\mathrm{St}^{(1, 2p+1)} Q_{2, 0}$ by $-Q_{2, 0}^3 Q_{2, 1}^{2p+1} \ne 0$.
   - **Lean 4 counterexample and formalization**: `Papers.arxiv_1710_05326.th33_iii_disproof` in [`MainTheorem.lean`](Papers/arxiv_1710_05326/MainTheorem.lean) (with explicit odd-prime hypothesis `p ≠ 2`).
   - **Formalization**: `Papers.arxiv_1710_05326.th33_iii` and `Papers.arxiv_1710_05326.th33_iii_of_eq`, retaining solely the $k\binom{k-1}{i}\binom{r+i+1}{i+1}$ term.

4. **Theorem 3.3(v) (`main.tex:198-199`): off-by-one upper bound $0 \le k < p$ in $\mathrm{St}^{(k+1, kp)} Q_{2, 1}$**
   - **Printed statement**: Claims $\mathrm{St}^{(k+1, kp)} Q_{2, 1} = (-1)^k Q_{2, 0}^{k+1} Q_{2, 1}^{kp}$ for all $0 \le k < p$.
   - **Counterexample**: At $k = p - 1 < p$, the operation bidegree satisfies $(k + 1) + kp = p^2 > p^2 - p = \deg Q_{2, 1}$, so total-degree stability gives $\mathrm{St}^{(p, (p-1)p)} Q_{2, 1} = 0$, whereas $(-1)^{p-1} Q_{2, 0}^p Q_{2, 1}^{(p-1)p} \ne 0$.
   - **Lean 4 counterexample and formalization**: `Papers.arxiv_1710_05326.th33_v_disproof` in [`MainTheorem.lean`](Papers/arxiv_1710_05326/MainTheorem.lean) (holds for every prime $p$, including all odd primes).
   - **Boundary value & adjusted formulation**: `Papers.arxiv_1710_05326.th33_v_boundary` records $\mathrm{St}^{(p, (p-1)p)} Q_{2, 1} = 0$, and `Papers.arxiv_1710_05326.th33_v` proves the sharp bound $k + 1 < p$.

### Non-Substantive Typographical Notes

- In Definition 2.1 (`main.tex:96,98`), the last column of the determinant display prints $y_m^{p^{e_{k+1}}}, \dots, y_m^{p^{e_n}}$ instead of $y_n^{p^{e_{k+1}}}, \dots, y_n^{p^{e_n}}$.
- In Section 1 (`main.tex:63`), $\Gamma(St^{\Delta_1}, St^{\Delta_1}, \ldots)$ prints a repeated $\Delta_1$ superscript in place of $\Gamma(St^{\Delta_1}, St^{\Delta_2}, \ldots)$.

## Source & Attribution

- **Title**: *On the action of the Steenrod-Milnor operations on the invariants of the general linear groups*
- **Author(s)**: Nguyen Thai Hoa, Pham Thi Kim Minh, Nguyen Sum
- **Copyright**: Copyright © 2017 Nguyen Thai Hoa, Pham Thi Kim Minh, Nguyen Sum (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1710.05326 (`arXiv:1710.05326v1`); Quynhon University Journal of Science, Vol. 7, No. 3 (2013), 5-12
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

This formalization proves all compiled mathematical definitions, lemmas, propositions, and theorems of `main.tex` (`arXiv:1710.05326v1`) in Lean 4 **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero non-standard axioms.

Four printed statements in `main.tex` contain locally repairable sign, index-bound, or binomial-coefficient discrepancies (the Section 1 general Cartan formula, Proposition 3.1, Theorem 3.3(iii), and Theorem 3.3(v)). For each discrepancy, the formalization provides a standard-Lean-axioms disproof of the literal printed statement alongside adjusted formulations covering all valid cases; see `## Formalization Notes` for exact line citations and declarations.

The paper's standing assumption is an odd prime $p$ (`p ≠ 2`). Every positive identity and adjusted formulation is proved for all primes $p$, while `cartan_sign_free_disproof` (with `2 ≤ n`) and `th33_iii_disproof` retain `hp : p ≠ 2` explicitly (and `stTwo_axis_left_Q21_disproof` and `th33_v_disproof` hold for all primes including odd primes). Non-vacuity under the odd-prime assumption is checked concretely at $p = 3$ in `Papers.arxiv_1710_05326.th33_nonvacuity_p3` (and at `p = 3, n = 2` via `AlgebraicTopology.milnorOp_singleton_extGen_mul_witness`).

## Module Map & Source Correspondence

### Shared Canonical Foundations (Section 1 Background)

- `PaperLib.RingTheory.Invariant.MooreDeterminant`, `PaperLib.RingTheory.Invariant.Dickson`:
  canonical Moore determinants $L_n = \mathrm{mooreDetPoly}\ (\mathbb{Z}/p\mathbb{Z})\ n$ and Dickson invariants $Q_{n, s} = \mathrm{dicksonInvariant}\ (\mathbb{Z}/p\mathbb{Z})\ n\ s$ (`main.tex:44`).
- `PaperLib.AlgebraicTopology.SteenrodAlgebra.MilnorPolynomialAction`:
  pure-polynomial Steenrod-Milnor operations `AlgebraicTopology.milnorPolyOp`, Cartan product formula, total-degree stability, and $\mathrm{GL}_n$/$\mathrm{SL}_n$ equivariance (`main.tex:59-77`).
- `PaperLib.AlgebraicTopology.SteenrodAlgebra.MilnorAction`:
  the graded exterior-polynomial algebra `AlgebraicTopology.PolynomialExteriorAlgebra`, full Steenrod-Milnor operations `milnorOp p S R`, graded Koszul/shuffle-signed Cartan formula (`milnorOp_mul_of_mem_exteriorPower`), sign-free $S = \emptyset$ Cartan formula (`milnorOp_empty_mul`), odd-prime sign witness (`milnorOp_singleton_extGen_mul_witness`), and generator actions on $x_k, y_k$ (`main.tex:42, 46-77`, repairing the Section 1 Cartan sign omission at `main.tex:59-61`).
- `PaperLib.AlgebraicTopology.SteenrodAlgebra.MilnorEquivariance`:
  $\mathrm{GL}_n(\mathbb{F}_p)$ and $\mathrm{SL}_n(\mathbb{F}_p)$ actions on `PolynomialExteriorAlgebra` commuting with `milnorOp` (`main.tex:42, 77`).

### Paper Modules (`Papers.arxiv_1710_05326`)

- [`MuiInvariants.lean`](Papers/arxiv_1710_05326/MuiInvariants.lean) — **Section 1 Cartan formula (`main.tex:59-61`) & Section 2, Definition 2.1 (`main.tex:90-110`)**:
  - `cartan_sign_free_disproof`: refutation of the literal sign-free Section 1 Cartan formula on $P_n$ ($p \ne 2$, $n \ge 2$) when $S \ne \emptyset$.
  - `polyDet`, `polyDet_eq_mooreDetPoly`: polynomial determinants $[e_1, \dots, e_n]$ and Moore determinant identification.
  - `muiBracket`, `muiLeibnizDet`, `muiBracket_factorial_smul_eq_leibniz`, `generalLinearExtPolyAlgHom_muiBracket`, `specialLinearExtPolyAlgHom_muiBracket`: Mùi brackets $[k; e_{k+1}, \dots, e_n]$ for $0 \le k \le n$ and $\mathrm{GL}_n$/$\mathrm{SL}_n$ equivariance.
  - `dicksonUpperL`, `dicksonUpperL_zero` ($L_0 = 1$), `dicksonUpperL_self` ($L_{n,n} = L_n$), `mooreDetPoly_dvd_polyDet` ($L_n \mid [e_1,\dots,e_n]$), `dicksonUpperL_eq_dicksonInvariant_mul_mooreDetPoly` ($L_{n,s} = Q_{n,s} L_n$), `dicksonInvariant_eq_exactQuot`.
- [`TwoVarOperations.lean`](Papers/arxiv_1710_05326/TwoVarOperations.lean) — **Section 2, Lemma 2.2 (`main.tex:116-154`) & Cartan Inversions**:
  - `stTwo`, `stTwo_mul`, `stTwo_eq_zero_of_totalDegree_lt`: two-variable operations $\mathrm{St}^{(i,j)}$, Cartan formula, and stability.
  - `stTwo_mooreDetPoly`, `stTwo_dicksonUpperL_zero`, `stTwo_dicksonUpperL_one`: complete action tables of $\mathrm{St}^{(i,j)}$ on $L_2$, $L_{2,0}$, and $L_{2,1}$.
  - `stTwo_dicksonInvariant_zero_recurrence`, `stTwo_dicksonInvariant_one_recurrence` (and `_lt` specializations): Cartan inversion recurrences for $Q_{2,0}$ and $Q_{2,1}$.
- [`AxisActions.lean`](Papers/arxiv_1710_05326/AxisActions.lean) — **Section 3, Proposition 3.1 (`main.tex:162-170`) & Theorem 3.2 (`main.tex:172-178`)**:
  - `dicksonBasisTerm`, `dickson_binom_pow_eq`, shifting lemmas: alternating Dickson basis terms $(-1)^i Q_{2,0}^{(k-i)p} Q_{2,1}^{i(p+1)}$.
  - `stTwo_axis_left_Q20`, `stTwo_axis_left_Q20_of_eq`: Proposition 3.1 for $\mathrm{St}^{(i,0)} Q_{2,0}$.
  - `stTwo_axis_left_Q21_disproof`, `stTwo_axis_left_Q21`, `stTwo_axis_left_Q21_of_eq`: disproof of the omitted-$r<p$ literal statement and adjusted formulation for $\mathrm{St}^{(i,0)} Q_{2,1}$.
  - `stTwo_axis_right_Q2s`, `stTwo_axis_right_Q2s_of_eq`: Theorem 3.2 for $\mathrm{St}^{(0,j)} Q_{2,s}$ ($s \in \{0, 1\}$).
- [`MainTheorem.lean`](Papers/arxiv_1710_05326/MainTheorem.lean) — **Section 3, Theorem 3.3 (`main.tex:180-280`)**:
  - `th33_i`: part `(i)`, $\mathrm{St}^{(i, kp+r)} Q_{2,0} = 0$ for $0 \le k < i < p$, $0 \le r < p$.
  - `th33_ii`: part `(ii)`, $\mathrm{St}^{(i, ip)} Q_{2,0} = (-1)^i Q_{2,0}^{i+1} Q_{2,1}^{ip}$ for $0 \le i < p$.
  - `th33_iii_disproof`, `th33_iii`, `th33_iii_of_eq`: part `(iii)` disproof (for odd $p$) and adjusted formulation for $\mathrm{St}^{(1, j)} Q_{2,0}$.
  - `th33_iv`: part `(iv)`, $\mathrm{St}^{(i, kp+r)} Q_{2,1} = 0$ for $k + 1 < i < p$, $0 \le r < p$.
  - `th33_v_disproof`, `th33_v_boundary`, `th33_v`: part `(v)` disproof at $k = p - 1$, boundary evaluation $\mathrm{St}^{(p, (p-1)p)} Q_{2,1} = 0$, and adjusted formulation for $k + 1 < p$.
  - `th33_vi`, `th33_vi_of_eq`: part `(vi)`, complete formula for $\mathrm{St}^{(1, j)} Q_{2,1}$.
  - `th33_nonvacuity_p3`: joint odd-prime non-vacuity check at $p = 3$.
