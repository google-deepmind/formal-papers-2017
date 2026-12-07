# Special Numbers, Special Quaternions and Special Symbol Elements (`arXiv:1712.01941v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Diana Savin, *Special numbers, special quaternions and special symbol
elements* (`arXiv:1712.01941v1`), verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

**Source**: Diana Savin, *Special numbers, special quaternions and special symbol elements*,
`arXiv:1712.01941v1` (https://arxiv.org/abs/1712.01941, submitted 5 December 2017).

While formalizing `arXiv:1712.01941v1` in Lean 4, we encountered several typographical slips and
statement discrepancies in the compiled preprint. Below we document each item factually alongside
its Lean counterexample on canonical carriers satisfying the paper's standing assumptions and the
corresponding amended theorem proved in `Papers/arxiv_1712_01941/`.

---

### 1. Proposition 2.1 (`main.tex`, lines 132–136) — Extra factor of `m` in `y = 2 m a b`

- **Compiled statement (`arXiv:1712.01941v1`)**: For a fixed positive integer $m$, Proposition 2.1
  states that the Diophantine equation $x^2 + m y^2 = z^2$ has infinitely many integer solutions
  given by $x = a^2 - m b^2$, $y = 2 m a b$, $z = a^2 + m b^2$ for $a, b \in \mathbb{Z}$.
- **Note**: Expanding $(a^2 + m b^2)^2 - (a^2 - m b^2)^2 = 4 m a^2 b^2 = m (2 a b)^2$ shows
  that the printed expression $y = 2 m a b$ carries an extra factor of $m$ whenever $m > 1$ and
  $a b \neq 0$. At $m = 2$, $a = 1$, $b = 1$, $(a^2 - m b^2)^2 + m (2 m a b)^2 = 33 \neq 9 =
  (a^2 + m b^2)^2$.
- **Lean counterexample**: `Papers.arxiv_1712_01941.prop_2_1_printed_formula_counterexample` in
  `Papers/arxiv_1712_01941/Preliminaries.lean`.
- **Amended formalization**: `Papers.arxiv_1712_01941.prop_2_1_parametrization` proves the
  identity $(a^2 - m b^2)^2 + m (2 a b)^2 = (a^2 + m b^2)^2$ with $y = 2 a b$, and
  `Papers.arxiv_1712_01941.prop_2_1` proves that the solution set of $x^2 + m y^2 = z^2$ in
  $\mathbb{Z}^3$ is infinite (matching the qualitative conclusion used in Proposition 3.4 (viii)).

---

### 2. Proposition 3.2 (ii) (`main.tex`, line 324 vs. line 340) — Sign exponent `(-1)^n` vs. `(-1)^{n - 1}`

- **Compiled statement (`arXiv:1712.01941v1`)**: Line 324 states
  $b_{n + 1} b_{n - 1} - b_n^2 = (-1)^n (l^2 + 4)$ for all $n \in \mathbb{N}^*$, whereas the final
  step of the paper's own proof on line 340 computes $(-1)^{n - 1} (l^2 + 4)$ (matching the Lucas
  identity $l_{n + 1} l_{n - 1} - l_n^2 = 5 (-1)^{n - 1}$ recalled on line 308 for $l = 1$).
- **Note**: Because $l^2 + 4 > 0$, the two signs disagree for every $l \in \mathbb{N}^*$ and
  $n \in \mathbb{N}^*$. At $l = 1$, $n = 1$, $b_2 b_0 - b_1^2 = 3 \cdot 2 - 1^2 = 5 \neq -5 =
  (-1)^1 (1^2 + 4)$.
- **Lean counterexample**: `Papers.arxiv_1712_01941.prop_3_2_ii_printed_sign_counterexample` in
  `Papers/arxiv_1712_01941/Sequences.lean`.
- **Amended formalization**: `Papers.arxiv_1712_01941.prop_3_2_ii` proves
  $b_{n + 1} b_{n - 1} - b_n^2 = (-1)^{n - 1} (l^2 + 4)$ for all $n \ge 1$.

---

### 3. Proposition 3.3 (iii)–(iv) (`main.tex`, lines 347–348) — Omitted `Odd l` hypothesis

- **Compiled statement (`arXiv:1712.01941v1`)**: Under the Section 3 standing assumption that $l$ is
  a nonzero natural number (line 162, with even $l$ treated in part (i) and odd $l$ assumed in part
  (ii)), parts (iii) and (iv) state without repeating `Odd l` that $n \equiv 0 \pmod{6}$ implies
  $b_{n - 1} b_{n + 1} \equiv 3 \pmod{4}$ and $n \equiv 3 \pmod{6}$ implies
  $b_{n - 1} b_{n + 1} \equiv 1 \pmod{4}$.
- **Note**: When $l$ is a nonzero even natural number (such as the Pell-Lucas case $l = 2$),
  Proposition 3.3 (i) shows that every $b_k$ is even, so $b_{n - 1} b_{n + 1} \equiv 0 \pmod{4}$
  for all $n \ge 1$. Note that Proposition 3.4 (ix) (line 371) and Case 1 of the proof of
  Proposition 3.4 (x) (line 408) explicitly include the assumption that $l$ is odd when applying
  parts (iii) and (iv).
- **Lean counterexamples**: `Papers.arxiv_1712_01941.prop_3_3_iii_even_counterexample`
  ($l = 2, n = 6$) and `Papers.arxiv_1712_01941.prop_3_3_iv_even_counterexample` ($l = 2, n = 3$)
  in `Papers/arxiv_1712_01941/Sequences.lean`.
- **Amended formalization**: `Papers.arxiv_1712_01941.prop_3_3_iii` and
  `Papers.arxiv_1712_01941.prop_3_3_iv` establish both congruences under `Odd l`.

---

### 4. Companion Remark in Proof of Proposition 3.4 (vii) (`main.tex`, lines 394–397) — Index `n = 1`

- **Compiled text (`arXiv:1712.01941v1`)**: Following the proof of Proposition 3.4 (vii), lines
  394–397 note that $\mathbb{H}_{\mathbb{Q}}(-1, -f_{n + 1} f_{n - 1})$,
  $\mathbb{H}_{\mathbb{Q}}(-1, -a_{n + 1} a_{n - 1})$, and
  $\mathbb{H}_{\mathbb{Q}}(-1, -l_{n + 1} l_{n - 1})$ are division algebras for all
  $n \in \mathbb{N}^*$.
- **Note**: Because $f_0 = a_0 = 0$ (unlike $b_0 = l_0 = 2$), at $n = 1$ the second parameter
  $-f_2 f_0 = -a_2 a_0 = 0$ vanishes; the resulting degenerate algebra
  $\mathbb{H}_{\mathbb{Q}}(-1, 0)$ has $e_3^2 = 0$ (in the basis $\{1, e_2, e_3, e_4\}$ of
  `main.tex`, line 390) and is neither a generalized quaternion algebra
  with nonzero parameters nor a division ring.
- **Lean counterexamples**:
  `Papers.arxiv_1712_01941.prop_3_4_vii_seqA_one_counterexample` and
  `Papers.arxiv_1712_01941.prop_3_4_vii_fib_one_counterexample` in
  `Papers/arxiv_1712_01941/SpecialQuaternions.lean`.
- **Amended formalization**: `Papers.arxiv_1712_01941.prop_3_4_vii_seqA` ($l \neq 0$, $n \ge 2$)
  and `Papers.arxiv_1712_01941.prop_3_4_vii_fib` ($n \ge 2$) prove the division-algebra property
  for all $n \ge 2$, while `Papers.arxiv_1712_01941.prop_3_4_vii_lucas` ($n \ge 1$) holds for all
  $n \in \mathbb{N}^*$.

---

### 5. Remark 3.7 (`main.tex`, lines 502–526) — Positive-characteristic fields

- **Compiled statement (`arXiv:1712.01941v1`)**: Over a field $K$ containing a primitive $3$-rd root
  of unity $\epsilon$ (compare Section 1, line 102, allowing $\mathrm{char}(K) \nmid 3$), Remark 3.7
  states that for $p, q \in \mathbb{Z}$, the symbol element $\mathbb{U}_n^{p, q} \in
  \left(\frac{\alpha_1, \alpha_2}{K, \epsilon}\right)$ vanishes if and only if $p = q = 0$.
- **Note**: Over a field of positive characteristic $r \nmid 3$ containing a primitive cube
  root of unity — for example $K = \mathbb{F}_7$ with $\epsilon = 2$, $\alpha_1 = \alpha_2 = 1$, and
  $l = 1$ — any integer parameters $(p, q)$ divisible by $r$ (such as $p = 7, q = 0$) cast to $0$ in
  $K$, giving $\mathbb{U}_n^{7, 0} = 0$ while $p \neq 0$ in $\mathbb{Z}$.
- **Lean counterexample**: `Papers.arxiv_1712_01941.remark_3_7_pos_char_counterexample` in
  `Papers/arxiv_1712_01941/SpecialSymbolElements.lean`.
- **Amended formalization**: `Papers.arxiv_1712_01941.symbolElem_eq_zero_iff_cast` proves over
  any field $K$ with primitive cube root $\epsilon$ that $\mathbb{U}_n^{p, q} = 0$ if and only if
  $(p : K) + 2 (q : K) = 0$ and $(q : K) (l : K) = 0$; `Papers.arxiv_1712_01941.remark_3_7`
  deduces $\mathbb{U}_n^{p, q} = 0 \iff p = 0 \wedge q = 0$ whenever $\mathrm{char}(K) = 0$ and
  $l \neq 0$.

---

### 6. Propositions 3.8 and 3.9 (`main.tex`, lines 530–651) — Structure of `M_1`, `M_2` and orders

- **Compiled statements (`arXiv:1712.01941v1`)**:
  - Proposition 3.8 defines
    $$M_1 = \left\{\sum_{i = 1}^n (l^2 + 4) U_{n_i}^{p_i, q_i} \;\middle|\;
      n \in \mathbb{N}^*,\; p_i, q_i \in \mathbb{Z}\right\} \cup \{1\}$$
    and states that $M_1$ is an order of $\mathbb{H}_{\mathbb{Q}}(\alpha, \beta)$ for
    $\alpha, \beta \in \mathbb{Q}^*$ and $l \in \mathbb{N}^*$.
  - Proposition 3.9 defines the analogous set
    $$M_2 = \left\{\sum_{i = 1}^n (l^2 + 4) \mathbb{U}_{n_i}^{p_i, q_i} \;\middle|\;
      n \in \mathbb{N}^*,\; p_i, q_i \in \mathbb{Z}\right\} \cup \{1\}$$
    and states that $M_2$ is an order (and free $\mathbb{Z}$-submodule of rank $9$, lines 552 and
    566) of the degree-$3$ symbol algebra $A = \left(\frac{\alpha_1, \alpha_2}{K, \epsilon}\right)$.
    In addition, in the scalar expansion of $(l^2 + 4) u_n^{p, q} \cdot (l^2 + 4) u_m^{p', q'}$ on
    line 619 (and lines 638–640), the sign $(-1)^n$ from line 604 is transcribed as $(-1)^{n - 1}$.
- **Discrepancies**:
  1. *Set union with $\{1\}$*: Every element of the non-unital sum set $S_1$ (resp. $S_2$ in
     characteristic zero) has scalar coordinate divisible in $\mathbb{Z}$ by $l^2 + 4 \ge 5$, so
     $1 \in M_1$ while $1 + 1 = 2 \notin M_1$ (and likewise $1 + 1 \notin M_2$).
  2. *Rank and $\mathbb{Q}$-/$K$-span*: Because every sequence $(u_k^{p, q})_{k \ge 0}$ satisfies the
     same second-order recurrence $u_{k + 2}^{p, q} = l u_{k + 1}^{p, q} + u_k^{p, q}$, every
     $U_n^{p, q}$ is a $\mathbb{Z}$-linear combination of $U_0^{1, 0}$ and $U_1^{1, 0}$, and every
     $\mathbb{U}_n^{p, q}$ is a $\mathbb{Z}$-linear combination of $\mathbb{U}_0^{1, 0}$ and
     $\mathbb{U}_1^{1, 0}$. Thus $S_1$ and $S_2$ (in characteristic zero) are free
     $\mathbb{Z}$-submodules of rank $2$ rather than $4$ or $9$, while
     $\dim_{\mathbb{Q}} \mathrm{span}_{\mathbb{Q}}(M_1) = 3 < 4$ and
     $\dim_K \mathrm{span}_K(M_2) \le 3 < 9 = \dim_K A$. Consequently, no subalgebra contained in
     $\mathrm{span}_{\mathbb{Q}}(M_1)$ or $\mathrm{span}_K(M_2)$ can span the ambient algebra.
  3. *Non-commutative multiplication and integrality*: Quaternion and symbol multiplication mix
     coordinates across basis vectors using $\alpha, \beta \in \mathbb{Q}^*$ (or
     $\alpha_1, \alpha_2, \epsilon \in K^*$). Even in $\mathbb{H}_{\mathbb{Q}}(-1, -1)$ at $l = 1$,
     $(5 U_0^{1, 0})(5 U_1^{1, 0}) = -75 + 50 i + 50 j + 25 k \notin
     \mathrm{span}_{\mathbb{Q}}(M_1)$. Moreover, when passing to the generated
     $\mathbb{Z}$-subalgebra $\mathbb{Z}[M_1]$, non-integral parameters (e.g. $\alpha = 1/2,
     \beta = 1, l = 1$) violate integrality over $\mathbb{Z}$, and on the locus $l^2 \alpha + \beta
     = 1$ (e.g. $\alpha = 2, \beta = -1, l = 1$) even $\mathbb{Z}[M_1]$ spans only a $3$-dimensional
     $\mathbb{Q}$-subalgebra.
- **Lean counterexamples**:
  - `one_mem_setM1_and_two_notMem_setM1`, `finrank_submoduleS1`, `finrank_span_rat_setM1`,
    `span_rat_setM1_ne_top`, `not_isOrder_of_le_span_setM1`, `hamilton_mul_notMem_span_setM1`,
    `prop_3_8_degenerate_not_isOrder`, and `prop_3_8_nonintegral_not_isOrder` in
    `Papers/arxiv_1712_01941/SpecialQuaternions.lean`.
  - `seqU_scaled_mul_line619_sign_counterexample` in `Papers/arxiv_1712_01941/Sequences.lean`.
  - `one_mem_setM2_and_two_notMem_setM2`, `finrank_submoduleS2`, `finrank_span_setM2_le_three`,
    `span_setM2_ne_top`, `not_isOrder_of_le_span_setM2`, and
    `cyclotomic3_symbolAlgebra_order_witness` in
    `Papers/arxiv_1712_01941/SpecialSymbolElements.lean`.
- **Amended formalization**:
  - *Scalar product expansion*: `seqU_scaled_mul_expansion` and `setM3_mul_mem` prove the exact
    $6$-term identity (with $(-1)^n$ on the third and fourth summands) and multiplicative closure of
    $M_3 = (l^2 + 4)\mathbb{Z}$.
  - *Quaternion orders (Proposition 3.8)*: For the generated $\mathbb{Z}$-subalgebra
    $\mathbb{Z}[M_1]$ (`adjoinM1 α β l`), `prop_3_8_repaired_iff` proves that $\mathbb{Z}[M_1]$ is a
    $\mathbb{Z}$-order (`TauCeti.IntegralOrder.IsOrder ℚ`) in $\mathbb{H}_{\mathbb{Q}}(\alpha,
    \beta)$ if and only if $l^2 \alpha + \beta \neq 1$ and the three scalar combinations
    $(l^2 + 4)^2(\beta - l^2 \alpha \beta)$, $(l^2 + 4)^2(\alpha + l^2 \beta - (l^2 + 1)^2 \alpha
    \beta)$, and $2(l^2 + 4)^2(l \beta - l(l^2 + 1)\alpha\beta)$ lie in $\mathbb{Z}$. For integral
    parameters $\alpha, \beta \in \mathbb{Z}$, this reduces to $l^2 \alpha + \beta \neq 1$
    (`prop_3_8_repaired_int`), holding unconditionally on $\mathbb{H}_{\mathbb{Q}}(-1, -1)$
    (`prop_3_8_hamilton_isOrder`).
  - *Degree-$3$ symbol-algebra orders (Proposition 3.9)*: Over any integral domain $R \subseteq K$
    in characteristic zero containing elements mapping to $\alpha_1, \alpha_2, \epsilon$, the
    $(l^2 + 4)$-scaled monomial $R$-subalgebra `scaledMonomialOrder` contains $M_2$ and forms an
    $R$-order in $A$ (`prop_3_9_repaired_monomial_isOrder`, instantiated concretely over
    $\mathbb{Z}[\omega] \subseteq \mathbb{Q}(\omega)$ in `cyclotomic3_symbolAlgebra_order_witness`),
    while over Noetherian $R$ the generated $R$-subalgebra `adjoinM2` is an $R$-order if and only if
    its $K$-span equals $A$ (`prop_3_9_repaired_adjoin_iff`).

## Source & Attribution

- **Title**: *Special numbers, special quaternions and special symbol elements*
- **Author(s)**: Diana Savin
- **Copyright**: Copyright © 2017 Diana Savin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1712.01941 (`arXiv:1712.01941v1`); arXiv math.RA (2017)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every definition, remark, proposition, and theorem in Sections 1, 2, and 3 of `arXiv:1712.01941v1`
is formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero
external axioms or conditional hypotheses, inside `namespace Papers.arxiv_1712_01941`:

- **Algebraic carriers**: Generalized quaternion algebras $\mathbb{H}_K(\alpha, \beta)$ are modeled
  on `QuaternionAlgebra K α β` (`ℍ[K, α, β]`), degree-$n$ cyclic symbol algebras
  $\left(\frac{a, b}{K, \xi}\right)$ on `Algebra.CyclicSymbolAlgebra n a b ξ`, and orders in
  finite-dimensional algebras on `TauCeti.IntegralOrder.IsOrder`.
- **Statement discrepancies and repairs**: Several typographical and structural discrepancies in
  `arXiv:1712.01941v1` — an extra factor of $m$ in the displayed parametrization of Proposition 2.1,
  the exponent $(-1)^n$ versus $(-1)^{n - 1}$ in Proposition 3.2 (ii), the omitted `Odd l`
  assumption in Proposition 3.3 (iii)–(iv), the $n = 1$ index boundary in a remark inside the proof
  of Proposition 3.4 (vii), the characteristic-zero requirement in Remark 3.7, and the additive,
  multiplicative, and rank properties of the sets $M_1$ and $M_2$ in Propositions 3.8 and 3.9 — are
  accompanied by compiling counterexamples and sharp amended theorems; see `## Formalization Notes`.

## Module Overview

| Paper section (`arXiv:1712.01941v1`) | Lean module | Main results formalized |
|:--- |:--- |:--- |
| Sections 1–2 (`main.tex`, lines 71–155) | `Papers/arxiv_1712_01941/Preliminaries.lean` | Quaternion conjugation, trace, and reduced norm; symbol-algebra relations, dimension $n^2$, central simplicity, non-commutativity, and $n = 2$ quaternion isomorphism; Proposition 2.1 (`prop_2_1`, `prop_2_1_parametrization`), Theorem 2.2 (`thm_2_2`), Proposition 2.3 (`prop_2_3`), Remark 2.4 (`remark_2_4`), and Proposition 2.5 (`prop_2_5`). |
| Section 3 (`main.tex`, lines 162–351, 419–442, 555–648) | `Papers/arxiv_1712_01941/Sequences.lean` | Sequences $(a_n)$ (`seqA`) and $(b_n)$ (`seqB`), Fibonacci/Lucas specializations, Binet's formulas (`binet_seqA`, `binet_seqB`), Proposition 3.1 (`prop_3_1_i`–`prop_3_1_vii`), Cassini identities and Proposition 3.2 (`prop_3_2_i`, `prop_3_2_ii`), Proposition 3.3 (`prop_3_3_i`–`prop_3_3_iv`), bilateral extension `seqAZ`, $(l, 1, p + 2q, q l)$-numbers `seqU`, Remark 3.5 (`remark_3_5`), and the $6$-term product identity `seqU_scaled_mul_expansion` for $M_3$. |
| Section 3 (`main.tex`, lines 352–418, 443–501, 530–539) | `Papers/arxiv_1712_01941/SpecialQuaternions.lean` | Proposition 3.4 (`prop_3_4_i`–`prop_3_4_xi`, companion division algebras, and split witness `prop_3_4_x_witness`), $(l, 1, p + 2q, q l)$-quaternions `quatU`, Remark 3.6 (`remark_3_6`), rank/closure analysis of $M_1$, and the necessary-and-sufficient order theorem `prop_3_8_repaired_iff` (`prop_3_8_repaired_int`, `prop_3_8_hamilton_isOrder`). |
| Section 3 (`main.tex`, lines 502–651) | `Papers/arxiv_1712_01941/SpecialSymbolElements.lean` | Degree-$3$ basis `symbolBasis3`, symbol elements `symbolElem`, `fibSymbolElem`, and `lucasSymbolElem`, Remark 3.7 (`symbolElem_eq_zero_iff_cast`, `remark_3_7`), rank/closure analysis of $M_2$, scaled monomial $R$-orders (`scaledMonomialOrder`, `prop_3_9_repaired_monomial_isOrder`), adjoin criterion `prop_3_9_repaired_adjoin_iff`, and cyclotomic witness `cyclotomic3_symbolAlgebra_order_witness`. |
