# Construction of Toeplitz Matrices for Univalent Functions Associated with a $q$-Derivative Operator

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Nanjundan Magesh, Şahsene Altınkaya, and Sibel Yalçın**,
*"Construction of Toeplitz Matrices whose elements are the coefficients of univalent functions
associated with $q$-derivative operator"*, `arXiv:1708.03600v1` (2017).

## Formalization Notes

The notes below record statement discrepancies identified while formalizing Nanjundan Magesh,
Şahsene Altınkaya, and Sibel Yalçın, *"Construction of Toeplitz Matrices whose elements are the
coefficients of univalent functions associated with $q$-derivative operator"*
(`arXiv:1708.03600v1`, `main.tex`). Each item below is accompanied
by a compiling counterexample on genuine analytic functions satisfying every standing assumption of
the paper ($0 < q < 1$, $p \in \mathcal{P}$, $f \in R(q)$), together with the corresponding sharp
amended statement proved under standard Lean axioms.

---

### 1. Section 2, Lemma 2.2 (`main.tex` lines 220–231)

- **Printed statement (`arXiv:1708.03600v1`)**: For every $p(z) = 1 + \sum_{n=1}^\infty p_n z^n$ in
  the Carathéodory class $\mathcal{P}$, there exist $x, z \in \mathbb{C}$ with $|x| \le 1$ and
  $|z| \le 1$ such that
  $$2 p_2 = p_1^2 + x(4 - p_1^2), \qquad
    4 p_3 = p_1^3 + 2(4 - p_1^2) p_1 x - p_1(4 - p_1^2) x^2 + 2(4 - p_1^2)(1 - |x|^2) z.$$
- **Mathematical note**: In Libera and Złotkiewicz (*Proc. Amer. Math. Soc.* **85** (1982),
  225–230), this unconjugated form is stated after rotating the unit disc so that $p_1 \in [0, 2]$
  (in particular $\mathrm{Im}(p_1) = 0$, where $|p_1|^2 = p_1^2$ and $\overline{p_1} = p_1$). For
  an unrestricted Carathéodory function $p \in \mathcal{P}$ with $\mathrm{Im}(p_1) \ne 0$, the
  Schur / Carathéodory–Toeplitz parameterization carries $4 - |p_1|^2$ in place of $4 - p_1^2$ and
  $\overline{p_1}$ in place of $p_1$ on the $x^2$ term. Without $\mathrm{Im}(p_1) = 0$, the
  printed pair of equations need not admit witnesses with $|x| \le 1$ and $|z| \le 1$: for the
  rational Carathéodory function $p = p_2(-1/2 + i/4, -1; \cdot) \in \mathcal{P}$
  (`Complex.caratheodoryExtremalTwo (-1 / 2 + I / 4) (-1)`), one has $p_1 = -1 + \frac{i}{2}$,
  $p_2 = -1 - \frac{i}{2}$, and $p_3 = 2$, so $4 - p_1^2 = \frac{13}{4} + i \ne 0$ uniquely
  determines $x$ with $|x| < 1$ and forces $|z| = \frac{11}{8} > 1$.
- **Counterexample in Lean**:
  `Papers.arxiv_1708_03600.exists_isNormalizedCaratheodory_not_unconjugated_taylorCoeff_repr` and
  `Papers.arxiv_1708_03600.not_forall_isNormalizedCaratheodory_unconjugated_taylorCoeff_repr`
  (`Papers/arxiv_1708_03600/OrderTwoToeplitz.lean`), backed by
  `Complex.not_forall_isNormalizedCaratheodory_unconjugated_liberaZlotkiewicz`
  (`PaperLib/Analysis/UnivalentFunctions/CaratheodorySchur.lean`).
- **Amended statements in Lean**:
  - Unconditional Hermitian Schur representation across all $p \in \mathcal{P}$:
    `Papers.arxiv_1708_03600.exists_taylorCoeff_two_three_repr_of_isNormalizedCaratheodory`
    (`Papers/arxiv_1708_03600/OrderTwoToeplitz.lean`).
  - Specialization under `(taylorCoeff p 1).im = 0` matching the printed formula:
    `Papers.arxiv_1708_03600.exists_taylorCoeff_two_three_repr_of_im_zero`
    (`Papers/arxiv_1708_03600/OrderTwoToeplitz.lean`).

---

### 2. Section 3, Theorem 3.1 (`main.tex` lines 253–313): Sharp Bound for $|T_2(2)|$

- **Printed statement (`arXiv:1708.03600v1`)**: For $0 < q < 1$ and $f \in R(q)$,
  $$|T_2(2)| \le \frac{4 q^2 (q^2 + 2q + 2)}{(1 + 2q + 2q^2 + q^3)^2}
    = \frac{4}{(1 + q)^2} - \frac{4}{(1 + q + q^2)^2}.$$
- **Mathematical note**: Following a widespread convention from Hankel-determinant proofs (where
  $H_2(1) = a_3 - a_2^2$ has homogeneous rotational weight), lines 291–292 assume without loss of
  generality that $p_1 \in [0, 2]$; in addition, lines 305–312 drop the positive term
  $4 / [3]_q^2$ when evaluating $F(1)$ on $[0, 2]$. Under a disc rotation
  $f_\theta(z) = e^{-i\theta} f(e^{i\theta} z) \in R(q)$, one has $a_n(f_\theta) = e^{i(n-1)\theta}
  a_n(f)$, so $T_2(2)(f_\theta) = e^{2i\theta} a_2^2 - e^{4i\theta} a_3^2$ is not rotationally
  invariant in modulus. Taking $f_q \in R(q)$ (`Papers.arxiv_1708_03600.qBoundedTurningExtremal q`)
  defined by $(D_q f_q)(z) = \frac{1 + i z}{1 - i z}$ gives $a_2 = \frac{2i}{1 + q}$ and
  $a_3 = -\frac{2}{1 + q + q^2}$, so $a_2^2$ and $-a_3^2$ have the same sign and
  $$|T_2(2)(f_q)| = \frac{4}{(1 + q)^2} + \frac{4}{(1 + q + q^2)^2}
    = \frac{4(2 + 4q + 4q^2 + 2q^3 + q^4)}{(1 + 2q + 2q^2 + q^3)^2},$$
  exceeding the printed bound by $\frac{8}{(1 + q + q^2)^2} > 0$ for every $0 < q < 1$.
- **Counterexample in Lean**:
  `Papers.arxiv_1708_03600.gt_printed_bound_two_two_qBoundedTurningExtremal` and
  `Papers.arxiv_1708_03600.not_forall_isQBoundedTurning_norm_symmetricToeplitzDet_two_two_le_printed`
  (`Papers/arxiv_1708_03600/OrderTwoToeplitz.lean`).
- **Sharp amended theorem and attainment in Lean**:
  `Papers.arxiv_1708_03600.IsQBoundedTurning.norm_symmetricToeplitzDet_two_two_le`,
  `Papers.arxiv_1708_03600.IsQBoundedTurning.norm_symmetricToeplitzDet_two_two_le_div`, and
  `Papers.arxiv_1708_03600.norm_symmetricToeplitzDet_two_two_qBoundedTurningExtremal`
  (`Papers/arxiv_1708_03600/OrderTwoToeplitz.lean`).

---

### 3. Section 3, Theorem 3.2 (`main.tex` lines 315–361): Sharp Bound for $|T_2(3)|$

- **Printed statement (`arXiv:1708.03600v1`)**: Theorem 3.2 (lines 318–319) states
  $$|T_2(3)| \le \frac{16 q^2}{(1 + q + q^2 + q^3)(1 + q + q^2)^2},$$
  while the end of its proof (line 359) concludes $|a_4^2 - a_3^2| \le \frac{4}{(1 + q + q^2)^2}$.
- **Mathematical note**: Line 318–319 appears to transcribe the right-hand side of Theorem 3.3,
  and the proof's reduction to $p_1 \in [0, 2]$ again omits non-invariant phases between
  $a_3^2$ and $a_4^2$ (as well as cross-terms in $|a_4|^2$). For the extremal function
  $f_q \in R(q)$ (`Papers.arxiv_1708_03600.qBoundedTurningExtremal q`), $a_3 = -\frac{2}{1 + q + q^2}$
  and $a_4 = -\frac{2i}{1 + q + q^2 + q^3}$ yield
  $$|T_2(3)(f_q)| = \frac{4}{(1 + q + q^2)^2} + \frac{4}{(1 + q + q^2 + q^3)^2},$$
  which strictly exceeds both the theorem statement's bound and the line-359 bound for every
  $0 < q < 1$.
- **Counterexamples in Lean**:
  `Papers.arxiv_1708_03600.gt_printed_bound_two_three_qBoundedTurningExtremal`,
  `Papers.arxiv_1708_03600.not_forall_isQBoundedTurning_norm_symmetricToeplitzDet_two_three_le_printed`,
  `Papers.arxiv_1708_03600.gt_proof_bound_two_three_qBoundedTurningExtremal`, and
  `Papers.arxiv_1708_03600.not_forall_isQBoundedTurning_norm_symmetricToeplitzDet_two_three_le_proof_bound`
  (`Papers/arxiv_1708_03600/OrderTwoToeplitz.lean`).
- **Sharp amended theorem and attainment in Lean**:
  `Papers.arxiv_1708_03600.IsQBoundedTurning.norm_symmetricToeplitzDet_two_three_le` and
  `Papers.arxiv_1708_03600.norm_symmetricToeplitzDet_two_three_qBoundedTurningExtremal`
  (`Papers/arxiv_1708_03600/OrderTwoToeplitz.lean`).

---

### 4. Section 3, Equations `(3.5)`–`(3.6)` and Theorem 3.3 (`main.tex` lines 363–398): Sharp Bound for $|T_3(2)|$

- **Printed statements (`arXiv:1708.03600v1`)**: For $0 < q < 1$ and $f \in R(q)$,
  $$|a_2 - a_4| \le \frac{2 q^2}{1 + q + q^2 + q^3} \quad (3.5), \qquad
    |a_2^2 - 2 a_3^2 + a_2 a_4| \le \frac{8}{(1 + q + q^2)^2} \quad (3.6),$$
  and consequently
  $$|T_3(2)| \le \frac{16 q^2}{(1 + q + q^2 + q^3)(1 + q + q^2)^2}.$$
- **Mathematical note**: Because $T_3(2) = (a_2 - a_4)(a_2^2 - 2 a_3^2 + a_2 a_4)$ is not
  invariant in modulus under rotations $a_n \mapsto e^{i(n-1)\theta} a_n$, restricting to
  $p_1 \in [0, 2]$ (together with a sign drop on the $(p - 2)P$ term in line 377) underestimates
  both factors. On $f_q \in R(q)$ (`Papers.arxiv_1708_03600.qBoundedTurningExtremal q`),
  $a_2 = \frac{2i}{[2]_q}$, $a_3 = -\frac{2}{[3]_q}$, and $a_4 = -\frac{2i}{[4]_q}$ simultaneously
  attain the sharp maxima of both factors across $R(q)$:
  $$|a_2 - a_4| \le \frac{2}{1 + q} + \frac{2}{1 + q + q^2 + q^3},$$
  $$|a_2^2 - 2 a_3^2 + a_2 a_4| \le \frac{4}{(1 + q)^2} + \frac{8}{(1 + q + q^2)^2}
    - \frac{4}{(1 + q)(1 + q + q^2 + q^3)},$$
  and their product gives the sharp bound on $|T_3(2)|$, strictly exceeding the printed bounds for
  every $0 < q < 1$.
- **Counterexamples in Lean**:
  `Papers.arxiv_1708_03600.gt_printed_bound_two_sub_four_qBoundedTurningExtremal`,
  `Papers.arxiv_1708_03600.not_forall_isQBoundedTurning_norm_taylorCoeff_two_sub_four_le_printed`,
  `Papers.arxiv_1708_03600.gt_printed_bound_quadFactor_three_two_qBoundedTurningExtremal`,
  `Papers.arxiv_1708_03600.not_forall_isQBoundedTurning_norm_quadFactor_three_two_le_printed`,
  `Papers.arxiv_1708_03600.gt_printed_bound_three_two_qBoundedTurningExtremal`, and
  `Papers.arxiv_1708_03600.not_forall_isQBoundedTurning_norm_symmetricToeplitzDet_three_two_le_printed`
  (`Papers/arxiv_1708_03600/OrderThreeToeplitz.lean`).
- **Sharp amended theorems and attainment in Lean**:
  `Papers.arxiv_1708_03600.IsQBoundedTurning.norm_taylorCoeff_two_sub_four_le`,
  `Papers.arxiv_1708_03600.IsQBoundedTurning.norm_quadFactor_three_two_le`,
  `Papers.arxiv_1708_03600.IsQBoundedTurning.norm_symmetricToeplitzDet_three_two_le`,
  `Papers.arxiv_1708_03600.norm_taylorCoeff_two_sub_four_qBoundedTurningExtremal`,
  `Papers.arxiv_1708_03600.norm_quadFactor_three_two_qBoundedTurningExtremal`, and
  `Papers.arxiv_1708_03600.norm_symmetricToeplitzDet_three_two_qBoundedTurningExtremal`
  (`Papers/arxiv_1708_03600/OrderThreeToeplitz.lean`).

---

### 5. Section 3, Theorem 3.4 (`main.tex` lines 400–434): Sharp Bound for $|T_3(1)|$

- **Printed statement (`arXiv:1708.03600v1`)**: For $0 < q < 1$ and $f \in R(q)$,
  $$|T_3(1)| \le 1 + \frac{4}{(1 + q + q^2)^2}.$$
- **Mathematical note**: Under the real-$a_2$ restriction $\mathrm{Im}(a_2) = 0$ (equivalently
  $\mathrm{Im}(p_1) = 0$), the printed bound $1 + 4 / (1 + q + q^2)^2$ holds (maximized at
  $p_1 = 0$, $p_2 = \pm 2i$ rather than $p_1 = 2$). Across the full rotation-invariant class
  $R(q)$, however, $T_3(1) = 1 + 2 a_2^2(a_3 - 1) - a_3^2$ is not rotationally invariant in
  modulus: on $f_q \in R(q)$ (`Papers.arxiv_1708_03600.qBoundedTurningExtremal q`),
  $a_2 = \frac{2i}{1 + q}$ and $a_3 = -\frac{2}{1 + q + q^2}$ yield
  $$|T_3(1)(f_q)| = 1 + \frac{8}{(1 + q)^2} + \frac{16}{(1 + q)^2(1 + q + q^2)}
    - \frac{4}{(1 + q + q^2)^2},$$
  which is the sharp global maximum over $R(q)$ and strictly exceeds $1 + 4 / (1 + q + q^2)^2$ for
  every $0 < q < 1$.
- **Counterexample in Lean**:
  `Papers.arxiv_1708_03600.gt_printed_bound_three_one_qBoundedTurningExtremal` and
  `Papers.arxiv_1708_03600.not_forall_isQBoundedTurning_norm_symmetricToeplitzDet_three_one_le_printed`
  (`Papers/arxiv_1708_03600/OrderThreeToeplitz.lean`).
- **Sharp amended theorem, real-$a_2$ specialization, and attainment in Lean**:
  `Papers.arxiv_1708_03600.IsQBoundedTurning.norm_symmetricToeplitzDet_three_one_le`,
  `Papers.arxiv_1708_03600.IsQBoundedTurning.norm_symmetricToeplitzDet_three_one_le_of_im_zero`, and
  `Papers.arxiv_1708_03600.norm_symmetricToeplitzDet_three_one_qBoundedTurningExtremal`
  (`Papers/arxiv_1708_03600/OrderThreeToeplitz.lean`).

---

### Minor Typographical Note (Section 1, `main.tex` lines 159–163)

In the illustrative display on lines 159–163, $T_2(2)$ is printed with $a_2$ in all four entries
instead of $a_3$ on the off-diagonal. Both the general definition of $T_q(n)$ on lines 147–154 and
the Section 3 expansion $|T_2(2)| = |a_3^2 - a_2^2|$ on line 279 place $a_3$ on the off-diagonal,
which is what `Papers.arxiv_1708_03600.symmetricToeplitzMatrix` and
`Papers.arxiv_1708_03600.symmetricToeplitzDet_two_two` produce.

## Source & Attribution

- **Title**: Construction of Toeplitz Matrices whose elements are the coefficients of univalent
  functions associated with $q$-derivative operator
- **Authors**: Nanjundan Magesh, Şahsene Altınkaya, Sibel Yalçın
- **Source**: <https://arxiv.org/abs/1708.03600> (`arXiv:1708.03600v1`, submitted 2017-08-11)
- **Public-Domain Dedication**: Dedicated to the public domain by the authors (2017) under CC0 1.0
  Universal
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication
  (<https://creativecommons.org/publicdomain/zero/1.0/>; legal code:
  <https://creativecommons.org/publicdomain/zero/1.0/legalcode>)
- **Disclaimer of Warranties**: The source preprint is provided "as-is", without warranties or
  conditions of any kind, per Section 4(b) of CC0 1.0 Universal
  (<https://creativecommons.org/publicdomain/zero/1.0/legalcode>).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_1708_03600/` and this
  `README.md` are an AI-generated formalization adapted from `arXiv:1708.03600v1` (including formal
  repairs and sharpness proofs documented in `## Formalization Notes`). No endorsement by or
  affiliation with the original authors is implied.

## Scope

Every definition, preliminary lemma, and main symmetric Toeplitz determinant inequality from
`arXiv:1708.03600v1` is formalized on holomorphic functions over `Metric.ball (0 : ℂ) 1` and proved
under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom
axioms, megatheorems, or conditional conjecture hypotheses.

Where the preprint's Section 3 reductions restrict to $p_1 \in [0, 2]$ for functionals that are not
rotationally invariant in modulus (a well-known subtlety in the symmetric Toeplitz determinant
literature; see `## Formalization Notes`), this formalization proves:

1. **Exact sharp bounds over the full class $R(q)$** ($0 < q < 1$) for $|T_2(2)|$, $|T_2(3)|$,
   $|T_3(2)|$ (together with its linear and quadratic factors $|a_2 - a_4|$ and
   $|a_2^2 - 2 a_3^2 + a_2 a_4|$), and $|T_3(1)|$:
   $$|T_2(2)| \le \frac{4}{(1 + q)^2} + \frac{4}{(1 + q + q^2)^2},$$
   $$|T_2(3)| \le \frac{4}{(1 + q + q^2)^2} + \frac{4}{(1 + q + q^2 + q^3)^2},$$
   $$|T_3(2)| \le \left(\frac{2}{1 + q} + \frac{2}{1 + q + q^2 + q^3}\right)
     \left(\frac{4}{(1 + q)^2} + \frac{8}{(1 + q + q^2)^2}
       - \frac{4}{(1 + q)(1 + q + q^2 + q^3)}\right),$$
   $$|T_3(1)| \le 1 + \frac{8}{(1 + q)^2} + \frac{16}{(1 + q)^2(1 + q + q^2)}
     - \frac{4}{(1 + q + q^2)^2}.$$
2. **Simultaneous equality attainment** across all four amended inequalities on the explicit
   analytic function $f_q(z) = z + \sum_{n=2}^\infty \frac{2 i^{n-1}}{[n]_q} z^n \in R(q)$
   (`Papers.arxiv_1708_03600.qBoundedTurningExtremal q`), whose Jackson $q$-derivative is the
   rotated Cayley map $(D_q f_q)(z) = \frac{1 + i z}{1 - i z} \in \mathcal{P}$.
3. **Real-coefficient specializations** matching the printed unconjugated Carathéodory
   representation when $\mathrm{Im}(p_1) = 0$ and the printed $|T_3(1)|$ bound
   $1 + 4 / (1 + q + q^2)^2$ when $\mathrm{Im}(a_2) = 0$, alongside compiling counterexamples
   showing that the unrestricted printed bounds are exceeded on $R(q)$ for every $0 < q < 1$.

## Module Mapping

| Source Section (`arXiv:1708.03600v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| General third-order Carathéodory–Schur parameterization | `PaperLib/Analysis/UnivalentFunctions/CaratheodorySchur.lean` | `Complex.IsNormalizedCaratheodory.exists_coeff_one_two_three_repr`, `Complex.IsNormalizedCaratheodory.exists_liberaZlotkiewicz_repr`, `Complex.IsNormalizedCaratheodory.exists_liberaZlotkiewicz_repr_of_im_zero` |
| Section 1: $\mathcal{A}$, $\mathcal{S}$, $RT$, $[n]_q$, $D_q f$, $\lim_{q \to 1^-} D_q f$, $T_m(n)$ | `Papers/arxiv_1708_03600/Defs.lean` | `Papers.arxiv_1708_03600.taylorCoeff`, `Papers.arxiv_1708_03600.hasSum_taylorCoeff_shift_two_of_isNormalizedAnalytic`, `Papers.arxiv_1708_03600.tendsto_qDeriv_nhdsLT_one`, `Papers.arxiv_1708_03600.hasSum_qDeriv_of_isNormalizedAnalytic`, `Papers.arxiv_1708_03600.symmetricToeplitzMatrix`, `Papers.arxiv_1708_03600.symmetricToeplitzDet` |
| Section 2: Carathéodory class $\mathcal{P}$, Lemma 2.1, Definition 2.3 ($R(q)$), $\lim_{q \to 1^-} R(q) = RT$ | `Papers/arxiv_1708_03600/Defs.lean` | `Papers.arxiv_1708_03600.isNormalizedCaratheodory_iff_re_pos`, `Papers.arxiv_1708_03600.norm_taylorCoeff_le_two_of_isNormalizedCaratheodory`, `Papers.arxiv_1708_03600.norm_taylorCoeff_two_sub_half_sq_le_of_isNormalizedCaratheodory`, `Papers.arxiv_1708_03600.IsQBoundedTurning`, `Papers.arxiv_1708_03600.setOf_tendsto_qDeriv_re_pos_eq_noshiroWarschawski`, `Papers.arxiv_1708_03600.qBoundedTurningExtremal` |
| Section 2, Lemma 2.2 & Section 3, Theorems 3.1–3.2 ($|T_2(2)|$, $|T_2(3)|$) | `Papers/arxiv_1708_03600/OrderTwoToeplitz.lean` | `Papers.arxiv_1708_03600.exists_taylorCoeff_two_three_repr_of_isNormalizedCaratheodory`, `Papers.arxiv_1708_03600.IsQBoundedTurning.norm_symmetricToeplitzDet_two_two_le`, `Papers.arxiv_1708_03600.IsQBoundedTurning.norm_symmetricToeplitzDet_two_three_le` |
| Section 3, Eqs. `(3.5)`–`(3.6)` & Theorems 3.3–3.4 ($|T_3(2)|$, $|T_3(1)|$) | `Papers/arxiv_1708_03600/OrderThreeToeplitz.lean` | `Papers.arxiv_1708_03600.IsQBoundedTurning.norm_taylorCoeff_two_sub_four_le`, `Papers.arxiv_1708_03600.IsQBoundedTurning.norm_quadFactor_three_two_le`, `Papers.arxiv_1708_03600.IsQBoundedTurning.norm_symmetricToeplitzDet_three_two_le`, `Papers.arxiv_1708_03600.IsQBoundedTurning.norm_symmetricToeplitzDet_three_one_le`, `Papers.arxiv_1708_03600.IsQBoundedTurning.norm_symmetricToeplitzDet_three_one_le_of_im_zero` |
