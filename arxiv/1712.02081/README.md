# Constacyclic Codes over $\mathbb{F}_{2^{m}}+u\mathbb{F}_{2^{m}}$ and Quantum CSS Codes (`arXiv:1712.02081v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yongsheng Tang, Ting Yao, Shixin Zhu, and Xiaoshan Kai, *"A family of constacyclic codes over $\mathbb{F}_{2^{m}}+u\mathbb{F}_{2^{m}}$ and its application to quantum codes"* (`arXiv:1712.02081v2`, `main.tex`), compiled under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero additional axioms.

All formalizable definitions, algebraic characterizations, propositions, theorems, corollaries, and computational examples in Sections 2–6 are formalized and proved in `namespace Papers.arxiv_1712_02081` over canonical shared carriers (`DualNumber F`, `GaloisField 2 2`, `TauCeti.LinearCode`, `TauCeti.IsConstacyclicCode`, `TauCeti.IsCyclicCode`, `TauCeti.IsQuasiCyclicCode`, `TauCeti.CSSCode`). Four statement discrepancies found during formalization (the maximal ideal notation in Section 2, the additive group exponent of standard-form codes in Section 2, the omitted $R$-linearity assumption in Theorem 5.1, and a missing `+ u` in the constant term of the 5th factor of $x^{85} - (1 + u)$ in Example 6.6) are formally disproved by explicit counterexample theorems under standard Lean axioms and sharply repaired in [Formalization Notes](#formalization-notes). Section 1 (literature introduction), Section 7 (prose conclusion and future directions), and the optimality comparisons against external code tables (Refs. [17], [19], [25] in Examples 5.5 and 6.6) carry no internal theorems.

## Source & Attribution

- **Title**: *A family of constacyclic codes over $\mathbb{F}_{2^{m}}+u\mathbb{F}_{2^{m}}$ and its application to quantum codes*
- **Author(s)**: Yongsheng Tang, Ting Yao, Shixin Zhu, Xiaoshan Kai
- **Copyright**: Copyright © 2017–2018 Yongsheng Tang, Ting Yao, Shixin Zhu, Xiaoshan Kai (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1712.02081 (`arXiv:1712.02081v2`, submitted 2017-12-06, revised 2018-07-10); arXiv cs.IT (2017)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

- [Basic.lean](Papers/arxiv_1712_02081/Basic.lean) — Arithmetic of $R = \mathbb{F}_{2^m} + u\mathbb{F}_{2^m}$ (`DualNumber F`), `onePlusU`, trace orthogonal bases (`Definition 3.1`), Lee weight and Lee distance (`Definition 3.2`), Gray map `grayMap` / `grayImage`, and the Lee-to-Hamming isometry (`Proposition 3.3`).
- [GeneratorForm.lean](Papers/arxiv_1712_02081/GeneratorForm.lean) — Local ring structure and residue field (`main.tex:170–173`), permutation equivalence to standard-form generator matrices (`main.tex:185–192`), exact cardinality `2^(2 m k₁ + m k₂)` and module freeness iff `k₂ = 0` (`main.tex:193–195`), and statement-discrepancy disproofs for `main.tex:171` and `main.tex:193–194`.
- [ConstacyclicGray.lean](Papers/arxiv_1712_02081/ConstacyclicGray.lean) — Gray-map intertwining `grayMap_constacyclicShift` (`Proposition 4.1`), quasi-cyclic characterization (`Theorem 4.2`, `Corollary 4.3`), and polynomial-quotient ideal characterizations of cyclic and `(1 + u)`-constacyclic codes (`isCyclicCode_iff_quotient_ideal`, `isConstacyclicCode_iff_quotient_ideal`, `Section 2`).
- [OddLengthCyclic.lean](Papers/arxiv_1712_02081/OddLengthCyclic.lean) — Odd-length ring isomorphism `oddLengthMuRingEquiv`, coordinate map `barMuEquiv`, `Theorem 5.1` (for linear codes, plus nonlinear counterexample `exists_nonlinear_cyclicCode_not_constacyclic`), Nechaev permutation `nechaevPerm` (`Definition 5.2`), `Theorem 5.3`, and `Corollary 5.4`.
- [FieldF4.lean](Papers/arxiv_1712_02081/FieldF4.lean) — Shared setup $\mathbb{F}_4 = \{0, 1, \omega, \omega^2\}$ (`F4 := GaloisField 2 2`) and trace orthogonal basis `basisF4 = {ω, ω^2}`.
- [Example55Length3.lean](Papers/arxiv_1712_02081/Example55Length3.lean) & [Example55.lean](Papers/arxiv_1712_02081/Example55.lean) — `Example 5.5` explicit factorizations and binary Gray-image parameters `[12, 2, 8]_2`, `[12, 6, 4]_2` ($n = 3$), and `[20, 12, 4]_2` ($n = 5$).
- [ReciprocalPoly.lean](Papers/arxiv_1712_02081/ReciprocalPoly.lean) — Reciprocal polynomials `reciprocalPoly`, `constacyclicPolyCode`, and the odd-length twist isomorphism `oddTwistAlgEquiv` / `twistMonic` / `oddTwistQuotEquiv`.
- [PolyDualCRT.lean](Papers/arxiv_1712_02081/PolyDualCRT.lean), [CyclicDualCRT.lean](Papers/arxiv_1712_02081/CyclicDualCRT.lean), & [CyclicGenPolys.lean](Papers/arxiv_1712_02081/CyclicGenPolys.lean) — Projection maps `(fstPoly, sndPoly)`, separability of $X^n - 1$ for odd $n$, Hensel uniqueness, CRT decomposition of $(R[X]/(X^n - 1))$, and canonical generator triples `(f₀, g₀, h₀)` for odd-length cyclic codes over $R$ (cited from Ref. [4] in Section 6).
- [ConstacyclicDual.lean](Papers/arxiv_1712_02081/ConstacyclicDual.lean) — Existence, uniqueness, cardinality, and Euclidean dual generator triple for odd-length `(1 + u)`-constacyclic codes (`Theorem 6.1`).
- [DualContaining.lean](Papers/arxiv_1712_02081/DualContaining.lean) — Dual-containing criterion $C^\perp \subseteq C \iff f \mid g^*$ (`Theorem 6.2`) and cyclic-code specialization (`main.tex:617–618`).
- [QuantumCSS.lean](Papers/arxiv_1712_02081/QuantumCSS.lean) — Binary CSS construction (`Theorem 6.3`), Gray image duality and quasi-cyclicity (`Theorem 6.4`), CSS quantum codes from `f ∣ g*` (`Theorem 6.5`), and minimum-distance witness theorem.
- [Example66Poly.lean](Papers/arxiv_1712_02081/Example66Poly.lean) & [Example66MinDist.lean](Papers/arxiv_1712_02081/Example66MinDist.lean) — Computable polynomial arithmetic over $\mathbb{F}_4$ and $\mathbb{F}_4 + u\mathbb{F}_4$, Horner divisibility, Lee-to-Hamming bounds, and cyclic-gap meet-in-the-middle distance verification.
- [Example66Length85.lean](Papers/arxiv_1712_02081/Example66Length85.lean) — `Example 6.6` ($n = 85$): $X^{85} - 1$ factorization, disproof of the printed $X^{85} - (1 + u)$ factorization at `main.tex:711` and repaired factorization, `[85, 4^154, 5]` constacyclic code, and `[[340, 276, 5]]_2` quantum CSS code.
- [Example66Length93.lean](Papers/arxiv_1712_02081/Example66Length93.lean) — `Example 6.6` ($n = 93$): $X^{93} - 1$ and $X^{93} - (1 + u)$ factorizations, `[93, 4^164 * 2^10, 5]` constacyclic code, and `[[372, 304, 5]]_2` quantum CSS code.

## Source Correspondence

| Source Item (`main.tex`) | Primary Declarations (`Papers.arxiv_1712_02081.*`) | Module |
| :--- | :--- | :--- |
| Sec. 2: local ring & units (`170–173`) | `isLocalRing_dualNumber`, `isUnit_dualNumber_iff`, `maximalIdeal_dualNumber_eq_span_eps`, `dualNumberResidueFieldEquiv`, `maximalIdeal_dualNumber_ne_pair` | `GeneratorForm.lean` |
| Sec. 2: standard form, size, freeness (`185–195`) | `standardGenMatrix`, `standardGenCode`, `exists_isPermutationEquivalent_standardGenCode`, `natCard_standardGenCode`, `module_free_standardGenCode_iff`, `not_nonempty_addEquiv_zmod_four_pow` | `GeneratorForm.lean` |
| Sec. 2: polynomial shift (`197–210`) | `mem_constacyclic_iff_poly_shift_mem`, `isCyclicCode_iff_quotient_ideal`, `isConstacyclicCode_iff_quotient_ideal`, `isConstacyclicCode_unit_iff_quotient_ideal` | `ConstacyclicGray.lean` |
| Def. 3.1, Def. 3.2, Prop. 3.3 (`223–293`) | `IsTraceOrthogonalBasis`, `leeWeight`, `leeDist`, `leeMinDist`, `grayMap`, `grayImage`, `hammingNorm_grayMap`, `hammingDist_grayMap`, `hammingMinDist_grayImage` | `Basic.lean` |
| Prop. 4.1, Thm. 4.2, Cor. 4.3 (`308–370`) | `grayMap_constacyclicShift`, `isConstacyclicCode_iff_isQuasiCyclicCode_grayImage`, `grayImage_constacyclicCode_properties` | `ConstacyclicGray.lean` |
| Thm. 5.1, Def. 5.2, Thm. 5.3, Cor. 5.4 (`379–475`) | `oddLengthMuRingEquiv`, `barMuEquiv`, `isCyclicCode_iff_isConstacyclicCode_barMuImage`, `exists_nonlinear_cyclicCode_not_constacyclic`, `nechaevPerm`, `grayMap_barMuEquiv`, `isPermutationEquivalent_grayImage_cyclicCode`, `isQuasiCyclicCode_grayImage_barMuImage` | `OddLengthCyclic.lean` |
| Ex. 5.5 (`479–518`) | `finrank_grayImage_example55Code{1,2,3}`, `hammingMinDist_grayImage_example55Code{1,2,3}` | `Example55Length3.lean`, `Example55.lean` |
| Thm. 6.1 (`553–562`) | `existsUnique_constacyclic_genPolys_and_dual`, `constacyclicPolyCode_natCard_and_dual` | `ConstacyclicDual.lean` |
| Thm. 6.2 & Remark (`568–618`) | `euclideanDual_le_iff_dvd_reciprocal`, `cyclicCode_euclideanDual_le_iff_dvd_reciprocal` | `DualContaining.lean` |
| Thm. 6.3, Thm. 6.4, Thm. 6.5 (`623–690`) | `cssCode_of_euclideanDual_le`, `cssCode_of_euclideanDual_le_self`, `grayImage_euclideanDual_eq`, `dualContaining_quasiCyclic_grayImage`, `cssCode_of_constacyclic_dvd_reciprocal` | `QuantumCSS.lean` |
| Ex. 6.6 (`695–760`) | `printed_X_pow_85_sub_onePlusU_ne`, `repaired_X_pow_85_sub_onePlusU_eq`, `natCard_ex85Code`, `leeMinDist_ex85Code`, `exists_cssCode_ex85`, `factorization_X_pow_93_sub_onePlusU_DN`, `natCard_ex93Code`, `leeMinDist_ex93Code`, `exists_cssCode_ex93` | `Example66Length85.lean`, `Example66Length93.lean` |

## Verification

```bash
lake build
```

## Formalization Notes

All items below refer to the compiled source `main.tex` (`arXiv:1712.02081v2`). Every formal discrepancy listed in Section 1 is accompanied by a compiling disproof theorem (under standard Lean axioms `propext`, `Classical.choice`, `Quot.sound`) and a sharp repair proved inside `Papers.arxiv_1712_02081`.

### 1. Statement Discrepancies

### 1.1 Maximal ideal of $\mathbb{F}_{2^m} + u\mathbb{F}_{2^m}$ (`main.tex:171`)

- **Source text (`main.tex:170–171`, Section 2)**: *"Then $R$ is a local ring with a maximal ideal given by $\{0, u\}$"*
- **Discrepancy**: For $m = 1$, $u\mathbb{F}_2 = \{0, u\}$ has two elements, whereas for $m \ge 2$ the unique maximal ideal of $R = \mathbb{F}_{2^m} + u\mathbb{F}_{2^m}$ is $u\mathbb{F}_{2^m} = \{u b \mid b \in \mathbb{F}_{2^m}\}$, which has $2^m > 2$ elements (for example, $u \omega \notin \{0, u\}$ over $\mathbb{F}_4$).
- **Lean disproofs** ([GeneratorForm.lean](Papers/arxiv_1712_02081/GeneratorForm.lean)):
  - `Papers.arxiv_1712_02081.exists_mem_maximalIdeal_dualNumber_ne_zero_ne_eps`: for any finite field $F$ with $2 < |F|$, there exists $z \in \mathfrak{m}_R$ with $z \neq 0$ and $z \neq u$.
  - `Papers.arxiv_1712_02081.maximalIdeal_dualNumber_ne_pair`: $\mathfrak{m}_R \neq \{0, u\}$ as subsets of `DualNumber F` whenever $2 < |F|$.
  - `Papers.arxiv_1712_02081.exists_mem_maximalIdeal_dualNumber_F4_ne_zero_ne_eps`: explicit witness `TrivSqZeroExt.inr omegaF4` in `DualNumber F4`.
- **Repair**: `Papers.arxiv_1712_02081.maximalIdeal_dualNumber_eq_span_eps` and `mem_maximalIdeal_dualNumber_iff` establish $\mathfrak{m}_R = \langle u \rangle = \{a + u b \mid a = 0\}$ for every field $F$.

### 1.2 Additive group structure of standard-form linear codes (`main.tex:193–194`)

- **Source text (`main.tex:193–195`, Section 2)**: *"Then $C$ is an abelian group of type $(4^m)^{k_1}(2^m)^{k_2}$, $C$ contains $2^{2mk_1 + mk_2}$ codewords, and $C$ is a free $R$-module if and only if $k_2 = 0$."*
- **Discrepancy**: Over $R = \mathbb{F}_{2^m} + u\mathbb{F}_{2^m}$, addition in both components has characteristic $2$: $2(a + u b) = (a + a) + u(b + b) = 0$. Consequently, every linear code $C \subseteq R^n$ satisfies $2x = 0$ for all $x \in C$, so $(C, +)$ is an elementary abelian $2$-group $(\mathbb{Z}/2\mathbb{Z})^{2mk_1 + mk_2}$ rather than $(\mathbb{Z}/4^m\mathbb{Z})^{k_1} \times (\mathbb{Z}/2^m\mathbb{Z})^{k_2}$ (which contains elements of additive order $4^m \ge 4$ when $k_1 \ge 1, m \ge 1$). The paper appears to mean the cardinality decomposition $(4^m)^{k_1}(2^m)^{k_2}$ (or the $\mathbb{Z}_4$-coding convention written by analogy), while the cardinality $2^{2mk_1+mk_2}$ and the freeness criterion $k_2 = 0$ are true.
- **Lean disproofs** ([GeneratorForm.lean](Papers/arxiv_1712_02081/GeneratorForm.lean)):
  - `Papers.arxiv_1712_02081.two_nsmul_standardGenCode_eq_zero`: `2 • x = 0` for every `x ∈ standardGenCode A B D`.
  - `Papers.arxiv_1712_02081.not_exists_addOrderOf_four_pow`: for $m \ge 1$, `standardGenCode A B D` has no element of additive order $4^m$.
  - `Papers.arxiv_1712_02081.not_nonempty_addEquiv_zmod_four_pow`: for $k_1 \ge 1$ and $m \ge 1$, `standardGenCode A B D` is not additively isomorphic to $(\mathbb{Z}/4^m\mathbb{Z})^{k_1} \times (\mathbb{Z}/2^m\mathbb{Z})^{k_2}$.
- **Repair**: `Papers.arxiv_1712_02081.standardGenCode_linearEquiv`, `natCard_standardGenCode`, and `module_free_standardGenCode_iff` prove the exact $R$-module structure $(R)^{k_1} \times (R/uR)^{k_2}$, the cardinality $2^{2mk_1 + mk_2}$, and freeness iff $k_2 = 0$.

### 1.3 Linearity assumption in Theorem 5.1 (`main.tex:399–401`)

- **Source text (`main.tex:399–401`, Section 5, Theorem 5.1)**: *"The set $C \subseteq R^n$ is a cyclic code if and only if $\bar{\mu}(C)$ is a $(1+u)$-constacyclic code."*
- **Discrepancy**: In Section 2 (`main.tex:176`), a code is defined as an arbitrary nonempty subset of $R^n$, and the paper writes *"set $C \subseteq R^n$"* in Theorem 5.1. Because $\bar{\mu}(\sigma(\mathbf{c})) = (1+u)^{-1}\nu(\bar{\mu}(\mathbf{c})) = (1+u)\nu(\bar{\mu}(\mathbf{c}))$ introduces the scalar factor $1 + u$, closing $\bar{\mu}(C)$ under $\nu$ requires scaling invariance and fails for general nonlinear cyclic subsets.
- **Lean disproof** ([OddLengthCyclic.lean](Papers/arxiv_1712_02081/OddLengthCyclic.lean)):
  - `Papers.arxiv_1712_02081.exists_nonlinear_cyclicCode_not_constacyclic`: for $F = \mathbb{F}_2$ (`ZMod 2`) and $n = 3$, the 3-element standard basis set $S = \{(1,0,0), (0,1,0), (0,0,1)\}$ is invariant under the cyclic shift $\sigma$, whereas $\bar{\mu}(S) = \{(1,0,0), (0,1+u,0), (0,0,1)\}$ is not invariant under the $(1+u)$-constacyclic shift $\nu$.
- **Repair**: `Papers.arxiv_1712_02081.isCyclicCode_iff_isConstacyclicCode_barMuImage` proves Theorem 5.1 for $R$-linear codes (`TauCeti.LinearCode (DualNumber F) (Fin n)`), and Section 2's polynomial-ideal characterizations (`isCyclicCode_iff_quotient_ideal` and `isConstacyclicCode_iff_quotient_ideal` in [ConstacyclicGray.lean](Papers/arxiv_1712_02081/ConstacyclicGray.lean)) likewise take a linear code.

### 1.4 Constant term of the 5th factor of $x^{85} - (1 + u)$ (`main.tex:711`, Example 6.6)

- **Source text (`main.tex:710–720`, Section 6, Example 6.6)**: The 5th factor in the 23-factor display for $x^{85} - (1 + u)$ over $\mathbb{F}_4 + u\mathbb{F}_4$ at `main.tex:711` is printed as `((1+u)x^4 + \omega x^3 + (1+u)\omega^2 x^2 + 1)`.
- **Discrepancy**: Its constant term is printed as $1$ instead of $1 + u$ (from applying $(1+u)\mu$ where $\mu : x \mapsto (1+u)x$ to the 13th factor $x^4 + \omega x^3 + \omega^2 x^2 + 1$ of $x^{85} - 1$ at `main.tex:703`, where the $x$ term is absent and $(1+u)^4 = 1$, leaving $(1+u)x^4 + \omega x^3 + (1+u)\omega^2 x^2 + 1 + u$; each of the 23 factors in `main.tex:710–720` is written as $(1+u)\mu(p_i(x))$, monic in degree $1$ and $(1+u)$-scaled monic in degrees $2$ and $4$, whose product equals $(1+u)^{23}\mu(x^{85}-1) = x^{85} - (1+u)$, except for this missing $+ u$ in the 5th factor's constant term).
- **Lean disproof** ([Example66Length85.lean](Papers/arxiv_1712_02081/Example66Length85.lean)):
  - `Papers.arxiv_1712_02081.printed_X_pow_85_sub_onePlusU_ne`: proves that the product of the 23 printed factors in `factors85DNPrinted` does not equal $X^{85} - (1 + u)$.
- **Repair**: `Papers.arxiv_1712_02081.repaired_X_pow_85_sub_onePlusU_eq` verifies that replacing the 5th factor's constant term `1` by `1 + u` gives the exact 23-factorization of $X^{85} - (1 + u)$, and the downstream generator polynomial $f_{85}(X)$ (the product of the 4th and 8th factors of `factors85DNRepaired`, while the corrected 5th factor enters the cofactor $g_{85}(X)$), dual-containing property $f_{85} \mid g_{85}^*$, `[85, 4^{154}, 5]` code parameters, and `[[340, 276, 5]]_2` quantum CSS code (`exists_cssCode_ex85`) all hold as stated.

### 2. Minor Proof and Typesetting Notes

These typographical details do not affect the truth of the paper's statements and are corrected silently in the corresponding proofs:

- **`main.tex:427` (Definition 5.2)**: The cycle notation $(\langle 1\rangle, \langle n+1\rangle)\cdots(\langle n-2\rangle, \langle 2n-2\rangle)$ assumes $n \ge 3$ (for $n = 1$, $\tau$ is the identity permutation). `nechaevBlockPerm` and `nechaevPerm` in [OddLengthCyclic.lean](Papers/arxiv_1712_02081/OddLengthCyclic.lean) swap $\langle i\rangle$ and $\langle n+i\rangle$ for odd $i < n$, uniformly covering all odd $n \ge 1$.
- **`main.tex:581, 584, 591, 599–612` (Theorem 6.2 proof)**: The quotient polynomials $a(x), l(x), k(x), s(x), t(x)$ lie in $R[x]$ rather than $\mathbb{F}_{2^m}[x]$; line `584` writes $-f^*(x)g^*(x)h^*(x)a(x)$ (equal in characteristic $2$); and line `611` writes $m(x)$ for $k(x)$ before returning to $k(x)$ on line `612`. [DualContaining.lean](Papers/arxiv_1712_02081/DualContaining.lean) gives a complete proof over $R[X]$.
- **`main.tex:648` (Theorem 6.4 proof)**: The $u$-component of $c_1 \cdot c_2 = 0$ is printed as $r_1 q_1 + r_2 q_2 = 0$ instead of $r_1 q_2 + q_1 r_2 = 0$; [QuantumCSS.lean](Papers/arxiv_1712_02081/QuantumCSS.lean) uses the exact $(r_1 + u q_1)(r_2 + u q_2)$ expansion.
- **`main.tex:725, 755` (Example 6.6)**: Missing grouping parentheses around $x^n - (1 + u)$ and $f(x) h(x)$ in $g(x) = x^n - (1+u) / f(x)h(x)$; the formalized `g85` and `g93` divide $X^n - (1 + u)$ by $f(X)h(X)$.
- **`main.tex:735, 739` (Example 6.6, $n = 93$)**: Double opening parenthesis `((x^5 + \omega^2 x^3 + \omega^2)` at line `735` and `w^2` instead of `\omega^2` at line `739` in the display of $x^{93} - 1$. `factors93F4` in [Example66Length93.lean](Papers/arxiv_1712_02081/Example66Length93.lean) confirms the 21 factors multiply to $X^{93} - 1$.
