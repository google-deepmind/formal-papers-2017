# On the Generation of Pythagorean Triples and Representation of Integers as a Difference of Two Squares (`arXiv:1711.02379v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Emil Asmaryan**, *On the Generation of Pythagorean Triples and Representation of Integers as a Difference of Two Squares* (`arXiv:1711.02379v1`).

## Formalization Notes

- **Section 3.2 (`Emil_Asmaryan.tex`, line 304), remark after equation (18)**: The paper writes
  *"Note that $N_p$ always includes the triple, obtained by $d_i = 1$."* For odd $n > 1$ and for
  even $n$ with $4 \mid n$, the $d_i = 1$ triple is indeed primitive. For even $n \equiv 2 \pmod{4}$
  (i.e., $n / 2$ odd, such as $n = 6$), equation (18) gives $N_p = 0$, while the $d_i = 1$ triple
  $(n, (n/2)^2 - 1, (n/2)^2 + 1)$ (e.g., $(6, 8, 10)$) has all even entries and is non-primitive.
  Accordingly, `evenTripleOfDivisor_one_mem_primitive` and `even_max_mem_primitiveTriplesOfLeg`
  include the explicit divisibility hypothesis `4 ∣ n`, matching equation (18).
- **Minor typesetting slips in the LaTeX source (`Emil_Asmaryan.tex`)**: All other mathematical
  statements, counting formulas, divisor bijections, real/irrational Euclidean parametrizations,
  and worked numerical examples in Emil Asmaryan, *On the Generation of Pythagorean Triples and
  Representation of Integers as a Difference of Two Squares* (`arXiv:1711.02379v1`,
  `Emil_Asmaryan.tex`) hold as stated. Minor typographical slips in the compiled LaTeX source
  (`2m + l \equiv d` for `2m + 1 \equiv d` on line 173, `p_j^{2s_r}` for `p_r^{2s_r}` in equation
  (16) on line 277, and `2(kl)^2 + n^2` for `(2kl)^2 + n^2` in the unnumbered recall of equation
  (2) on line 386) are standard typesetting slips whose intended formulas are immediate from the
  adjacent equations and derivations.

## Source & Attribution

- **Title**: *On the Generation of Pythagorean Triples and Representation of Integers as a Difference of Two Squares*
- **Author(s)**: Emil Asmaryan (Institute of Radiophysics and Electronics, Armenian National Academy of Sciences)
- **Copyright**: Copyright © 2017 Emil Asmaryan (retained under CC BY 4.0)
- **Source**: [https://arxiv.org/abs/1711.02379](https://arxiv.org/abs/1711.02379) (`arXiv:1711.02379v1`, submitted 2017-11-07; `arXiv math.NT (2017)`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (full legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_1711_02379/*.lean`) and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint (`arXiv:1711.02379v1`). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, intermediate steps, bijections, counting formulas, and worked examples in `arXiv:1711.02379v1` are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external axiomatized megatheorems and no unproven conjecture hypotheses.

For an integer leg $n > 2$:

1. **All Pythagorean triples with given leg $n$ (Sections 1–2)**: Explicit bijections between positive integer solutions $(n, y, z)$ to $n^2 + y^2 = z^2$ (`triplesOfLeg n`) and divisors $d < n$ of $n^2$ when $n$ is odd (`oddDivisorTripleEquiv`), respectively divisors $d < n/2$ of $(n/2)^2$ when $n$ is even (`evenDivisorTripleEquiv`). Exact prime-factorization formulas $N_{tr} = \frac{1}{2}\bigl(\prod_j (2s_j + 1) - 1\bigr)$ (`card_triplesOfLeg_of_odd_factorization`, `card_triplesOfLeg_of_even_factorization`), maximal and minimal $(y, z)$ bounds achieved at $d = 1$ and $d = d_{\max}$, and the worked $n = 120$ example ($N_d = 45$, $N_{tr} = 22$, $N_p = 4$, and $6$ integer Euclid pairs).
2. **Primitive Pythagorean triples with given leg $n$ (Section 3)**: Characterization of primitive triples (`primitiveTriplesOfLeg n`, built on `IsPosPrimitive` and Mathlib's `PythagoreanTriple`) via unitary divisors (`unitaryDivisors`, built on `TauCeti.Nat.IsExactDivisor`) of $n^2$ below $n$ for odd $n > 1$ (`oddUnitaryPrimitiveEquiv`), giving $N_p = 2^{\omega(n) - 1}$, and via unitary divisors of $(n/2)^2$ below $n/2$ when $4 \mid n$ (`evenUnitaryPrimitiveEquiv`) together with emptiness when $2 \parallel n$, matching the combined formula $N_p = 2^{q - 2}(1 + (-1)^{n/2})$ (`card_primitiveTriplesOfLeg_of_even_rat`) and the worked $n = 2220$ example ($N_{tr} = 40$, $N_p = 8$).
3. **Representations of integers as a difference of two squares (Sections 4.1–4.2)**: Explicit bijections between positive integer representations $n = k^2 - l^2$ ($k, l > 0$, `diffSquaresOf n`) and square divisors $d < n$ of $n^2$ for odd $n > 1$ (`oddDiffSquaresEquiv`), respectively divisors $d = 2m^2 < n/2$ of $(n/2)^2$ for even $n > 0$ (`evenDiffSquaresEquiv`). Exact prime-factorization counts $N_r$ distinguishing nonsquare and square $n$, emptiness when $n \equiv 2 \pmod{4}$, comparison with Nyblom's nonnegative ($l \ge 0$) count (`diffSquaresNonnegOf n`), and the worked $n = 3465$ ($N_r = 12$) and $n = 900$ ($N_r = 4$) examples.
4. **Comparison $N_p \le N_r \le N_{tr}$ and real/irrational Euclidean parametrization (Section 4 conclusion)**: Proof of $N_p \le N_r \le N_{tr}$ for odd $n > 1$ with equality $N_r = N_p = 2^{\omega(n) - 1}$ when $n$ is squarefree, sharpness witnesses ($n = 3, 9, 15, 45$), and full coverage of all $N_{tr}$ triples via real/irrational Euclidean parameters $(k, l) = \bigl(\frac{n + d}{2\sqrt{d}}, \frac{n - d}{2\sqrt{d}}\bigr)$ (odd $n$) and $(k, l) = \bigl(\frac{n}{2\sqrt{d}}, \sqrt{d}\bigr)$ (even $n$), characterizing integer vs. irrational parameters by whether $d$ is a square.

## Section-to-Module Mapping

| Paper Section (`arXiv:1711.02379v1`, `Emil_Asmaryan.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| §1 Introduction & §2 Calculation of triples ((1)–(15), extremal triples, $n = 120$) | `Papers/arxiv_1711_02379/Triples.lean` | `IsPosPrimitive`, `triplesOfLeg`, `primitiveTriplesOfLeg`, `euclid_isPosPrimitive_iff`, `oddDivisorTripleEquiv`, `card_triplesOfLeg_of_odd_factorization`, `evenDivisorTripleEquiv`, `card_triplesOfLeg_of_even_factorization`, `maxDivLt_sq_closest`, `card_triplesOfLeg_120`, `card_euclidPairsOfLeg_120` |
| §3 Determination of the quantity of primitive triples ((16)–(18), $d = 1$ remark, $n = 2220$) | `Papers/arxiv_1711_02379/Primitive.lean` | `unitaryDivisors`, `oddUnitaryPrimitiveEquiv`, `card_primitiveTriplesOfLeg_of_odd`, `primitiveTriplesOfLeg_eq_empty_of_even_odd_half`, `evenUnitaryPrimitiveEquiv`, `card_primitiveTriplesOfLeg_of_even_rat`, `oddTripleOfDivisor_one_mem_primitive`, `evenTripleOfDivisor_one_mem_primitive`, `primitiveTriplesOfLeg_2220` |
| §4.1–§4.2 Representation of integers as a difference of two squares ((19)–(34), Nyblom comparison, $n = 3465$, $n = 900$) | `Papers/arxiv_1711_02379/DiffSquares.lean` | `diffSquaresOf`, `diffSquaresNonnegOf`, `oddDiffSquaresEquiv`, `card_diffSquaresOf_of_odd_not_isSquare`, `card_diffSquaresOf_of_odd_isSquare`, `exists_twice_sq_iff_pow_two_mul_odd_sq`, `evenDiffSquaresEquiv`, `card_diffSquaresOf_of_even_not_isSquare`, `card_diffSquaresOf_of_even_isSquare`, `diffSquaresOf_3465`, `diffSquaresOf_900` |
| §4 Conclusion: $N_p \le N_r \le N_{tr}$ & real/irrational Euclid parametrization ((21), (35), $n = 120$) | `Papers/arxiv_1711_02379/IrrationalEuclid.lean` | `card_diffSquaresOf_eq_card_primitive_of_squarefree`, `card_primitiveTriplesOfLeg_le_diffSquaresOf`, `card_diffSquaresOf_le_triplesOfLeg`, `oddRealEuclidParams`, `oddRealEuclidParams_irrational_of_not_isSquare`, `odd_all_triples_from_real_euclid`, `evenRealEuclidParams`, `evenRealEuclidParams_irrational_of_not_isSquare`, `even_all_triples_from_real_euclid` |

See `## Formalization Notes` for formalization notes on `arXiv:1711.02379v1`.
