# On Algebraic Branching Programs of Small Width

> This formalization is of the published version of the paper (DOI `10.4230/LIPIcs.CCC.2017.20`) — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then, e.g. in a subsequent revision or extended publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *On Algebraic Branching Programs of Small Width* by Karl Bringmann,
Christian Ikenmeyer, and Jeroen Zuiddam (32nd Computational Complexity Conference, CCC 2017,
LIPIcs Vol. 79, 20:1–20:16).

## Source & Attribution

- **Title**: *On Algebraic Branching Programs of Small Width*
- **Author(s)**: Karl Bringmann, Christian Ikenmeyer, Jeroen Zuiddam
- **Copyright**: Copyright © 2017 Karl Bringmann, Christian Ikenmeyer, Jeroen Zuiddam (retained under CC BY 3.0).
- **Source**: `lipics-ccc-2017-20`; DOI: https://doi.org/10.4230/LIPIcs.CCC.2017.20; LIPIcs CCC 2017
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source paper. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules

### Paper Modules (`Papers/lipics-ccc-2017-20/`)
All declarations live strictly in `namespace Papers.lipics_ccc_2017_20` and are exported via `Papers/lipics-ccc-2017-20.lean`:

- `BrentDepthReduction.lean` — Self-contained formalization of Brent's (1974) depth-reduction theorem for `PaperLib.AlgebraicFormula` (`depth ≤ 4 * Nat.log 2 leafSize + 4`) over arbitrary commutative semirings.
- `Defs.lean` — Edge-label hierarchy `LabelType` (`wst`, `w`, `wPlus`, `g`), `LayeredABP`, classes `VPe`, `VPs` (on `PaperLib.AlgebraicBranchingProgram`, with Valiant's `VPe_subset_VPs`), `VPk`, `VPkGen`, algebraic approximation `ApproxPoly`, `approxClosure`, `polyApproxClosure` (Definition 2.1), and nondeterminism closure `nondetClosure`, `VNPe`, `VNPk`, `VNPkGen` (Definition 2.2), built on `Cslib.Circuits.Arithmetic.{PolynomialFamily, VP, VNP}` and `PaperLib.{AlgebraicFormula, AffineForm, AlgebraicBranchingProgram}`.
- `FormulaSimAndInterp.lean` — Constant-width ABP simulation by formulas (Proposition 7.1), Lagrange interpolation elimination of polynomial-degree approximations over infinite fields (Proposition 8.1 and Remark 8.2 for both `VPs` and `VP`), and the counterexample `not_polyApproxClosure_idempotent` showing `polyApproxClosure` is not idempotent in general.
- `ApproxWidthTwo.lean` — Primitive $Q$-matrix calculus for addition (Lemma 3.2), squaring (Lemma 3.3), multiplication (Lemma 3.4), depth induction (Proposition 3.5), polynomial-size primitive $Q$-matrix approximation of `VPe` (Proposition 3.6), Theorem 3.1 (both `g` and `wst` strengthenings), and Example 3.7.
- `WidthTwoIndg.lean` — Inherently nondegenerate (`IsIndg`) $2 \times 2$ affine matrices (Definition 5.4) and Allender–Wang's factorization theorem for the top homogeneous part of width-2 `indg` ABPs (Theorem 5.5).
- `WidthTwoSeparations.lean` — Allender–Wang variable-restriction lemmas (Lemma 5.6, Theorem 5.7), the explicit 28-variable polynomial separating width-2 `w`-ABPs from `g`-ABPs (Theorem 5.3), and the class separation `VP_2^w ⊂ VP_2^g` (Theorem 5.2).
- `AllenderWang.lean` — Direct proof that Allender–Wang's 16-variable polynomial $x_1 x_2 + \dots + x_{15} x_{16}$ cannot be computed by any width-2 `g`-ABP over any field, yielding `VP_2 ⊂ VP_e`.
- `WidthOneClasses.lean` — Width-1 ABP hierarchy and closures: Propositions 5.8, 5.9, 5.10 (both general and polynomial approximation closures), 5.11, and Remark 5.12.
- `F2Separation.lean` — Strict separation `VNP_1 ⊂ VNP` over $\mathbb{F}_2$ (Proposition 9.1) and the Section 9 remark decomposing $1 + x y$ over $\mathbb{F}_4$ (and any characteristic-2 ring containing a primitive cube root of unity).
- `ValiantVNP.lean` — Lemma 4.3, Ryser-formula construction showing `permFamily ∈ VNP_1` when $\operatorname{char}(\mathbb{F}) \neq 2$, and the forward inclusions `VPe ⊆ VP` and `VNPe ⊆ VNP`.
- `ValiantTreeBijection.lean` & `ValiantCompleteness.lean` — Full parse-tree bijection proof of Valiant's Theorem 4.1 (`VNPe = VNP`).
- `FibonacciCompleteness.lean` — Corollaries 3.8 and 3.9, generalized Fibonacci polynomials $F_n$, cyclic variants $C_n$, reversal and cyclic shift symmetries, Definition 3.10, Theorem 3.11, and $\overline{\mathbf{VP}_e}$-completeness under p-degenerations of $(F_n)$, $(F_{2n+1})$, $(C_n)$, and $(C_{2n+1})$.
- `FibonacciSupportingAndPlanar.lean` — Supporting-set closed form for $F_n$, matching-sum formula for $C_n$, counterexample to the distinct cyclic supporting-set sum for even $n$ and sharp repair for odd $n$, and planarity of width-2 primitive $Q$-matrix ABPs.
- `BenOrCleveVNP1.lean` — Ben-Or and Cleve's Theorem 6.1 (`VP_k^* = VP_e` for $k \ge 3$) and the second proof of `VNP_1^{w+} = VNP_1^g = VNPe` (Section 6).
- `MainResults.lean` — Assembled headline theorems (Theorem 4.2, Theorem 6.2), Section 1.1 corollaries (`VP_2 ⊂ VP_3`, `VP_2 ⊂ \overline{VP_2}`, `VP_2 ⊂ VNP_2`, `VNP_2 = VNP`), the Definition 5.1 `wst` poly-approximation remark, and concrete unconditional non-vacuity witnesses over `ℚ`.

## Result Map

| Source Claim | Lean Declaration (`Papers.lipics_ccc_2017_20.*`) |
| --- | --- |
| Sec. 1 ($\mathbf{VP}_e \subseteq \mathbf{VP}_s$) | `VPe`, `VPs`, `VPe_subset_VPs` |
| Def. 2.1 ($\overline{\mathbf{C}}$, $\overline{\mathbf{C}}^{\mathrm{poly}}$) | `ApproxPoly`, `approxClosure`, `polyApproxClosure`, `not_polyApproxClosure_idempotent` |
| Def. 2.2 ($\mathrm{N}(\mathbf{C})$, $\mathbf{VNP}_k^*$) | `nondetClosure`, `nondetClosure_idempotent`, `VNPe`, `VNPk` |
| Thm. 3.1 ($\mathbf{VP}_e \subseteq \overline{\mathbf{VP}_2}^{\mathrm{poly}}$) | `theorem_3_1`, `theorem_3_1_wst` |
| Lem. 3.2 (Addition) | `lemma_3_2_addition` |
| Lem. 3.3 (Squaring) | `lemma_3_3_squaring` |
| Lem. 3.4 (Multiplication) | `lemma_3_4_multiplication` |
| Prop. 3.5 (Depth induction) | `proposition_3_5` |
| Prop. 3.6 ($\mathbf{VP}_e$ via $Q$-matrices) | `proposition_3_6` |
| Ex. 3.7 ($x_1 x_2 + \dots + x_{15} x_{16}$) | `example_3_7_pair`, `example_3_7_sum8` |
| Cor. 3.8 ($\overline{\mathbf{VP}_2} = \overline{\mathbf{VP}_e}$) | `corollary_3_8_approxClosure`, `corollary_3_8_approxClosure_wst`, `corollary_3_8_poly` |
| Cor. 3.9 ($\overline{\mathbf{VP}_2}^{\mathrm{poly}} = \mathbf{VP}_e$) | `corollary_3_9` |
| Def. 3.10 (Border Fibonacci complexity) | `IsFibProjection`, `IsFibDegeneration`, `borderFibComplexity`, `IsApproxVPeCompleteUnderPDegen` |
| Thm. 3.11 ($\overline{\mathbf{VP}_e}$ via $F_n$) | `theorem_3_11`, `fibFamily_complete`, `fibOddFamily_complete` |
| Sec. 3 Remark (Symmetry / $C_n$) | `cycFibPoly`, `fibPoly_rev`, `cycFibPoly_rev`, `cycFibPoly_cycShift`, `cycFibFamily_complete`, `cycFibOddFamily_complete` |
| Sec. 3 Remark (Closed forms) | `fibPoly_eq_sum_supportingSets`, `cycFibPoly_eq_sum_validCyclicPairStarts`, `cycFibPoly_ne_sum_cyclicSupportingSets_even`, `cycFibPoly_eq_sum_cyclicSupportingSets_of_odd` |
| Sec. 3 Remark (Planarity) | `qMat_mul_qMat_planar`, `planarizeQMatList_isPlanar`, `exists_planar_width_two_ABP` |
| Thm. 4.1 (Valiant: $\mathbf{VNP}_e = \mathbf{VNP}$) | `theorem_4_1` |
| Thm. 4.2 ($\mathbf{VNP}_1 = \mathbf{VNP}$) | `theorem_4_2` (plus Ryser permanent inclusion `permFamily_mem_VNPk_one`) |
| Lem. 4.3 ($1 + x y$ identity) | `lemma_4_3` |
| Def. 5.1 & Remark (`wst`/`w`/`g`) | `LabelType`, `SatisfiesLabel`, `VPk`, `theorem_3_1_wst`, `corollary_3_8_approxClosure_wst`, `remark_def_5_1_poly_wst` |
| Thm. 5.2 ($\mathbf{VP}_2^{\mathrm{w}} \subsetneq \mathbf{VP}_2^{\mathrm{g}}$) | `theorem_5_2` |
| Thm. 5.3 (28-variable separation) | `theorem_5_3` |
| Def. 5.4 (`indg`) & Thm. 5.5 | `IsIndg`, `theorem_5_5` |
| Lem. 5.6 & Thm. 5.7 | `lemma_5_6`, `theorem_5_7` |
| Allender–Wang ($\mathbf{VP}_2 \subsetneq \mathbf{VP}_e$) | `allenderWang_not_computable_width2`, `allenderWangFamily_not_mem_VP2`, `VPk2_ssubset_VPe` |
| Prop. 5.8–5.11 & Rem. 5.12 | `proposition_5_8`, `proposition_5_9`, `proposition_5_10`, `proposition_5_10_poly`, `proposition_5_11_wst`, `proposition_5_11_w`, `proposition_5_11_g`, `remark_5_12` |
| Thm. 6.1 (Ben-Or & Cleve) | `theorem_6_1` |
| Thm. 6.2 ($\mathbf{VNP}_1^{\mathrm{w}} \subsetneq \mathbf{VNP}_1^{\mathrm{w}+} = \mathbf{VNP}$) | `theorem_6_2` |
| Prop. 7.1 ($\mathbf{VP}_k \subseteq \mathbf{VP}_e$) | `proposition_7_1`, `proposition_7_1_g` |
| Prop. 8.1 & Rem. 8.2 (Interpolation) | `proposition_8_1`, `remark_8_2_VPs`, `remark_8_2_VP` |
| Prop. 9.1 & Sec. 9 Remark ($\mathbb{F}_2$, $\mathbb{F}_4$) | `proposition_9_1`, `remark_section_9_char2_cubeRoot`, `remark_section_9_F4` |
| Sec. 1.1 Corollaries | `corollary_VP2_ssubset_VP3`, `corollary_VP2_ssubset_approxClosure_VP2`, `corollary_VP2_ssubset_VNP2`, `corollary_VNP2_eq_VNP` |

## Formalization Notes

1. **Remark (A closed form for $F_n$ and $C_n$), Section 3 (`paper.md:312`, DOI `10.4230/LIPIcs.CCC.2017.20`)**:
   The paper defines a *cyclic supporting set* as $\{1,\dots,n\}$ after removing a disjoint (possibly empty) union of cyclically adjacent pairs and states $C_n(x_1,\dots,x_n) = \sum_S x_S$, where the sum runs over all cyclic supporting sets $S$. For every even $n = 2k$, the empty set $\emptyset$ is realized by two distinct matchings of $\{1,\dots,2k\}$ into cyclically adjacent pairs, so $C_{2k}$ has constant term $2$ (for instance $C_2(x_1, x_2) = x_1 x_2 + 2$), whereas the sum over distinct cyclic supporting sets has constant term $1$. We formalize:
   - the general matching-sum identity holding for every $n \ge 1$ (`Papers.lipics_ccc_2017_20.cycFibPoly_eq_sum_validCyclicPairStarts`);
   - the counterexample disproving the distinct-set sum for every even $n = 2k$ over every nontrivial left-cancellative commutative semiring (`Papers.lipics_ccc_2017_20.cycFibPoly_ne_sum_cyclicSupportingSets_even`); and
   - the sharp repair showing that the distinct cyclic supporting-set sum holds for every odd $n$ (`Papers.lipics_ccc_2017_20.cycFibPoly_eq_sum_cyclicSupportingSets_of_odd`).

2. **Corollary 3.8 and Remark after Definition 5.1 (`polyApproxClosure` idempotence), Sections 3 and 5 (`paper.md:278,282,419`, DOI `10.4230/LIPIcs.CCC.2017.20`)**:
   In the proof of Corollary 3.8 (`paper.md:282`), the paper deduces $\overline{\mathbf{VP}_e}^{\mathrm{poly}} \subseteq \overline{\mathbf{VP}_2}^{\mathrm{poly}}$ (and analogously $\overline{\mathbf{VP}_e}^{\mathrm{poly}} \subseteq \overline{\mathbf{VP}_2^{\mathrm{wst}}}^{\mathrm{poly}}$ at `paper.md:419`) from $\mathbf{VP}_e \subseteq \overline{\mathbf{VP}_2}^{\mathrm{poly}}$ by applying $\overline{\cdot}^{\mathrm{poly}}$ to both sides, which implicitly assumes that `polyApproxClosure` is idempotent. We formalize a counterexample over every field `F` (`Papers.lipics_ccc_2017_20.not_polyApproxClosure_idempotent`) proving that `polyApproxClosure` is not idempotent in general (a two-step constant-error-degree approximation can force exponentially growing single-step error degree). For the general approximation closure $\overline{\cdot}$, clearing denominators in `RatFunc F` proves the full equalities $\overline{\mathbf{VP}_2^{\mathrm{wst}}} = \overline{\mathbf{VP}_2} = \overline{\mathbf{VP}_e}$ (`Papers.lipics_ccc_2017_20.corollary_3_8_approxClosure_wst`, `Papers.lipics_ccc_2017_20.corollary_3_8_approxClosure`) over all fields of characteristic $\ne 2$; for the poly-approximation closure $\overline{\cdot}^{\mathrm{poly}}$, clearing denominators of arbitrary-degree rational constants in `RatFunc F` does not preserve polynomial error degree over finite fields, while over every infinite field of characteristic $\ne 2$ Proposition 8.1 (`Papers.lipics_ccc_2017_20.proposition_8_1`) collapses $\overline{\mathbf{VP}_e}^{\mathrm{poly}} = \mathbf{VP}_e$ and yields both `Papers.lipics_ccc_2017_20.corollary_3_8_poly` and `Papers.lipics_ccc_2017_20.remark_def_5_1_poly_wst` (as well as Corollary 3.9, `Papers.lipics_ccc_2017_20.corollary_3_9`).
