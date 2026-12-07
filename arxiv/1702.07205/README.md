# On normalization of inconsistency indicators in pairwise comparisons (`arXiv:1702.07205`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical results, counterexamples, and normalization
arguments in *On normalization of inconsistency indicators in pairwise comparisons*
(`arXiv:1702.07205`), proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero megatheorem axioms.

Several literal prose claims in the compiled preprint (`main.tex:157-171, 188, 245-249, 319, 334`)
do not hold verbatim; the formalization commits public standard-Lean-axioms disproofs of those
literal statements alongside sharp repaired theorems capturing the intended mathematical content
(see [`## Formalization Notes`](#formalization-notes) below).

## Source & Attribution

- **Title**: *On normalization of inconsistency indicators in pairwise comparisons*
- **Author(s)**: W. W. Koczkodaj, J. -P. Magnot, J. Mazurek, J. F. Peters, H. Rakhshani, M. Soltys, D. Strzałka, J. Szybowski, A. Tozzi
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/1702.07205 (`arXiv:1702.07205v2`)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

- `Papers/arxiv_1702_07205.lean` — Root export module re-exporting all three submodules inside
  `namespace Papers.arxiv_1702_07205`.
- `Papers/arxiv_1702_07205/Defs.lean` — Core definitions and structural API:
  - `PairwiseComparisonMatrix n`, consistency condition `IsConsistent` (`main.tex:190-193`,
    eq. (5)), equivalence with all-triples transitivity (`isConsistent_iff_all`) and weight-vector
    factorization (`isConsistent_iff_exists_weights`), and unique reconstruction from `n - 1`
    principal generators (`ofPrincipalGenerators`, `eq_ofPrincipalGenerators_of_isConsistent`,
    `nonvacuity_consistent_pc_matrix_3x3`; `main.tex:346, 383`).
  - `PosTriad`, triad consistency equivalences (`isConsistent_iff_z_eq`, `isConsistent_iff_x_eq`,
    `ofRatios_isConsistent`; `main.tex:122, 195`), and the bijection with `3 × 3` PC matrices
    (`toPCMatrix`, `ofPCMatrix3`, `toPCMatrix_isConsistent_iff`; `main.tex:176-184, 254-259`).
  - `GInconsistencyIndicator` ([KSW] Definition 3.6, `main.tex:157-167`), `GMetric` ([CD]
    Definition 6.1 eq. (6.2), `main.tex:275-279`), and the canonical equivalence between them
    (`GInconsistencyIndicator.toGMetric`, `GMetric.toGInconsistencyIndicator`,
    `GInconsistencyIndicator.toFun_eq_toGMetric_dist`).
  - `euclideanDiscrepancy`, `additiveDiscrepancy`, `relativeError` (eq. (3), `main.tex:205-208`),
    `relativeErrorApprox` (`main.tex:244`), Koczkodaj indicator `kii` (eq. (7),
    `main.tex:291, 342, 364-366`), `zeroOneIndicator` (`main.tex:342`), and the counterexample
    sequence `counterexampleTriad` (eq. (2), `main.tex:197-201, 244`).
- `Papers/arxiv_1702_07205/UnitIntervalNormalization.lean` — Sections 2 and 4:
  - Lévy's upward zero-one law (`levy_zero_one_law`; Section 2, `main.tex:143-149`, eq. (1)).
  - Boundedness of `[0, 1)` and `log` on `(0, 2]` (`Ico_zero_one_bddAbove`,
    `log_lt_one_on_Ioc_zero_two`; `main.tex:313`), the power-set bornology `2^X`
    (`powerSetBornology`, `powerSetBornology_isBounded`; `main.tex:315-316`), Heine–Borel
    compactness in `ℝⁿ` (`isCompact_iff_isClosed_bounded_euclidean`), non-compactness of `ℝ`,
    open intervals, half-lines, and discrete `2^{[0,1]}` (`not_compactSpace_real`,
    `not_isCompact_Ioo_real`, `not_isCompact_Ici_real`, `not_compactSpace_discrete_Icc_zero_one`),
    plus compactness of closed bounded intervals (`isCompact_Icc_real`,
    `isCompact_Icc_zero_one`; `main.tex:318-319`).
  - Multiplicative stability and unique maximality of `[0, 1]` (`Icc_zero_one_mul_closed`,
    `one_add_mul_self_gt` for eq. (6), `not_mul_closed_Icc_zero_one_add`,
    `subset_Icc_zero_one_of_bddAbove_mul_closed`, `Icc_zero_one_unique_maximal_mul_closed`,
    `Icc_mul_closed_length_le_one`; `main.tex:321-335`), plus disproof and sharp `sInf I = 0`
    characterization for subintervals of `[0, 1]`
    (`not_all_nontrivial_subintervals_Icc_zero_one_mul_closed`,
    `nontrivial_subinterval_Icc_zero_one_mul_closed_iff`,
    `Icc_subinterval_zero_one_mul_closed_iff`; `main.tex:334`).
  - Koczkodaj indicator `Kii` (`kii_nonneg`, `kii_lt_one`, `kii_mem_Ico`, `kii_eq_zero_iff`,
    `kii_eq_one_sub_exp_abs_log` proving eq. (7) = eq. (8), `one_sub_exp_neg_add_le`,
    `kii_arbitrarily_close_to_one`, `sSup_range_posTriad_kii`; `main.tex:341-342, 349, 362-373`)
    and `0-1` indicator (`zeroOneIndicator_properties`, `zeroOneIndicator_attains_one`).
  - Halving of `[0, ∞)` (`half_Ici_zero_eq`; `main.tex:346`) and normalizing surjections onto
    `(0, 1)` (`logistic_image_univ`, `gompertz_image_univ`, `rationalNormalize_image_Ioi`,
    `expNormalize_image_Ioi`; `main.tex:359`).
- `Papers/arxiv_1702_07205/UnnormalizedParadox.lean` — Section 3:
  - Concrete models of [KSW] Definition 3.6 (`euclideanIndicator`, `logIndicator`, `kiiIndicator`)
    and joint model-existence / consistency theorem
    (`ksw_def36_consistent_unnormalized_and_normalized`; `main.tex:157-171`).
  - Exact analysis of `T_n(x, c) = (x^n, x^(2n) + c, x^n)` (`euclideanDiscrepancy_counterexampleTriad`,
    `euclideanDiscrepancy_counterexampleTriad_one_and_cosmic`,
    `euclideanIndicator_counterexampleTriad`, `relativeError_counterexampleTriad`,
    `tendsto_relativeError_counterexampleTriad` for eq. (4), `kii_counterexampleTriad`,
    `tendsto_kii_counterexampleTriad`, `tendsto_logIndicator_counterexampleTriad`;
    `main.tex:197-216, 244, 271, 291`).
  - Coordinate divergence and non-Cauchy / non-convergence disproofs
    (`tendsto_counterexampleTriad_coords_atTop`, `not_cauchySeq_counterexampleTriad`,
    `not_convergent_counterexampleTriad`; `main.tex:188, 245-249, 299`) and repaired
    normalization-need theorem (`ksw_def36_does_not_force_vanishing_with_relativeError`).
  - Additive pairwise comparisons analogue
    (`additive_constant_discrepancy_vanishing_relativeError`, `additive_heron_area_sq_zero_iff`;
    `main.tex:281-289`), concrete examples (`example_triads_one_two_one_vs_three_ten_three`,
    `example_triads_sticks_one_two_one_vs_ten_101_ten`, `triad_diag_and_square_consistency`,
    `example_triad_two_five_three_repairs`; `main.tex:227-262`), and uncountability of
    transcendental real numbers (`uncountable_transcendental_reals`; `main.tex:302-303`).

## Source-to-Lean Correspondence

| Compiled Source (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_1702_07205.*`) |
| :--- | :--- |
| §1 Triad consistency equivalences (`main.tex:122`) | `PosTriad.isConsistent_iff`, `PosTriad.isConsistent_iff_z_eq`, `PosTriad.isConsistent_iff_x_eq`, `PosTriad.ofRatios_isConsistent` |
| §2 Eq. (1) Lévy's zero-one law (`main.tex:143-149`) | `levy_zero_one_law` |
| §3 [KSW] Def. 3.6 & [CD] Def. 6.1 eq. (6.2) (`main.tex:157-167, 275-279`) | `GInconsistencyIndicator`, `GMetric`, `GInconsistencyIndicator.toGMetric`, `GMetric.toGInconsistencyIndicator`, `GInconsistencyIndicator.toFun_eq_toGMetric_dist` |
| §3 Logical consistency of [KSW] Def. 3.6 & repaired critique (`main.tex:157-171, 245-249`) | `euclideanIndicator`, `logIndicator`, `kiiIndicator`, `ksw_def36_consistent_unnormalized_and_normalized`, `ksw_def36_does_not_force_vanishing_with_relativeError` |
| §3 `3 × 3` PC matrix & eq. (5) consistency (`main.tex:173-195, 254-259`) | `PairwiseComparisonMatrix`, `PairwiseComparisonMatrix.IsConsistent`, `PairwiseComparisonMatrix.isConsistent_iff_all`, `PairwiseComparisonMatrix.isConsistent_iff_exists_weights`, `PosTriad.toPCMatrix`, `PosTriad.toPCMatrix_isConsistent_iff` |
| §3 Eq. (2)–(4) Sequence `T_n(x, c)`, constant distance, vanishing relative error & `Kii` (`main.tex:197-216, 244, 271, 291`) | `counterexampleTriad`, `euclideanDiscrepancy_counterexampleTriad`, `euclideanDiscrepancy_counterexampleTriad_one_and_cosmic`, `relativeError_counterexampleTriad`, `tendsto_relativeError_counterexampleTriad`, `kii_counterexampleTriad`, `tendsto_kii_counterexampleTriad` |
| §3 Non-Cauchy / divergent behavior of `T_n` (`main.tex:188, 245-249, 299`) | `tendsto_counterexampleTriad_coords_atTop`, `not_cauchySeq_counterexampleTriad`, `not_convergent_counterexampleTriad` |
| §3 Concrete triads & additive analogue (`main.tex:227-289`) | `example_triads_one_two_one_vs_three_ten_three`, `example_triads_sticks_one_two_one_vs_ten_101_ten`, `triad_diag_and_square_consistency`, `example_triad_two_five_three_repairs`, `additive_constant_discrepancy_vanishing_relativeError`, `additive_heron_area_sq_zero_iff` |
| §3 Uncountability of transcendental reals (`main.tex:302-303`) | `uncountable_transcendental_reals` |
| §4 Boundedness, bornology & compactness (`main.tex:312-320`) | `Ico_zero_one_bddAbove`, `log_lt_one_on_Ioc_zero_two`, `powerSetBornology`, `powerSetBornology_isBounded`, `isCompact_iff_isClosed_bounded_euclidean`, `not_compactSpace_real`, `isCompact_Icc_real`, `isCompact_Icc_zero_one`, `not_isCompact_Ioo_real`, `not_isCompact_Ici_real`, `not_compactSpace_discrete_Icc_zero_one` |
| §4 Eq. (6) Multiplicative stability & unique maximality of `[0, 1]` (`main.tex:321-335`) | `Icc_zero_one_mul_closed`, `one_add_mul_self_gt`, `not_mul_closed_Icc_zero_one_add`, `subset_Icc_zero_one_of_bddAbove_mul_closed`, `Icc_zero_one_unique_maximal_mul_closed`, `Icc_mul_closed_length_le_one` |
| §4 Subinterval multiplicative stability (`main.tex:334`) | `not_all_nontrivial_subintervals_Icc_zero_one_mul_closed`, `nontrivial_subinterval_Icc_zero_one_mul_closed_iff`, `Icc_subinterval_zero_one_mul_closed_iff` |
| §4 Eq. (7)–(8) `Kii` range, equivalence & `0-1` indicator (`main.tex:341-342, 349, 362-373`) | `kii_nonneg`, `kii_lt_one`, `kii_mem_Ico`, `kii_eq_zero_iff`, `kii_eq_one_sub_exp_abs_log`, `kii_arbitrarily_close_to_one`, `sSup_range_posTriad_kii`, `zeroOneIndicator_properties`, `zeroOneIndicator_attains_one` |
| §4–5 Principal generators, halving `[0, ∞)` & normalizing maps (`main.tex:346, 359, 383`) | `PairwiseComparisonMatrix.ofPrincipalGenerators`, `PairwiseComparisonMatrix.eq_ofPrincipalGenerators_of_isConsistent`, `PairwiseComparisonMatrix.nonvacuity_consistent_pc_matrix_3x3`, `half_Ici_zero_eq`, `logistic_image_univ`, `gompertz_image_univ`, `rationalNormalize_image_Ioi`, `expNormalize_image_Ioi` |

## Formalization Notes

The following formalization notes record statement discrepancies observed in the compiled source
`main.tex` (`arXiv:1702.07205`), together with compiling Lean 4
witnesses and repaired statements proved under standard Lean axioms:

1. **Consistency of [KSW] Definition 3.6 (`main.tex:157-171, 245-249`, `arXiv:1702.07205`)**:
   The text asserts that Definition 3.6 of Koczkodaj–Szybowski–Wajch [KSW] leads to a logical
   contradiction. In fact, axioms (i)–(iii) are consistent on the multiplicative group
   `{ r : ℝ // 0 < r }` with codomain `Multiplicative ℝ`:
   `Papers.arxiv_1702_07205.ksw_def36_consistent_unnormalized_and_normalized` constructs both
   an unbounded unnormalized model (`Papers.arxiv_1702_07205.euclideanIndicator`) and a
   `[0, 1)`-normalized model (`Papers.arxiv_1702_07205.kiiIndicator`), alongside the logarithmic
   model `Papers.arxiv_1702_07205.logIndicator`. The repaired theorem
   `Papers.arxiv_1702_07205.ksw_def36_does_not_force_vanishing_with_relativeError` captures
   the authors' mathematical motivation: Definition 3.6 does not prevent an indicator from
   staying constantly equal to an arbitrary `c > 0` along triad sequences whose relative error
   and `Kii` converge to `0`.

2. **Non-Cauchy and divergent behavior of `T_n` (`main.tex:188, 245-249`, `arXiv:1702.07205`)**:
   The text writes that `T_n = (x^n, x^(2n) + 1, x^n)` (`x > 1`) is a Cauchy sequence converging
   to a consistent triad (while later observing at `main.tex:299` that all three coordinates tend
   to `+∞`). In the standard topology on `ℝ³`, all three coordinates diverge to `+∞`
   (`Papers.arxiv_1702_07205.tendsto_counterexampleTriad_coords_atTop`), so `T_n` is neither
   a Cauchy sequence (`Papers.arxiv_1702_07205.not_cauchySeq_counterexampleTriad`) nor
   convergent (`Papers.arxiv_1702_07205.not_convergent_counterexampleTriad`). What converges to
   `0` is the relative error `η(T_n) = c / (x^(2n) + c)`
   (`Papers.arxiv_1702_07205.tendsto_relativeError_counterexampleTriad`) and the normalized
   indicator `Kii(T_n)` (`Papers.arxiv_1702_07205.tendsto_kii_counterexampleTriad`).

3. **Compactness of intervals in `ℝ` (`main.tex:319`, `arXiv:1702.07205`)**:
   The text states that "`ℝ¹` as well as any interval of `ℝ¹` is not compact." While `ℝ` itself
   (`Papers.arxiv_1702_07205.not_compactSpace_real`), open intervals
   (`Papers.arxiv_1702_07205.not_isCompact_Ioo_real`), and half-lines
   (`Papers.arxiv_1702_07205.not_isCompact_Ici_real`) are indeed non-compact—and `[0, 1]`
   equipped with the discrete topology `2^{[0,1]}` is non-compact
   (`Papers.arxiv_1702_07205.not_compactSpace_discrete_Icc_zero_one`)—every closed bounded
   interval `[a, b] ⊆ ℝ` (including `[0, 1]`) is compact in the standard topology on `ℝ`
   (`Papers.arxiv_1702_07205.isCompact_Icc_real`,
   `Papers.arxiv_1702_07205.isCompact_Icc_zero_one`).

4. **Multiplicative stability of subintervals of `[0, 1]` (`main.tex:334`, `arXiv:1702.07205`)**:
   The text remarks that every non-degenerate subinterval of `[0, 1]` is stable under
   multiplication. This does not hold for subintervals bounded away from `0`:
   `Papers.arxiv_1702_07205.not_all_nontrivial_subintervals_Icc_zero_one_mul_closed` exhibits
   the counterexample `[1/2, 1] ⊆ [0, 1]` (since `(1/2)² = 1/4 ∉ [1/2, 1]`). The sharp repaired
   characterization `Papers.arxiv_1702_07205.nontrivial_subinterval_Icc_zero_one_mul_closed_iff`
   (and `Papers.arxiv_1702_07205.Icc_subinterval_zero_one_mul_closed_iff` for closed intervals)
   proves that a nontrivial subinterval `I ⊆ [0, 1]` is closed under multiplication if and only
   if `sInf I = 0`. The paper's main maximality conclusion (`main.tex:335`) remains valid
   unconditionally (`Papers.arxiv_1702_07205.subset_Icc_zero_one_of_bddAbove_mul_closed`,
   `Papers.arxiv_1702_07205.Icc_zero_one_unique_maximal_mul_closed`).

5. **Minor notational conventions (`main.tex:244, 371`, `arXiv:1702.07205`)**:
   Equation (8) (`main.tex:371`) prints `\frac{y}{x\cdot }` with the factor `z` omitted; the
   intended denominator `x * z` is formalized in
   `Papers.arxiv_1702_07205.kii_eq_one_sub_exp_abs_log`. In the three-sticks illustration
   (`main.tex:244`), the percentages `100%` and `1%` use denominator `y_approx = x * z` rather
   than `y` as in eq. (3) (`main.tex:207`); both formulas are formalized and verified in
   `Papers.arxiv_1702_07205.example_triads_sticks_one_two_one_vs_ten_101_ten`.
