# Notes on the Starlike Log-Harmonic Mappings of Order Alpha (`arXiv:1711.00896v4`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Rahim Kargar and Hesam Mahzoon, *"Notes on the starlike log--harmonic mappings of order alpha"*, compiled from `logharmonic_KM_.tex` (`arXiv:1711.00896v4`, submitted `2017-11-02`, updated `2019-06-19`, DOI: `10.1007/s40590-019-00249-z`).

All formalized results in `Papers.arxiv_1711_00896` and its supporting library modules are proved strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms.

## Source & Attribution

- **Title**: *Notes on the starlike log--harmonic mappings of order alpha*
- **Author(s)**: Rahim Kargar, Hesam Mahzoon
- **Copyright**: Copyright © 2017 Rahim Kargar, Hesam Mahzoon (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1711.00896 (`arXiv:1711.00896v4`, submitted `2017-11-02`, updated `2019-06-19`); DOI: https://doi.org/10.1007/s40590-019-00249-z; arXiv math.CV (2017)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Inventory

- [`Papers/arxiv_1711_00896/Defs.lean`](Papers/arxiv_1711_00896/Defs.lean): analytic classes (`IsUnitBallMap`, `IsUnitBallMapOn`, `IsSchwarzMapOn`, `IsUnivalent`, `IsUnivalentOn`, `isSubordinate_iff_of_isUnivalent`), canonical log-harmonic representation `logHarmonicRep` ($z |z|^{2\beta} h(z) \overline{g(z)}$), log-harmonic PDE (`SatisfiesLogHarmonicEqOn`, `IsLogHarmonic`, `IsLogHarmonicOn`), Wirtinger quotient formulas, Jacobian positivity (`complexJacobian_eq_mul_one_sub_norm_sq`, `complexJacobian_pos_of_satisfiesLogHarmonicEqOn`, `isSensePreservingOn_of_satisfiesLogHarmonicEqOn`), angular derivative identity (`deriv_arg_circle_eq_re_radial_wirtinger`), starlike log-harmonic class `IsStarlikeLogHarmonicOfOrder` ($\mathcal{S}^*_{LH}(\alpha)$), and Miller–Mocanu Lemma 1.1 bridge (`miller_mocanu_re_pos`).
- [`Papers/arxiv_1711_00896/SubordinationAndRep.lean`](Papers/arxiv_1711_00896/SubordinationAndRep.lean): Example 1.1 (`example11Fun`, including unit-disc bijectivity onto $\Delta$ and the specializations $\beta = i$ and $\beta = -1/3 + 4i$), Theorem 2.1 (`theorem_2_1_subordination`, plus the proof-line witness `not_isSubordinate_re_logDeriv_example`), Lemma 2.1 (`lemma_2_1_re_part`), and Theorem 2.2 (`radialIntegral_hasDerivAt`, `theorem_2_2_representation`).
- [`Papers/arxiv_1711_00896/ExamplesAndErrata.lean`](Papers/arxiv_1711_00896/ExamplesAndErrata.lean): Example 2.1 verified repair (`example21Fun_isStarlikeLogHarmonicOfOrder`) and three explicit counterexamples to the unqualified claim, Remark 2.1 (`isStarlikeLogHarmonicOfOrder_ruscheweyhKernel`, `isStarlikeLogHarmonicOfOrder_koebeFun`), and Example 2.2 disproofs on $|z| < 0.65$, sharp repairs on $|z| < 1/2$, and proof that $z e^{2z}$ has exact radius of injectivity $1/2$ (`radiusOfInjectivity_example22FHat_zero_zero`).
- [`Papers/arxiv_1711_00896/SensePreservingAndRealPart.lean`](Papers/arxiv_1711_00896/SensePreservingAndRealPart.lean): Theorem 2.3 (`theorem_2_3_isLogHarmonic_and_isSensePreserving`, `theorem_2_3_sensePreserving`, full-disc $\beta = 0$ case `theorem_2_3_sensePreserving_zero`, and boundary witness `theorem_2_3_boundary_half_witness`), Theorem 2.4 (`theorem_2_4_re_div`), Theorem 2.5 (`theorem_2_5_dilatation_ball`, `theorem_2_5_dilatation_subordination`, `not_isSubordinate_spurious_factor`, `theorem_2_5_jacobian_bounds`), and the joint non-vacuity witness `joint_witness_all_main_theorems`.

All declarations in `Papers/arxiv_1711_00896/` live inside `namespace Papers.arxiv_1711_00896` and are built directly on canonical shared carriers from `Mathlib`, `TauCeti`, and `PaperLib` (`Complex.IsSchwarzMap`, `Complex.IsSubordinate`, `Complex.re_pos_of_differentialSubordination`, `Complex.isSubordinate_mul_div_one_sub_iff`, `Complex.planarWirtingerDeriv`, `Complex.complexJacobian`, `Complex.IsSensePreservingOn`, `Complex.ruscheweyhKernel`, `Complex.koebeFun`, and boundary winding-number univalence).

## Formalization Notes

- **Complete standard-axiom proofs**: Every theorem in `Papers.arxiv_1711_00896` and its supporting `PaperLib` modules (`PaperLib.Analysis.UnivalentFunctions.DifferentialSubordination`, `PaperLib.Analysis.UnivalentFunctions.Subordination`, `PaperLib.Analysis.HarmonicMapping.Basic`, `PaperLib.Analysis.Prestarlike.Basic`, `PaperLib.Analysis.Complex.UnivalentDistortion.Koebe`, `PaperLib.Analysis.Complex.UnivalentDistortion.BoundaryUnivalence`) is proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms.
- **Generalization of Lemma 1.1**: `miller_mocanu_re_pos` (backed by `Complex.re_pos_of_differentialSubordination`) proves the Miller–Mocanu positive-real-part criterion for an arbitrary subset $\Xi \subseteq \mathbb{C}$, so the simply connected proper-domain assumption in Lemma 1.1 is not needed.
- **Figures 1 and 2**: The PDF boundary-curve illustrations (`0+I.pdf`, `13+4I.pdf`, `f1delta.pdf`, `fhalf.pdf`) are graphical plots rather than standalone numerical theorems; their geometric assertions (that $f_i$ and $f_{-1/3 + 4i}$ map $\Delta$ bijectively onto $\Delta$, whereas $z e^{2z}$ self-intersects on $|z| < 0.65$ and is injective precisely on $|z| < 1/2$) are formally proved in `SubordinationAndRep.lean` and `ExamplesAndErrata.lean`.

### Statement Discrepancies and Repairs

1. **Example 2.1** (`logharmonic_KM_.tex:233-239`, Eq. (2.8), `arXiv:1711.00896v4`):
   - *Source statement*: For any analytic function $g$ on $\Delta$ with $g(0) = 1$, $0 \le \alpha < 1$, and $\mathrm{Re}(\beta) > -1/2$, $F_{\alpha,\beta}(z) = z |z|^{2\beta} |g(z)|^2 / (1 - z)^{2(1 - \alpha)}$ is stated to belong to $\mathcal{S}^*_{LH}(\alpha)$.
   - *Counterexamples*: Analyticity of $g$ with $g(0) = 1$ and $\mathrm{Re}(\beta) > -1/2$ does not guarantee log-harmonicity on $\Delta$:
     - For $\alpha = 0$, $\beta = 0$, $g(z) = e^{10z}$, the PDE forces $|w(-1/5)| = 3/2 > 1$ (`Papers.arxiv_1711_00896.example21Fun_not_isStarlikeLogHarmonicOfOrder_zero_zero_exp_ten`).
     - For $\alpha = 0$, $\beta = -1/3$, $g \equiv 1$, the denominator $1 + \beta + z h'(z)/h(z)$ vanishes at $z = -1/2$, forcing $0 = \overline{\beta} = -1/3$ (`Papers.arxiv_1711_00896.example21Fun_not_isStarlikeLogHarmonicOfOrder_zero_neg_third_one`).
     - An analytic $g$ with $g(0) = 1$ can vanish in $\Delta \setminus \{0\}$, e.g. $g(z) = 1 + 2z$ at $z = -1/2$ (`Papers.arxiv_1711_00896.example21Fun_not_isStarlikeLogHarmonicOfOrder_of_zero`).
   - *Verified repair*: `Papers.arxiv_1711_00896.example21Fun_isStarlikeLogHarmonicOfOrder` proves $F_{\alpha,\beta} \in \mathcal{S}^*_{LH}(\alpha)$ under the additional hypothesis `IsLogHarmonic (example21Fun α β g)` (and Remark 2.1 recovers `Complex.ruscheweyhKernel (2 * (1 - α))` in `isStarlikeLogHarmonicOfOrder_ruscheweyhKernel`).

2. **Example 2.2** (`logharmonic_KM_.tex:249-283`, Figure 2, `arXiv:1711.00896v4`):
   - *Source statement*: On $|z| < 0.65$, the paper asserts that $\psi(z) = z/(1+z)$ is a Schwarz function, that $f_{\alpha,\beta}(z) = z |z|^{2\beta} e^{2(1-\alpha)z} |g(z)|^2$ and $\widehat{f}_{\alpha,\beta}(z) = z |z|^{2\beta} e^{2(1-\alpha)z}$ belong to $\mathcal{S}^*_{LH}(\alpha)$ on $|z| < 0.65$, and that $\widehat{f}_{0,0}(z) = z e^{2z}$ on $|z| < 0.65$ is an $\mathcal{SLH}$ mapping whose radius of injectivity is $1/2$.
   - *Counterexamples*:
     - At $z = -3/5 \in B(0, 0.65)$, $|\psi(-3/5)| = 3/2 > 1$ (`Papers.arxiv_1711_00896.not_isSchwarzMapOn_example22Psi`), and in fact $\psi$ fails to map $B(0, r)$ into $B(0, r)$ for every $r > 0$ (`Papers.arxiv_1711_00896.not_isSchwarzMapOn_pos`).
     - For every $\alpha \in \mathbb{R}$ and $\beta \in \mathbb{C}$, $\widehat{f}_{\alpha,\beta} \notin \mathcal{S}^*_{LH}(\alpha)$ on $|z| < 0.65$ (`Papers.arxiv_1711_00896.not_isStarlikeLogHarmonicOfOrderOn_example22FHat`).
     - $\widehat{f}_{0,0}(z) = z e^{2z}$ is not injective on $|z| < 0.65$ (`Papers.arxiv_1711_00896.not_injOn_example22FHat_zero_zero_sixtyFive`) or on $|z| < r$ for any $r > 1/2$ (`Papers.arxiv_1711_00896.not_injOn_example22FHat_zero_zero_of_one_half_lt`).
   - *Verified repairs*: On $|z| < 1/2$, $\psi$ maps $B(0, 1/2)$ into $\Delta$ (`mapsTo_example22Psi_half`); `isStarlikeLogHarmonicOfOrderOn_example22F_half_of_isLogHarmonicOn` and `isStarlikeLogHarmonicOfOrderOn_example22FHat_half` establish starlikeness of order $\alpha$ on $|z| < 1/2$; and `injOn_example22FHat_zero_zero_half` together with `not_injOn_example22FHat_zero_zero_of_one_half_lt` proves that the exact radius of injectivity of $z e^{2z}$ is $1/2$ (`radiusOfInjectivity_example22FHat_zero_zero`).

### Localized Proof-Step Typos (Main Theorems Hold as Stated)

The theorem statements in Section 2 of `logharmonic_KM_.tex` hold as stated; the following localized display typos occur only inside their proofs:

1. **Proof of Theorem 2.1** (`logharmonic_KM_.tex:192`, `arXiv:1711.00896v4`): The final proof display inserts an extraneous $\mathrm{Re}\{\cdot\}$ inside the subordination (`Papers.arxiv_1711_00896.not_isSubordinate_re_logDeriv_example`). The theorem statement (Eq. (2.1), line 160) without $\mathrm{Re}$ is proved cleanly in `theorem_2_1_subordination`.
2. **Proof of Theorem 2.3** (`logharmonic_KM_.tex:319-321`, `arXiv:1711.00896v4`): When $h_n = g_n = 0$ for all $n \ge 1$ and $|\beta| = 1/2$ with $\mathrm{Re}(\beta) > -1/2$ (e.g. $\beta = i/2$), the intermediate ratio $(|\overline{\beta}| + \sum |g_n|) / (1 - |\beta| - \sum |h_n|)$ equals $1$ rather than $< 1$ (`Papers.arxiv_1711_00896.theorem_2_3_boundary_half_witness`), while Theorem 2.3 itself still holds via direct evaluation of $w \equiv \overline{\beta}/(1+\beta)$ (`theorem_2_3_isLogHarmonic_and_isSensePreserving`, `theorem_2_3_sensePreserving`).
3. **Proof of Theorem 2.5** (`logharmonic_KM_.tex:415`, `arXiv:1711.00896v4`): The intermediate subordination writes $\phi(z) = z(z+\gamma)/(1+\overline{\gamma}z)$ with a spurious factor of $z$, which fails at $z = 0$ whenever $\beta \neq 0$ (`Papers.arxiv_1711_00896.not_isSubordinate_spurious_factor`). Dropping the factor $z$ recovers the valid subordination (`theorem_2_5_dilatation_subordination`), and Theorem 2.5 (`theorem_2_5_dilatation_ball`, `theorem_2_5_jacobian_bounds`) holds on all of $\Delta$.
