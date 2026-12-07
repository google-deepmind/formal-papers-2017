# Honors Thesis: On the Faithfulness of the Burau Representation at Roots of Unity

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, unconditional Lean 4 formalization of Thomas Chuna's preprint
*Honors Thesis: On the faithfulness of the Burau representation at roots of unity*
(`arXiv:1712.07527v2`), built under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
on top of `Mathlib`, `TauCeti.KnotTheory.Burau.Basic`, and `TauCeti.KnotTheory.Burau.Reduced.Basic`.

## Source & Attribution

- **Title**: *Honors Thesis: On the faithfulness of the Burau representation at roots of unity*
- **Author**: Thomas Chuna
- **Copyright**: Copyright © 2017 Thomas Chuna (retained under CC BY 4.0)
- **Source**: <https://arxiv.org/abs/1712.07527v2> (`arXiv:1712.07527v2`, revised 2018-01-16,
  originally submitted 2017-12-20; compiled LaTeX source: `jams-l-template.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  <https://creativecommons.org/licenses/by/4.0/> (legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: The source work and derivative formalization are provided without
  warranties of any kind (see Section 5 of CC BY 4.0 at
  <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: These Lean 4 modules
  (`Papers/arxiv_1712_07527/BurauPowers.lean`,
  `Papers/arxiv_1712_07527/KernelAndUnfaithfulness.lean`) and accompanying documentation
  (`README.md`) are an AI-generated formalization adapted from the source preprint. No endorsement
  by or affiliation with the original author or copyright holder is implied.

## Scope & Conventions

- **Scope**: All formalizable definitions, matrix formulas, cyclotomic polynomial identities,
  kernel periodicity results, and unfaithfulness theorems from the compiled source
  `jams-l-template.tex` (Sections 1.2, 2, 3, and 4) are formalized unconditionally. The
  un-`\input`ed AMS sample file `jams_sample.tex` in the source archive is excluded.
- **Indexing convention**: `TauCeti.BraidGroup n` indexes standard Artin generators from `0` to
  `n - 2` (`Fin (n - 1)`), so the paper's `σ₁ σ₂ σ₁ ∈ B_3` is `zetaBraid = BraidGroup.sigma 0 *
  BraidGroup.sigma 1 * BraidGroup.sigma 0`, and `σ_i σ_{i+1} σ_i ∈ B_n` (`1 ≤ i ≤ n - 2`) is
  `midZetaBraid` with `0`-indexed offset `i + 3 ≤ n`.
- **Positive-exponent convention**: Following the paper's convention `ℕ = {1, 2, 3, ...}` (evident
  from its `k = 2` induction base case and minimal positive power `2τ/3` or `2τ`), even-power and
  kernel-exponent results carry `0 < k`.
- **Sharpness & odd powers**: In addition to the paper's statements, we formalize the proof via
  the reduced Burau representation (`TauCeti.KnotTheory.reducedBurauCol`) that odd powers of `ζ`
  are never the identity over any nontrivial commutative ring, and verify sharpness of `τ > 3` by
  proving that every positive power of `ζ` at `t = exp (2πi/3)` differs from `I_3`.

## Modules

| Module | Contents |
|:--- |:--- |
| [`Papers/arxiv_1712_07527/BurauPowers.lean`](Papers/arxiv_1712_07527/BurauPowers.lean) | Laurent Burau representation, `ζ`, cyclotomic `a_m`, and even powers `ζ^k` |
| [`Papers/arxiv_1712_07527/KernelAndUnfaithfulness.lean`](Papers/arxiv_1712_07527/KernelAndUnfaithfulness.lean) | Odd-power non-identity, kernel periodicity (`2τ/3` vs `2τ`), `τ = 3` sharpness, and `B_n` unfaithfulness |

## Source Mapping

| Source item (`jams-l-template.tex`) | Lean declaration(s) |
|:--- |:--- |
| Definition 1.1 (braid presentation) | `TauCeti.BraidGroup` |
| Definition 2.1 (Burau representation) | `Papers.arxiv_1712_07527.burauLaurent`, `burauLaurent_sigma_apply`, `evalBurauHom` |
| Equation (2.1) (`ρ(σ₁ σ₂ σ₁)`) | `Papers.arxiv_1712_07527.zetaBraid`, `burauZeta`, `burauZetaMatrix`, `coe_burauZeta_eq` |
| Lemma 2.1 / Equation (2.2) (`ζ^k` for even `k`) | `Papers.arxiv_1712_07527.burauZetaEvenMatrix`, `coe_burauZeta_pow_two`, `coe_burauZeta_pow_even`, `coe_burauLaurent_zetaBraid_pow_even` |
| Equation (2.3) (polynomials `a_m`) | `Papers.arxiv_1712_07527.burauCoeffPoly`, `burauCoeffPoly_mul_cyclotomic_three_zero_mod`, `burauCoeffPoly_mul_cyclotomic_three_one_mod`, `burauCoeffPoly_mul_cyclotomic_three_two_mod`, `burauCoeffPoly_one_mod_three_eq_neg_erase` |
| Theorem 3.1 (`∃ k, ζ^k = I_3` at `exp (2πi/τ)`) | `Papers.arxiv_1712_07527.expRootUnit`, `burauZeta_expRootUnit_pow_two_mul`, `kernel_zeta_pow_exists`, `kernel_zeta_pow_exists_of_isPrimitiveRoot` |
| Equation (3.1) (`ζ^k = I_3 ↔ t^(3k/2) = 1`) | `Papers.arxiv_1712_07527.burauZeta_pow_odd_ne_one`, `burauZeta_pow_even_eq_one_iff`, `burauZeta_pow_eq_one_iff` |
| Corollary 3.1 (minimal period `2τ/3` vs `2τ`) | `Papers.arxiv_1712_07527.isLeast_burauZeta_pow_eq_one_of_dvd_three`, `orderOf_burauZeta_of_dvd_three`, `isLeast_burauZeta_pow_eq_one_of_not_dvd_three`, `orderOf_burauZeta_of_not_dvd_three`, `isLeast_burauZeta_expRootUnit_pow_eq_one`, `burauZeta_expRootUnit_three_pow_ne_one` |
| Corollary 3.2 (unfaithfulness of `B_3`) | `Papers.arxiv_1712_07527.not_injective_burau_three_of_isPrimitiveRoot`, `not_injective_burau_three_expRootUnit`, `nontrivial_ker_burau_three_of_isPrimitiveRoot` |
| Corollary 3.3 / Equation (3.2) (segmented matrix & unfaithfulness of `B_n`, `n ≥ 3`) | `Papers.arxiv_1712_07527.midZetaBraid`, `embedMidBraid`, `blockMidMatrix`, `coe_burau_embedMidBraid`, `coe_burau_midZetaBraid_pow`, `not_injective_burau_of_isPrimitiveRoot`, `not_injective_burau_expRootUnit` |
