# Small-depth Multilinear Formula Lower Bounds for Iterated Matrix Multiplication, with Applications

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:1710.05481` inside `namespace Papers.arxiv_1710_05481`. All
definitions, lemmas, propositions, claims, theorems, and corollaries of the compiled source
(`imm-ml-lipics.tex`) are proved unconditionally under standard Lean
axioms with zero `sorry`, zero custom axioms, and zero megatheorem axioms.

## Source & Attribution

- **Title**: *Small-depth Multilinear Formula Lower Bounds for Iterated Matrix Multiplication, with Applications*
- **Author(s)**: Suryajith Chillara, Nutan Limaye, Srikanth Srinivasan
- **Copyright**: Copyright © 2017 Suryajith Chillara, Nutan Limaye, Srikanth Srinivasan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/1710.05481 (`arXiv:1710.05481v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

The root module [`Papers/arxiv_1710_05481.lean`](Papers/arxiv_1710_05481/) re-exports all 11
submodules under `Papers/arxiv_1710_05481/`:

| Module | Contents |
| :--- | :--- |
| [`Basic.lean`](Papers/arxiv_1710_05481/Basic.lean) | Multilinear polynomials, `IMM_d` (`imm2`, `imm2Fin`), graph-path expansion (Eq. 1), block self-reduction (Eq. 2), `t`-product and `r`-simple decompositions |
| [`PartialDerivMatrix.lean`](Papers/arxiv_1710_05481/PartialDerivMatrix.lean) | Partial derivative matrix `M_{(Y, Z)}(g)`, rank subadditivity, rank multiplicativity (**Lemma 20**), full rank of `∏ (1 + y_i z_i)` |
| [`MultilinearFormula.lean`](Papers/arxiv_1710_05481/MultilinearFormula.lean) | Syntactic/semantic multilinear formulas, top-down `Vars` (**Definition 2**, **Proposition 3**), gate decomposition (**Lemma 6**), formula normal form (**Lemma 4**) |
| [`CircuitNormalForm.lean`](Papers/arxiv_1710_05481/CircuitNormalForm.lean) | Raz–Yehudayoff circuit-to-formula normal form (**Lemma 5**) |
| [`ProductLemma.lean`](Papers/arxiv_1710_05481/ProductLemma.lean) | Bounded layer-2 decomposition (**Lemma 16**) and the Product Lemma (**Lemma 15**) |
| [`RandomRestriction.lean`](Papers/arxiv_1710_05481/RandomRestriction.lean) | Sampling algorithm (**Algorithm 1**), restriction invariants (**Observation 17**), full rank of restricted `IMM_d` (**Lemma 18**, Part 1) |
| [`RestrictionBounds.lean`](Papers/arxiv_1710_05481/RestrictionBounds.lean) | Finite-uniform Hoeffding tail, many-color paths (**Claim 19**), `t`-product rank tail (**Lemma 18**, Part 2), surviving variables (**Claim 21**), `r`-simple rank tail (**Lemma 18**, Part 3) |
| [`DepthReduction.lean`](Papers/arxiv_1710_05481/DepthReduction.lean) | Self-contained characteristic-zero GKKS16 depth-4 to depth-3 reduction (Ryser's identity, cyclotomic root factorization, bivariate Lagrange interpolation) |
| [`MultilinearUpperBounds.lean`](Papers/arxiv_1710_05481/MultilinearUpperBounds.lean) | Divide-and-conquer multilinear `(ΣΠ)^Δ` formula and circuit upper bounds for `IMM_d` (**Lemma 7**) |
| [`UpperBounds.lean`](Papers/arxiv_1710_05481/UpperBounds.lean) | Characteristic-zero non-multilinear depth-3 (**Claim 9**) and `(ΣΠ)^Δ Σ` (**Lemma 8**) upper bounds for `IMM_d` |
| [`MainResults.lean`](Papers/arxiv_1710_05481/MainResults.lean) | **Theorem 10**, **Theorem 1**, **Corollaries 11–14**, and concrete non-degenerate joint non-vacuity witnesses |

## Paper-to-Lean Correspondence

All line references refer to `imm-ml-lipics.tex` (`arXiv:1710.05481`).

| Source Item (`imm-ml-lipics.tex`) | Lean Declaration(s) in `Papers.arxiv_1710_05481` | Module |
| :--- | :--- | :--- |
| Equation (1) (`eq:imm-def`, L333) | `imm2_eq_sum_paths` | `Basic.lean` |
| Definition 2 (`def:Vars`, L357) | `GatePos`, `mulChildVars`, `GatePos.varsAt` | `MultilinearFormula.lean` |
| Proposition 3 (`prop:vars`, L366) | `GatePos.supp_subset_varsAt`, `GatePos.varsAt_add_child`, `mulChildVars_partition` | `MultilinearFormula.lean` |
| Lemma 4 (`lem:RY-nf-formulas`, L386) | `exists_syntactic_sigmaPiSigma_of_multilinear_formula` | `MultilinearFormula.lean` |
| Lemma 5 (`lem:RY-nf-ckts`, L392) | `exists_syntactic_sigmaPiSigma_of_multilinear_circuit` | `CircuitNormalForm.lean` |
| Lemma 6 (`lem:decompose`, L399) | `exists_decompose_at_gate` | `MultilinearFormula.lean` |
| Lemma 7 (`lem:IMMubds`, L408) & Eq. (2) (`eqn:imm-selfreduction`, L414) | `exists_multilinear_formula_imm2`, `exists_multilinear_circuit_imm2`, `imm2BlockProd_partition` | `MultilinearUpperBounds.lean`, `Basic.lean` |
| Lemma 8 (`lem:IMMgenubd`, L429) | `exists_general_formula_imm2` | `UpperBounds.lean` |
| Claim 9 (`clm:IMMt-GKKS`, L434) | `exists_depth3_imm2`, `exists_depth3_imm2_entry`, `exists_depth3_of_product_of_sigmaPi` | `UpperBounds.lean`, `DepthReduction.lean` |
| Theorem 10 (`thm:mainlbd`, L461) | `main_lower_bound`, `main_lower_bound_explicit` | `MainResults.lean` |
| Theorem 1 (`thm:mainlbd-informal`, L200) | `multilinear_formula_lower_bound`, `multilinear_formula_lower_bound_explicit` | `MainResults.lean` |
| Corollary 11 (`cor:cktlbd`, L468) | `multilinear_circuit_lower_bound`, `multilinear_circuit_lower_bound_explicit`, `multilinear_circuit_depth_lower_bound` | `MainResults.lean` |
| Corollary 12 (`cor:formlbd`, L473) | `multilinear_formula_lower_bound`, `multilinear_formula_lower_bound_explicit`, `multilinear_formula_depth_lower_bound` | `MainResults.lean` |
| Corollary 13 (`cor:Brent`, L479) | `brent_depth_reduction_tight` | `MainResults.lean` |
| Corollary 14 (`cor:sep`, L486) | `general_vs_multilinear_separation`, `general_vs_multilinear_separation_eps` | `MainResults.lean` |
| Lemma 15 (`lem:prod`, L515) | `product_lemma` | `ProductLemma.lean` |
| Lemma 16 (`lem:prod-depth`, L538) | `product_lemma_bounded_layer2` | `ProductLemma.lean` |
| Algorithm 1 (`alg:sampling`, L625) | `SampleSpace`, `sampleDist`, `rhoVar`, `rhoPoly`, `applyRestriction`, `YSet`, `ZSet`, `mParam` | `RandomRestriction.lean` |
| Observation 17 (`obs:rho`, L662) | `obs_rho_path_only`, `obs_rho_inj`, `obs_rho_card` | `RandomRestriction.lean` |
| Lemma 18, Part 1 (`lem:rand-rest`, L677) | `rank_partialDerivMatrix_imm2_restriction`, `applyRestriction_imm2` | `RandomRestriction.lean` |
| Lemma 18, Part 2 (`lem:rand-rest`, L677) | `prob_tProduct_high_rank_le` | `RestrictionBounds.lean` |
| Lemma 18, Part 3 (`lem:rand-rest`, L677) | `prob_rSimple_high_rank_le` | `RestrictionBounds.lean` |
| Claim 19 (`cl:many-color-paths`, L809) | `prob_pathColors_le` | `RestrictionBounds.lean` |
| Lemma 20 (`lem:mult`, L868) | `rank_partialDerivMatrix_mul`, `rank_partialDerivMatrix_prod` | `PartialDerivMatrix.lean` |
| Claim 21 (`cl:many-variables`, L896) | `prob_restricted_vars_le` | `RestrictionBounds.lean` |

### Joint Non-Vacuity Witnesses

`MainResults.lean` includes concrete non-degenerate joint non-vacuity witnesses inhabiting the
hypotheses of the main theorems over arbitrary fields and `ℚ`:

- `Papers.arxiv_1710_05481.nonvacuous_multilinear_formula_witness` (`d = 2, Δ = 1`, arbitrary `[Field K]`)
- `Papers.arxiv_1710_05481.nonvacuous_multilinear_circuit_witness` (`d = 4, Δ = 2`, arbitrary `[Field K]`)
- `Papers.arxiv_1710_05481.nonvacuous_general_formula_witness` (`d = 4, Δ = 2`, `ℚ`)

## Formalization Notes

- **Corollary 13 (`brent_depth_reduction_tight`)**: The formalization makes explicit the paper's implicit restriction of the lower-bound clause to semantically multilinear formulas, matching the corollary's title and proof.
- **Claim 19 (`prob_pathColors_le`)**: Proved uniformly for all `d ≥ 1` without requiring the paper's simplifying odd-`d` assumption.

## Upstream Infrastructure Reused

The formalization builds directly on canonical `Mathlib`, `Cslib`, and `CslibFrontier` carriers:

- **Arithmetic formulas and circuits**: `Cslib.Circuits.Arithmetic.SPFormula`,
  `Cslib.Circuits.Arithmetic.SPCircuit`, `Cslib.Circuits.Arithmetic.SigmaPiOp`,
  `Cslib.Circuits.Arithmetic.immMatrix`, `Cslib.Circuits.Arithmetic.imm`
  (`CslibFrontier.Computability.Circuit.Arithmetic.{SigmaPi,SigmaPiCircuit,WordPolynomial}`).
- **Linear algebra & matrix rank**: `Matrix.rank`, `Matrix.rank_kronecker`, `Matrix.rank_add_le`,
  `Matrix.list_prod` (`Mathlib.LinearAlgebra.Matrix.Rank`,
  `CslibFrontier.Foundations.LinearAlgebra.Matrix.{KroneckerRank,Rank,ListProd}`).
- **Finite probability**: `PMF.uniformOfFintype`, `PMF.toOuterMeasure_bind_failure_toReal_le`,
  `PMF.uniformOfFintype_pi_map_restrict`, `PMF.uniformOfFintype_pi_map_comp_embedding`
  (`CslibFrontier.Probability.PMF.{Uniform,Event,EventBind}`).
- **Algebraic depth reduction**: `Polynomial.cyclotomic`, `Polynomial.SplittingField`, `minpoly`,
  `Lagrange.basis` (`Mathlib.RingTheory.Polynomial.Cyclotomic.Roots`,
  `Mathlib.FieldTheory.SplittingField.Construction`, `Mathlib.LinearAlgebra.Lagrange`).
